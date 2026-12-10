/-
Copyright (c) 2026 Yuhao Lei. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuhao Lei
-/

module

public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Definitions for the sharp singularity probability of random regular graphs

These definitions are copied verbatim into `Challenge.lean`; Comparator checks
that the copies agree. See `Challenge.lean` for the mathematical account.
-/

@[expose] public section

namespace SharpSingularity

open Filter Topology Matrix

/-- The finite set of all simple `d`-regular graphs on the vertex set `Fin n = {0, …, n-1}`
(labelled graphs, every vertex of degree exactly `d`). -/
noncomputable def regularGraphs (n d : ℕ) : Finset (SimpleGraph (Fin n)) := by
  classical
  exact Finset.univ.filter fun G => G.IsRegularOfDegree d

/-- `regProb n d P` is the probability that a uniformly random simple `d`-regular graph
on `Fin n` has property `P`, i.e. `#{G regular : P G} / #{G regular}`. It is `0` when no
such graph exists. -/
noncomputable def regProb (n d : ℕ) (P : SimpleGraph (Fin n) → Prop) : ℝ := by
  classical
  exact ((regularGraphs n d).filter P).card / (regularGraphs n d).card

/-- `G` is singular if the determinant of its `0/1` integer adjacency matrix `A` vanishes. -/
noncomputable def IsSingular {n : ℕ} (G : SimpleGraph (Fin n)) : Prop := by
  classical
  exact (G.adjMatrix ℤ).det = 0

/-- The constant `c_d = (d!/2) ((d-1)/d)^d` of the paper (`c_3 = 8/9`). -/
noncomputable def twinConst (d : ℕ) : ℝ :=
  (d.factorial : ℝ) / 2 * (((d : ℝ) - 1) / d) ^ d

/-- The filter `n → ∞` restricted to those `n` with `n d` even, as required by the
handshaking lemma. -/
def evenAtTop (d : ℕ) : Filter ℕ := atTop ⊓ 𝓟 {n | Even (n * d)}

/-- The degree-`d` singularity asymptotic, proved for `d = 3` in Theorem 1.1.
`P(det A_{n,d} = 0) = (c_d + o(1)) n^(2-d)` is written as
`n^(d-2) · P(det A_{n,d} = 0) → c_d` as `n → ∞` with `n d` even. -/
def SingularityAsymptotic (d : ℕ) : Prop :=
  Tendsto (fun n : ℕ => (n : ℝ) ^ (d - 2) * regProb n d IsSingular) (evenAtTop d)
    (𝓝 (twinConst d))

/-- `G` has a twin pair: two distinct vertices with the same open neighbourhood. -/
def HasTwins {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ u v, u ≠ v ∧ G.neighborSet u = G.neighborSet v

/-- `S` is a stopping set of `G`: no vertex (row of `A`) has exactly one neighbour in `S`. -/
def IsStopping {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∀ i, Set.ncard {j | j ∈ S ∧ G.Adj i j} ≠ 1

/-- `G` has a stopping set `S` with `3 ≤ |S| ≤ t`. -/
def HasSmallStopping {n : ℕ} (G : SimpleGraph (Fin n)) (t : ℕ) : Prop :=
  ∃ S : Finset (Fin n), 3 ≤ S.card ∧ S.card ≤ t ∧ IsStopping G S

/-- The word `x ∈ (ℤ/mℤ)^n` is within Hamming distance `t` of a constant word
(membership in `N_m` of the paper when `t = ⌊δ n⌋`). -/
def NearConst {n m : ℕ} (t : ℕ) (x : Fin n → ZMod m) : Prop :=
  ∃ c : ZMod m, Set.ncard {i | x i ≠ c} ≤ t

/-- Some residue occurs more than `cap` times in the word `x` (the event `E_p` of the paper). -/
def CapExceeded {n m : ℕ} (cap : ℕ) (x : Fin n → ZMod m) : Prop :=
  ∃ a : ZMod m, cap < Set.ncard {i | x i = a}

/-- The bad kernel event of estimate (5): some null vector `x` of `A` modulo `p` lies at
Hamming distance more than `t` from every constant word and exceeds the occupancy cap. -/
noncomputable def BadKernel {n : ℕ} (G : SimpleGraph (Fin n)) (p t cap : ℕ) : Prop := by
  classical
  exact ∃ x : Fin n → ZMod p, G.adjMatrix (ZMod p) *ᵥ x = 0 ∧ ¬ NearConst t x ∧ CapExceeded cap x

/-- `x ∈ (ℤ/qℤ)^n`, `q = p r`, is a lifted witness (a summand of `L_q(A)` in (2)): its
reduction mod `p` is far from constants and respects the cap, its reduction mod `r` is far
from constants, `A x ≡ 0 (mod q)`, and `xᵀ A x ≡ 0 (mod q²)` for the canonical
representatives `0 ≤ xᵢ < q`. -/
noncomputable def IsLiftedWitness {n : ℕ} (G : SimpleGraph (Fin n)) (p r t cap : ℕ)
    (x : Fin n → ZMod (p * r)) : Prop := by
  classical
  exact (¬ NearConst t (fun i => (x i).cast : Fin n → ZMod p) ∧
      ¬ CapExceeded cap (fun i => (x i).cast : Fin n → ZMod p)) ∧
    ¬ NearConst t (fun i => (x i).cast : Fin n → ZMod r) ∧
    G.adjMatrix (ZMod (p * r)) *ᵥ x = 0 ∧
    ((p * r : ℕ) ^ 2 : ℤ) ∣ ∑ i, ∑ j, G.adjMatrix ℤ i j * ((x i).val : ℤ) * ((x j).val : ℤ)

/-- The lifted witness count `L_q(A)` of (2), `q = p r`. -/
noncomputable def liftedWitnessCount {n : ℕ} (G : SimpleGraph (Fin n)) (p r t cap : ℕ) : ℕ :=
  Nat.card {x : Fin n → ZMod (p * r) // IsLiftedWitness G p r t cap x}

/-- **Input A (Lemma 1.2, the twin count).** `n^(d-2) · P(∃ twin pair) → c_d`. -/
def TwinAsymptotic (d : ℕ) : Prop :=
  Tendsto (fun n : ℕ => (n : ℝ) ^ (d - 2) * regProb n d HasTwins) (evenAtTop d)
    (𝓝 (twinConst d))

/-- **Input B (Lemma 3.1).** `n^(d-2) · P(∃ stopping set S, 3 ≤ |S| ≤ δ n) → 0`. -/
def StoppingSetBound (d : ℕ) (δ : ℝ) : Prop :=
  Tendsto (fun n : ℕ => (n : ℝ) ^ (d - 2) * regProb n d (fun G => HasSmallStopping G ⌊δ * n⌋₊))
    (evenAtTop d) (𝓝 0)

/-- **Input C (estimate (5) and Proposition 1.4 with Markov's inequality).** There is a
constant `K` such that for every `B ≥ 1` there are primes `p_n ≠ r_n` exceeding `d` and caps
`m_n` with `n^(d-2) · P(bad kernel event) → 0` and, eventually,
`n^(d-2) · P(L_{p_n r_n}(A) ≥ φ(p_n r_n)) ≤ K / B²`. -/
def WitnessBounds (d : ℕ) (δ : ℝ) : Prop :=
  ∃ K : ℝ, ∀ B : ℝ, 1 ≤ B → ∃ p r cap : ℕ → ℕ,
    (∀ᶠ n in evenAtTop d, (p n).Prime ∧ (r n).Prime ∧ p n ≠ r n ∧ d < p n ∧ d < r n) ∧
    Tendsto (fun n : ℕ => (n : ℝ) ^ (d - 2) *
        regProb n d (fun G => BadKernel G (p n) ⌊δ * n⌋₊ (cap n))) (evenAtTop d) (𝓝 0) ∧
    ∀ᶠ n : ℕ in evenAtTop d, (n : ℝ) ^ (d - 2) * regProb n d
        (fun G => (p n * r n).totient ≤ liftedWitnessCount G (p n) (r n) ⌊δ * n⌋₊ (cap n)) ≤
      K / B ^ 2

end SharpSingularity
