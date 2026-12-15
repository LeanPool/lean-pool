/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.WeightedNormality
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Finite block families for Kamae (1973)

Definitions for the finite-alphabet formalization of T. Kamae, *Subsequences of normal
sequences*, Israel J. Math. 16 (1973): sliding word counts over any finite alphabet,
consistent shift-invariant families of finite block laws (the carrier for limit laws and
joinings), Shannon block entropy and entropy rate, empirical limit profiles along infinite
sets of cutoffs, and complete determinism of a 0-1 sequence (the paper's Condition 4).
-/

@[expose] public section



namespace Agafonov

open Filter Topology
open scoped BigOperators

/-- Sliding occurrences with starts strictly below N; a window may cross N. -/
def wordCount {C : Type*} [DecidableEq C]
    (x : ℕ → C) (w : List C) (N : ℕ) : ℕ :=
  (List.range N).countP (fun i =>
    decide (prefixList (fun j => x (i + j)) w.length = w))


/-- Consistent, normalized, shift-invariant finite-block probability laws.
    Prefix consistency extends on the right; stationarity extends on the left. -/
structure BlockFamily (C : Type*) [Fintype C] where
  /-- Probability mass of each word at each block length. -/
  law : (n : ℕ) → (Fin n → C) → ℝ
  nonneg : ∀ (n : ℕ) (w : Fin n → C), 0 ≤ law n w
  normalized : ∀ (n : ℕ), (∑ w : Fin n → C, law n w) = 1
  prefix_consistent : ∀ (n : ℕ) (w : Fin n → C),
    (∑ c : C, law (n + 1) (Fin.snoc w c)) = law n w
  shift_invariant : ∀ (n : ℕ) (w : Fin n → C),
    (∑ c : C, law (n + 1) (Fin.cons c w)) = law n w

/-- Shannon entropy of a finite real-valued law, in nats.
    For a probability law, Real.negMulLog gives 0 at zero mass. -/
noncomputable def finiteLawEntropy {D : Type*} [Fintype D]
    (p : D → ℝ) : ℝ :=
  ∑ d : D, Real.negMulLog (p d)

/-- Shannon entropy H_n of the n-block probability law. -/
noncomputable def BlockFamily.blockEntropy {C : Type*} [Fintype C]
    (μ : BlockFamily C) (n : ℕ) : ℝ :=
  finiteLawEntropy (μ.law n)

/-- Entropy rate as the infimum of positive-block ratios.
    A later Fekete theorem identifies it with lim H_n/n. -/
noncomputable def BlockFamily.entropyRate {C : Type*} [Fintype C]
    (μ : BlockFamily C) : ℝ :=
  ⨅ k : ℕ, μ.blockEntropy (k + 1) / ((k + 1 : ℕ) : ℝ)

/-- Empirical n-block mass at cutoff N, with all starts i < N.
    N = 0 is totalized by real division; only N → ∞ matters below. -/
noncomputable def empiricalLaw {C : Type*} [DecidableEq C]
    (x : ℕ → C) (N n : ℕ) (w : Fin n → C) : ℝ :=
  (wordCount x (List.ofFn w) N : ℝ) / (N : ℝ)

/-- Limit profile along the infinite set S of cutoffs.
    Infinite S excludes a vacuous eventual-limit predicate. -/
def IsLimitProfile {C : Type*} [Fintype C] [DecidableEq C]
    (x : ℕ → C) (S : Set ℕ) (μ : BlockFamily C) : Prop :=
  S.Infinite ∧
    ∀ (n : ℕ) (w : Fin n → C),
      Tendsto (fun N : ℕ => empiricalLaw x N n w)
        (atTop ⊓ Filter.principal S) (𝓝 (μ.law n w))

/-- Every stationary empirical limit profile of t has zero entropy rate. -/
def IsCompletelyDeterministic (t : ℕ → Bool) : Prop :=
  ∀ (S : Set ℕ) (μ : BlockFamily Bool),
    IsLimitProfile t S μ → μ.entropyRate = 0

/- The next three names denote RAW FINITE-BLOCK LAWS, not bundled
   BlockFamily values. Their normalization/consistency/shift-invariance
   closure proofs are deferred by this definitions-only packet. -/

/-- First-coordinate marginal of each finite joining law. -/
noncomputable def BlockFamily.fst {A B : Type*}
    [Fintype A] [Fintype B] (ν : BlockFamily (A × B)) :
    (n : ℕ) → (Fin n → A) → ℝ :=
  fun n u => ∑ v : Fin n → B, ν.law n (fun i => (u i, v i))

/-- Second-coordinate marginal of each finite joining law. -/
noncomputable def BlockFamily.snd {A B : Type*}
    [Fintype A] [Fintype B] (ν : BlockFamily (A × B)) :
    (n : ℕ) → (Fin n → B) → ℝ :=
  fun n v => ∑ u : Fin n → A, ν.law n (fun i => (u i, v i))

/-- Product of a Bernoulli letter law and a stationary finite-block law. -/
noncomputable def BlockFamily.prod {b : ℕ} {C : Type*}
    [Fintype C] (P : LetterDistribution b) (μ : BlockFamily C) :
    (n : ℕ) → (Fin n → Fin b × C) → ℝ :=
  fun n w =>
    (∏ i : Fin n, P.prob (w i).1) * μ.law n (fun i => (w i).2)

/-- Joint n-block law on the Cartesian product of coordinate words. -/
noncomputable def BlockFamily.pairLaw {A B : Type*}
    [Fintype A] [Fintype B] (ν : BlockFamily (A × B)) (n : ℕ) :
    ((Fin n → A) × (Fin n → B)) → ℝ :=
  fun uv => ν.law n (fun i => (uv.1 i, uv.2 i))

/-- First-coordinate marginal of an arbitrary finite joint array. -/
noncomputable def finiteFstMarginal {A B : Type*}
 [Fintype B] (p : A × B → ℝ) : A → ℝ :=
  fun a => ∑ b : B, p (a, b)

/-- Second-coordinate marginal of an arbitrary finite joint array. -/
noncomputable def finiteSndMarginal {A B : Type*}
    [Fintype A] (p : A × B → ℝ) : B → ℝ :=
  fun b => ∑ a : A, p (a, b)

/-- Conditional entropy H(Y|X) = H(X,Y) - H(X), in nats. -/
noncomputable def finiteConditionalEntropy {A B : Type*}
    [Fintype A] [Fintype B] (p : A × B → ℝ) : ℝ :=
  finiteLawEntropy p - finiteLawEntropy (finiteFstMarginal p)

/-- Mutual information I(X;Y) = H(X) + H(Y) - H(X,Y), in nats. -/
noncomputable def finiteMutualInformation {A B : Type*}
    [Fintype A] [Fintype B] (p : A × B → ℝ) : ℝ :=
  finiteLawEntropy (finiteFstMarginal p) +
    finiteLawEntropy (finiteSndMarginal p) - finiteLawEntropy p

/-- Mutual information of the two n-block coordinates of a joining. -/
noncomputable def BlockFamily.blockMutualInformation {A B : Type*}
    [Fintype A] [Fintype B] (ν : BlockFamily (A × B))
    (n : ℕ) : ℝ :=
  finiteMutualInformation (ν.pairLaw n)

end Agafonov
