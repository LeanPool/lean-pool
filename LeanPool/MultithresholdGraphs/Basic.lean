/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/
module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Countable
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Order.Monotone.Basic

/-!
# Problem Definitions: Open Questions 2, 3, and 4 of Puleo (2020)

The definitions follow Puleo's conventions for threshold representations and covers.
-/

@[expose] public section

namespace MultithresholdGraphs

/-- Section 1 (Jamison–Sprague 2020; Puleo 2020): `r : V → ℝ` is a `(θ₁, ..., θₖ)`-threshold
representation of `G` if for all distinct `v ≠ w`, `G.Adj v w` holds iff `θ i ≤ r v + r w` holds
for an odd number of indices `i : Fin k`. -/
def IsMultithresholdRep {V : Type*} {k : ℕ} (θ : Fin k → ℝ) (G : SimpleGraph V)
    (r : V → ℝ) : Prop :=
  ∀ v w : V, v ≠ w →
    (G.Adj v w ↔ Odd ((Finset.univ.filter fun i : Fin k ↦ θ i ≤ r v + r w).card))

/-- `G` is a `(θ₁, ..., θₖ)`-threshold graph if `θ` is strictly increasing and `G` admits a
`(θ₁, ..., θₖ)`-threshold representation. -/
def IsMultithresholdWith {V : Type*} {k : ℕ} (θ : Fin k → ℝ) (G : SimpleGraph V) : Prop :=
  StrictMono θ ∧ ∃ r : V → ℝ, IsMultithresholdRep θ G r

/-- Canonical type of finite simple graphs on `{0, ..., n - 1}`. Every finite simple graph is
isomorphic to one in `FinGraph`, and multithreshold representability is isomorphism-invariant. -/
abbrev FinGraph : Type := Σ n : ℕ, SimpleGraph (Fin n)

/-- Section 4: the class `C_t` (`t > 1`) of finite simple `(-1, 1, t)`-threshold graphs. -/
def classCt (t : ℝ) : Set FinGraph :=
  {G : FinGraph | IsMultithresholdWith ![-1, 1, t] G.2}

/-- `G` is a `k`-threshold graph if `G` is `(θ₁, ..., θₖ)`-threshold for some strictly increasing
`θ : Fin k → ℝ`. -/
def IsKThreshold {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ θ : Fin k → ℝ, IsMultithresholdWith θ G

/-- The threshold number `Θ(G)` of `G`: the minimum `k : ℕ` for which `G` is `k`-threshold. -/
noncomputable def thresholdNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | IsKThreshold G k}

/-- Classical (`1`-)threshold graph (Chvátal–Hammer 1977). -/
def IsThresholdGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  IsKThreshold G 1

/-- `H` has a threshold cover of size `m` if `H` is the edge union (`⨆`) of `m` threshold graphs on
the same vertex set `V`. -/
def HasThresholdCover {V : Type*} (H : SimpleGraph V) (m : ℕ) : Prop :=
  ∃ T : Fin m → SimpleGraph V, (∀ i : Fin m, IsThresholdGraph (T i)) ∧ H = ⨆ i : Fin m, T i

/-- Cozzens–Leibowitz threshold dimension `t(H)`: the minimum `m : ℕ` for which `H` is an edge union
of `m` threshold graphs on `V`. -/
noncomputable def thresholdDim {V : Type*} (H : SimpleGraph V) : ℕ :=
  sInf {m : ℕ | HasThresholdCover H m}

/-- Section 4, Open Question 2: "Are there uncountably many distinct classes `C_t` (`t > 1`)?" -/
def OpenQuestion2 : Prop :=
  ¬ (classCt '' Set.Ioi (1 : ℝ)).Countable

/-- Section 4, Open Question 3: can distinct parameters above one yield the same class? -/
def OpenQuestion3 : Prop :=
  ∃ t t' : ℝ, 1 < t ∧ 1 < t' ∧ t ≠ t' ∧ classCt t = classCt t'

/-- Section 4, Open Question 4: "Is `Θ(G)` bounded on the class of graphs `G` with `t(Gᶜ) = 2`?" -/
def OpenQuestion4 : Prop :=
  ∃ B : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), thresholdDim Gᶜ = 2 → thresholdNumber G ≤ B

end MultithresholdGraphs
