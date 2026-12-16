/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.PassageTime
public import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
public import Mathlib.Logic.Equiv.List

/-!
# Bounded-length path minima and the first minimizer in a fixed order of relative steps

Source: Part V, Proposition 2.3 and Section 2 (proof of `metric:proxy`: "Let `F` be the minimum of
the costs with weights `τ_e ∧ M` over
simple words from `0` to `z` of at most `kR` steps. Take the first minimizing word in a fixed order
of relative steps")
and Part V, Section 4.3 ("Their order, using relative step sequences and occurrence indices, gives a
measurable translation-covariant
optimizer").

The fixed order on the walks from `x` to `y` is the order of `walkCode`: the code of the sequence of
vertices of the walk
relative to its starting point `x` (a relative step sequence), under a fixed encoding of lists of
lattice points by
natural numbers. A walk in a simple graph is determined by its support, so `walkCode` is injective
and the first
minimizer of a finite nonempty set exists and is unique. Capped costs are obtained by passing the
capped configuration
`fun e => min (ω e) M` to the functions below.
-/

@[expose] public section

open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement

/-! ### Adjacency and finiteness in the grid -/

/-- Adjacency in the grid, in terms of coordinates. -/
theorem gridAdj_iff {v w : ℤ × ℤ} : grid.Adj v w ↔
    w = v + (1, 0) ∨ w = v + (0, 1) ∨ v = w + (1, 0) ∨ v = w + (0, 1) := by
  simp only [grid, SimpleGraph.fromRel_adj, ne_eq, Prod.ext_iff, Prod.fst_add, Prod.snd_add]
  omega

/-- The four lattice neighbours of a vertex. -/
def gridNeighbours (v : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  {v + (1, 0), v + (0, 1), v - (1, 0), v - (0, 1)}

theorem mem_gridNeighbours {v w : ℤ × ℤ} : w ∈ gridNeighbours v ↔ grid.Adj v w := by
  simp only [gridNeighbours, Finset.mem_insert, Finset.mem_singleton, gridAdj_iff, Prod.ext_iff,
    Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
  omega

/-- The grid is locally finite (a definition rather than an instance, so as not to clash with other
copies).
-/
@[instance_reducible] def gridLocallyFinite : grid.LocallyFinite := fun v =>
  Fintype.ofFinset (gridNeighbours v) fun _ => mem_gridNeighbours

/-! ### The fixed order on walks -/

/-- The vertices of a walk from `x`, relative to its starting point `x` (its relative step
sequence).
-/
def relativeSupport {x y : ℤ × ℤ} (γ : grid.Walk x y) : List (ℤ × ℤ) :=
  γ.support.map (· - x)

/-- The position of a walk in the fixed order of relative step sequences: the code of its relative
support.
-/
def walkCode {x y : ℤ × ℤ} (γ : grid.Walk x y) : ℕ :=
  Encodable.encode (relativeSupport γ)

/-- A walk in a simple graph is determined by its support, so `walkCode` is injective: it is a fixed
total order on
the walks from `x` to `y`. -/
theorem walkCode_injective {x y : ℤ × ℤ} : Function.Injective (walkCode (x := x) (y := y)) := by
  intro γ γ' h
  have h1 : relativeSupport γ = relativeSupport γ' := Encodable.encode_injective h
  apply SimpleGraph.Walk.ext_support
  unfold relativeSupport at h1
  exact (List.map_injective_iff.mpr (sub_left_injective (b := x))) h1

/-! ### Bounded-length paths and their minimum -/

/-- The simple paths from `x` to `y` of at most `L` steps. -/
def boundedPaths (x y : ℤ × ℤ) (L : ℕ) : Set (grid.Walk x y) :=
  {γ | γ.IsPath ∧ γ.length ≤ L}

/-- The minimum cost of a simple path from `x` to `y` of at most `L` steps (`⊤` if there is none).
-/
noncomputable def boundedMinimum (ω : Config) (x y : ℤ × ℤ) (L : ℕ) : ℝ≥0∞ :=
  ⨅ γ ∈ boundedPaths x y L, (walkCost ω γ : ℝ≥0∞)

theorem boundedPaths_finite (x y : ℤ × ℤ) (L : ℕ) : (boundedPaths x y L).Finite := by
  classical
  let _ : grid.LocallyFinite := gridLocallyFinite
  have hsub : boundedPaths x y L ⊆
      ⋃ n ∈ Finset.range (L + 1), {γ : grid.Walk x y | γ.length = n} := fun γ hγ => by
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_range]
    exact ⟨γ.length, Nat.lt_succ_of_le hγ.2, rfl⟩
  exact Set.Finite.subset
    (Set.Finite.biUnion (Finset.finite_toSet _) fun n _ => Set.toFinite _) hsub

theorem exists_walk_length_eq_aux : ∀ (n : ℕ) (x y : ℤ × ℤ),
    (y.1 - x.1).natAbs + (y.2 - x.2).natAbs = n →
      ∃ γ : grid.Walk x y, γ.length = n := by
  intro n
  induction n with
  | zero =>
    intro x y hn
    have : x = y := by ext <;> omega
    subst this
    exact ⟨SimpleGraph.Walk.nil, by simp⟩
  | succ n ih =>
    intro x y hn
    by_cases h1 : x.1 < y.1
    · obtain ⟨γ, hγ⟩ := ih (x + (1, 0)) y (by simp; omega)
      exact ⟨SimpleGraph.Walk.cons (gridAdj_iff.2 (Or.inl rfl)) γ, by simp [hγ]⟩
    by_cases h2 : y.1 < x.1
    · obtain ⟨γ, hγ⟩ := ih (x - (1, 0)) y (by simp; omega)
      refine ⟨SimpleGraph.Walk.cons (gridAdj_iff.2 (Or.inr (Or.inr (Or.inl ?_)))) γ, by simp [hγ]⟩
      ext <;> simp
    by_cases h3 : x.2 < y.2
    · obtain ⟨γ, hγ⟩ := ih (x + (0, 1)) y (by simp; omega)
      exact ⟨SimpleGraph.Walk.cons (gridAdj_iff.2 (Or.inr (Or.inl rfl))) γ, by simp [hγ]⟩
    · have h4 : y.2 < x.2 := by omega
      obtain ⟨γ, hγ⟩ := ih (x - (0, 1)) y (by simp; omega)
      refine ⟨SimpleGraph.Walk.cons (gridAdj_iff.2 (Or.inr (Or.inr (Or.inr ?_)))) γ, by simp [hγ]⟩
      ext <;> simp

/-- Between two lattice points there is a walk of length the `ℓ¹` distance. -/
theorem exists_walk_length_eq (x y : ℤ × ℤ) :
    ∃ γ : grid.Walk x y, γ.length = (y.1 - x.1).natAbs + (y.2 - x.2).natAbs :=
  exists_walk_length_eq_aux _ x y rfl

/-- When the `ℓ¹` distance is at most `L` there is a simple path of at most `L` steps. -/
theorem boundedPaths_nonempty {x y : ℤ × ℤ} {L : ℕ}
    (h : (y.1 - x.1).natAbs + (y.2 - x.2).natAbs ≤ L) : (boundedPaths x y L).Nonempty := by
  classical
  obtain ⟨γ, hγ⟩ := exists_walk_length_eq x y
  refine ⟨γ.bypass, γ.bypass_isPath, ?_⟩
  exact (SimpleGraph.Walk.length_bypass_le_length γ).trans (hγ ▸ h)

theorem boundedMinimum_le_walkCost (ω : Config) {x y : ℤ × ℤ} {L : ℕ} {γ : grid.Walk x y}
    (hγ : γ ∈ boundedPaths x y L) : boundedMinimum ω x y L ≤ (walkCost ω γ : ℝ≥0∞) :=
  iInf₂_le γ hγ

/-! ### The first minimizer -/

open Classical in
/-- The first minimizer of `cost` over `S`: among the walks of `S` minimizing `cost` over `S`, the
one of least
`walkCode`; `none` if no walk of `S` minimizes `cost` over `S` (in particular if `S` is empty). -/
noncomputable def firstMinimizer {x y : ℤ × ℤ} (S : Set (grid.Walk x y)) (cost : grid.Walk x y → ℝ)
:
    Option (grid.Walk x y) :=
  if h : ∃ k, ∃ γ ∈ S, (∀ γ' ∈ S, cost γ ≤ cost γ') ∧ walkCode γ = k then
    some (Classical.choose (Nat.find_spec h))
  else none

/-- The first minimizing simple path of at most `L` steps from `x` to `y` for the cost `walkCost ω`.
-/
noncomputable def boundedMinimizer (ω : Config) (x y : ℤ × ℤ) (L : ℕ) : Option (grid.Walk x y) :=
  firstMinimizer (boundedPaths x y L) (fun γ => (walkCost ω γ : ℝ))

section FirstMinimizer

variable {x y : ℤ × ℤ} {S : Set (grid.Walk x y)} {cost : grid.Walk x y → ℝ}

theorem firstMinimizer_eq_none_iff :
    firstMinimizer S cost = none ↔ ¬ ∃ γ ∈ S, ∀ γ' ∈ S, cost γ ≤ cost γ' := by
  classical
  unfold firstMinimizer
  constructor
  · intro h hex
    have hk : ∃ k, ∃ γ ∈ S, (∀ γ' ∈ S, cost γ ≤ cost γ') ∧ walkCode γ = k := by
      obtain ⟨γ, hγ, hmin⟩ := hex
      exact ⟨_, γ, hγ, hmin, rfl⟩
    simp only [hk, ↓reduceDIte] at h
    exact absurd h (Option.some_ne_none _)
  · intro h
    have hk : ¬ ∃ k, ∃ γ ∈ S, (∀ γ' ∈ S, cost γ ≤ cost γ') ∧ walkCode γ = k := by
      rintro ⟨k, γ, hγ, hmin, -⟩
      exact h ⟨γ, hγ, hmin⟩
    simp only [hk, ↓reduceDIte]

/-- The first minimizer is a minimizer of least code, and conversely such a walk is the first
minimizer.
-/
theorem firstMinimizer_eq_some_iff {γ : grid.Walk x y} :
    firstMinimizer S cost = some γ ↔
      (γ ∈ S ∧ ∀ γ' ∈ S, cost γ ≤ cost γ') ∧
        ∀ γ' ∈ S, (∀ γ'' ∈ S, cost γ' ≤ cost γ'') → walkCode γ ≤ walkCode γ' := by
  classical
  have key : (∃ k, ∃ γ ∈ S, (∀ γ' ∈ S, cost γ ≤ cost γ') ∧ walkCode γ = k) →
      ∃ γ₀, (γ₀ ∈ S ∧ ∀ γ' ∈ S, cost γ₀ ≤ cost γ') ∧
        (∀ γ' ∈ S, (∀ γ'' ∈ S, cost γ' ≤ cost γ'') → walkCode γ₀ ≤ walkCode γ') ∧
        firstMinimizer S cost = some γ₀ := by
    intro h
    obtain ⟨hγ₀, hmin₀, hcode⟩ := Classical.choose_spec (Nat.find_spec h)
    refine ⟨Classical.choose (Nat.find_spec h), ⟨hγ₀, hmin₀⟩, ?_, ?_⟩
    · intro γ' hγ' hmin'
      rw [hcode]
      exact Nat.find_min' h ⟨γ', hγ', hmin', rfl⟩
    · unfold firstMinimizer
      simp only [h, ↓reduceDIte]
  constructor
  · intro h
    have hne : ¬ firstMinimizer S cost = none := by rw [h]; exact Option.some_ne_none _
    rw [firstMinimizer_eq_none_iff, not_not] at hne
    obtain ⟨γ₁, hγ₁, hmin₁⟩ := hne
    obtain ⟨γ₀, h₀, h₀', h₀''⟩ := key ⟨_, γ₁, hγ₁, hmin₁, rfl⟩
    rw [h₀''] at h
    obtain rfl := Option.some.inj h
    exact ⟨h₀, h₀'⟩
  · rintro ⟨⟨hγ, hmin⟩, hleast⟩
    obtain ⟨γ₀, h₀, h₀', h₀''⟩ := key ⟨_, γ, hγ, hmin, rfl⟩
    rw [h₀'']
    congr 1
    apply walkCode_injective
    exact le_antisymm (h₀' γ hγ hmin) (hleast γ₀ h₀.1 h₀.2)

/-- A finite nonempty set has a first minimizer, and it minimizes `cost` over the set. -/
theorem firstMinimizer_spec (hfin : S.Finite) (hne : S.Nonempty) :
    ∃ γ, firstMinimizer S cost = some γ ∧ γ ∈ S ∧ ∀ γ' ∈ S, cost γ ≤ cost γ' := by
  obtain ⟨γ₁, hγ₁, hmin₁⟩ := Set.exists_min_image S cost hfin hne
  have hne' : ¬ firstMinimizer S cost = none := by
    rw [firstMinimizer_eq_none_iff, not_not]
    exact ⟨γ₁, hγ₁, hmin₁⟩
  obtain ⟨γ, hγ⟩ := Option.ne_none_iff_exists'.mp hne'
  exact ⟨γ, hγ, ((firstMinimizer_eq_some_iff.mp hγ).1)⟩

end FirstMinimizer

theorem boundedMinimizer_spec (ω : Config) (x y : ℤ × ℤ) (L : ℕ) (hne : (boundedPaths x y
L).Nonempty) :
    ∃ γ, boundedMinimizer ω x y L = some γ ∧ γ ∈ boundedPaths x y L ∧
      ∀ γ' ∈ boundedPaths x y L, walkCost ω γ ≤ walkCost ω γ' := by
  obtain ⟨γ, h1, h2, h3⟩ := firstMinimizer_spec (cost := fun γ => (walkCost ω γ : ℝ))
    (boundedPaths_finite x y L) hne
  exact ⟨γ, h1, h2, fun γ' hγ' => by exact_mod_cast h3 γ' hγ'⟩

/-- The value of the bounded-length minimum is the cost of the first minimizer, when there is one.
-/
theorem boundedMinimum_eq_walkCost_of_boundedMinimizer {ω : Config} {x y : ℤ × ℤ} {L : ℕ}
    {γ : grid.Walk x y} (h : boundedMinimizer ω x y L = some γ) :
    boundedMinimum ω x y L = (walkCost ω γ : ℝ≥0∞) := by
  obtain ⟨⟨hγ, hmin⟩, -⟩ := firstMinimizer_eq_some_iff.mp h
  refine le_antisymm (boundedMinimum_le_walkCost ω hγ) (le_iInf₂ fun γ' hγ' => ?_)
  exact_mod_cast hmin γ' hγ'

/-- When some simple path of at most `L` steps joins `x` and `y`, the bounded minimizer exists and
attains the
bounded minimum. -/
theorem exists_boundedMinimizer {ω : Config} {x y : ℤ × ℤ} {L : ℕ} (hne : (boundedPaths x y
L).Nonempty) :
    ∃ γ, boundedMinimizer ω x y L = some γ ∧ γ ∈ boundedPaths x y L ∧
      boundedMinimum ω x y L = (walkCost ω γ : ℝ≥0∞) := by
  obtain ⟨γ, h1, h2, -⟩ := boundedMinimizer_spec ω x y L hne
  exact ⟨γ, h1, h2, boundedMinimum_eq_walkCost_of_boundedMinimizer h1⟩

end AhlbergHoffman.Strict.Improvement
