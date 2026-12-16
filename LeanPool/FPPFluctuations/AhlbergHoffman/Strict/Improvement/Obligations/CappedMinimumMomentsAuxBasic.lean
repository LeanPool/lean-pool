/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Detours
public import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# Deterministic lemmas for `cappedMinimum_moments`

Source: Part V, Section 2 (proof of Proposition 2.3). The cost of a walk is additive under
concatenation, unchanged
by reversal, monotone in the weights and at most `M` times the length when all weights are at most
`M`; erasing loops
does not increase it. A walk from `x` to `y` that crosses each of the `ℓ¹`-distance many coordinate
bonds through a
detour route of at most nine steps has cost at most the sum of the detour costs of those bonds and
at most nine times
the `ℓ¹`-distance many steps. Consequently the bounded minimum is at most the cost of any walk of at
most `L` steps.
-/

@[expose] public section

open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement

/-! ### Costs of walks -/

theorem walkCost_nil (ω : Config) {u : ℤ × ℤ} : walkCost ω (SimpleGraph.Walk.nil : grid.Walk u u) =
  0 := by
  simp [walkCost]

theorem walkCost_append (ω : Config) {u v w : ℤ × ℤ} (p : grid.Walk u v) (q : grid.Walk v w) :
    walkCost ω (p.append q) = walkCost ω p + walkCost ω q := by
  simp [walkCost, SimpleGraph.Walk.darts_append, List.map_append, List.sum_append]

theorem walkCost_reverse (ω : Config) {u v : ℤ × ℤ} (p : grid.Walk u v) :
    walkCost ω p.reverse = walkCost ω p := by
  induction p with
  | nil => simp [walkCost]
  | cons h p ih =>
    rw [SimpleGraph.Walk.reverse_cons, walkCost_append, ih]
    simp [walkCost, add_comm, Sym2.eq_swap]

/-- The cost of a walk is monotone in the weights. -/
theorem walkCost_mono {ω ω' : Config} (h : ∀ e, ω e ≤ ω' e) {u v : ℤ × ℤ} (p : grid.Walk u v) :
    walkCost ω p ≤ walkCost ω' p := by
  induction p with
  | nil => simp [walkCost]
  | cons h' p ih =>
    rw [walkCost_cons', walkCost_cons']
    exact add_le_add (h _) ih

/-- A walk of `n` steps along edges of weight at most `M` costs at most `M n`. -/
theorem walkCost_le_mul_length {ω : Config} {M : ℝ≥0} (h : ∀ e, ω e ≤ M) {u v : ℤ × ℤ} (p :
  grid.Walk u v) :
    walkCost ω p ≤ M * p.length := by
  induction p with
  | nil => simp [walkCost]
  | cons h' p ih =>
    rw [walkCost_cons', SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one, mul_add, mul_one,
      add_comm]
    exact add_le_add ih (h _)

/-- Erasing loops does not increase the cost. -/
theorem walkCost_bypass_le (ω : Config) {u v : ℤ × ℤ} (p : grid.Walk u v) :
    walkCost ω p.bypass ≤ walkCost ω p := by
  classical
  unfold walkCost
  refine ((SimpleGraph.Walk.darts_bypass_sublist_darts p).map _).sum_le_sum ?_
  intro a _
  exact zero_le

/-- The bounded minimum is at most the cost of any walk of at most `L` steps (its loop erasure
competes).
-/
theorem boundedMinimum_le_of_walk (ω : Config) {x y : ℤ × ℤ} {L : ℕ} (γ : grid.Walk x y) (hγ :
  γ.length ≤ L) :
    boundedMinimum ω x y L ≤ (walkCost ω γ : ℝ≥0∞) := by
  classical
  refine (boundedMinimum_le_walkCost ω (γ := γ.bypass)
    ⟨γ.bypass_isPath, (SimpleGraph.Walk.length_bypass_le_length γ).trans hγ⟩).trans ?_
  exact_mod_cast walkCost_bypass_le ω γ

/-! ### Coordinate paths -/

/-- A step between neighbours is crossed through a detour route of at most nine steps; the bond
depends only on the
step. -/
theorem exists_bond_walk {x x' : ℤ × ℤ} (hx : grid.Adj x x') :
    ∃ b : (ℤ × ℤ) × Bool, ∀ ω : Config, ∃ γ : grid.Walk x x', γ.length ≤ 9 ∧
      walkCost ω γ = detourCost ω b.1 b.2 := by
  rw [gridAdj_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨(x, false), fun ω => by
      obtain ⟨γ, h1, h2⟩ := exists_walk_detourCost ω x
      exact ⟨γ, h1, h2⟩⟩
  · exact ⟨(x, true), fun ω => by
      obtain ⟨γ, h1, h2⟩ := exists_walk_detourCost_vertical ω x
      exact ⟨γ, h1, h2⟩⟩
  · exact ⟨(x', false), fun ω => by
      obtain ⟨γ, h1, h2⟩ := exists_walk_detourCost ω x'
      exact ⟨γ.reverse, by simpa using h1, by rw [walkCost_reverse, h2]⟩⟩
  · exact ⟨(x', true), fun ω => by
      obtain ⟨γ, h1, h2⟩ := exists_walk_detourCost_vertical ω x'
      exact ⟨γ.reverse, by simpa using h1, by rw [walkCost_reverse, h2]⟩⟩

/-- A point at `ℓ¹`-distance `n + 1` from `y` has a neighbour at `ℓ¹`-distance `n`. -/
theorem exists_adj_closer {x y : ℤ × ℤ} {n : ℕ} (h : (y.1 - x.1).natAbs + (y.2 - x.2).natAbs = n +
1) :
    ∃ x' : ℤ × ℤ, grid.Adj x x' ∧ (y.1 - x'.1).natAbs + (y.2 - x'.2).natAbs = n := by
  by_cases h1 : x.1 < y.1
  · exact ⟨x + (1, 0), gridAdj_iff.2 (Or.inl rfl), by simp; omega⟩
  by_cases h2 : y.1 < x.1
  · refine ⟨x - (1, 0), gridAdj_iff.2 (Or.inr (Or.inr (Or.inl ?_))), by simp; omega⟩
    ext <;> simp
  by_cases h3 : x.2 < y.2
  · exact ⟨x + (0, 1), gridAdj_iff.2 (Or.inr (Or.inl rfl)), by simp; omega⟩
  · have h4 : y.2 < x.2 := by omega
    refine ⟨x - (0, 1), gridAdj_iff.2 (Or.inr (Or.inr (Or.inr ?_))), by simp; omega⟩
    ext <;> simp

/-- A coordinate path from `x` to `y` crossing each of its `n` bonds through a detour route: the
list of bonds is
independent of the weights; for each weight configuration there is a walk of at most `9 n` steps
  whose cost is at most
the sum of the detour costs of the bonds. -/
theorem exists_detour_walk : ∀ (n : ℕ) (x y : ℤ × ℤ), (y.1 - x.1).natAbs + (y.2 - x.2).natAbs = n →
    ∃ bonds : List ((ℤ × ℤ) × Bool), bonds.length = n ∧ ∀ ω : Config, ∃ γ : grid.Walk x y, γ.length
    ≤ 9 * n ∧
      (walkCost ω γ : ℝ≥0∞) ≤ (bonds.map fun b => (detourCost ω b.1 b.2 : ℝ≥0∞)).sum := by
  intro n
  induction n with
  | zero =>
    intro x y h
    have hxy : x = y := by ext <;> omega
    subst hxy
    exact ⟨[], rfl, fun ω => ⟨SimpleGraph.Walk.nil, by simp, by simp [walkCost]⟩⟩
  | succ n ih =>
    intro x y h
    obtain ⟨x', hx, hx'⟩ := exists_adj_closer h
    obtain ⟨b, hb⟩ := exists_bond_walk hx
    obtain ⟨bonds, hlen, hbonds⟩ := ih x' y hx'
    refine ⟨b :: bonds, by simp [hlen], fun ω => ?_⟩
    obtain ⟨γ₁, h1, h2⟩ := hb ω
    obtain ⟨γ₂, h3, h4⟩ := hbonds ω
    refine ⟨γ₁.append γ₂, ?_, ?_⟩
    · rw [SimpleGraph.Walk.length_append]
      omega
    · rw [walkCost_append, List.map_cons, List.sum_cons, h2]
      push_cast
      exact add_le_add le_rfl h4

end AhlbergHoffman.Strict.Improvement
