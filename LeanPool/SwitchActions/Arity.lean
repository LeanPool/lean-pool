/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.SwitchActions.Directions

/-!
# Pairs and independent triples for switches fixing zero

For a color-preserving switch fixing zero, every pair admits additive interpolation. For the
switch on the complement of the subgroup, two strict size tests characterize the obstruction.
-/

@[expose] public section

namespace DiscreteTheory.Motion
noncomputable section

variable {G C : Type*} [AddCommGroup G]

/-- A color-preserving switch fixing zero admits additive color interpolation on each pair. -/
theorem linear_on_pairs (finiteG : Fintype G) (two : ∀ x : G, x + x = 0)
    (A : G → C) {u : G} (nz : u ≠ 0)
    (f : G → Bool) (valid : Preserves A (flip u f)) (fix0 : flip u f 0 = 0)
    (x y : G) :
    ∃ L : G → G, Preserves A L ∧ (∀ r s, L (r + s) = L r + L s) ∧
      L x = flip u f x ∧ L y = flip u f y := by
  have per := (criterion two A u f).mp valid
  have zero : f 0 = false := by
    cases e : f 0
    · rfl
    · simp [flip, e, nz] at fix0
  suffices localMatch : fits A (flip u f) x y 0 by
    obtain ⟨L, h, a, b, c, _⟩ := localMatch
    exact ⟨L, h, a, b, c⟩
  by_contra bad
  obtain ⟨mem, eq⟩ := bad_triple two finiteG A u f per zero bad
  rw [add_zero] at mem
  rw [fix0, add_zero, add_zero] at eq
  have color := period_pair two per mem
  have same : flip u f x + flip u f y = x + y := by
    cases h : f x <;> simp [flip, color, h, add_add_add_comm x u y u, two]
  rw [same] at eq
  exact nz (add_left_cancel (eq.symm.trans (add_zero (x + y)).symm))

variable [Fintype G]
variable (two : ∀ x : G, x + x = 0)
include two

open scoped Classical in
lemma not_add_iff (H : AddSubgroup G) {u : G} (nz : u ≠ 0) :
    (¬∀ a b, flip u (outside H) (a + b) = flip u (outside H) a + flip u (outside H) b) ↔
      2 * Fintype.card H < Fintype.card G := by
  rw [outside_pair two H]
  constructor
  · intro no
    by_contra bad
    apply no
    by_cases h : ∃ x, x ∉ H
    · obtain ⟨x, hx⟩ := h
      refine add_outside two H (x := x) ?_ u
      intro y
      exact or_iff_not_imp_left.mpr (fun hy => by
        by_contra e
        exact bad ⟨y, x, hy, hx, e⟩)
    · have mem (x : G) : x ∈ H := by
        by_contra t
        exact h ⟨x, t⟩
      intro a b
      simp [flip, outside, mem]
  · rintro ⟨x, y, hx, hy, hxy⟩ add
    have key := add x y
    simp only [flip, outside, hx, hy, hxy, not_false_eq_true, decide_true, ↓reduceIte] at key
    rw [add_add_add_comm x u y u, two, add_zero] at key
    exact nz (add_left_cancel (key.trans (add_zero (x + y)).symm))

open scoped Classical in
/-- The complement switch has a triple obstruction iff both strict inequalities hold. -/
theorem cutoff (A : G → C) {u : G} (nz : u ≠ 0) :
    let π := flip u (outside (spanAt A u))
    Preserves A π ∧ π 0 = 0 ∧
      (obstruction A π ↔ 2 < Fintype.card (spanAt A u) ∧
        2 * Fintype.card (spanAt A u) < Fintype.card G) := by
  refine ⟨keep_colors two A u le_rfl, by simp [flip, outside], ?_⟩
  rw [independent_test two A nz _ (keep_colors two _ _ le_rfl)
    (by simp [flip, outside]), not_add_iff two _ nz]

end
end DiscreteTheory.Motion
