/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Zeros with all coordinates nonzero for diagonal ternary quadratic forms

Adapted and generalized from EulerArchivesProofs, module `E445`.

Over a finite field `F`, the equation `a x² + b y² + c z² = 0` with nonzero coefficients always
has a nontrivial solution. This file decides when it has one with `x`, `y` and `z` all nonzero,
whatever the coefficients: exactly when `F` does not have `2`, `3` or `5` elements.

For the prime fields this corrects Theorem VI of L. Euler, *Novae demonstrationes circa
resolutionem numerorum in quadrata* (E445), which is stated there for every prime.

In odd characteristic, a zero with `y = 0` is moved along the conic by a parameter `t`. At most
four nonzero values of `t` give a zero coordinate, so more than five elements suffice. In
characteristic two every element is a square and the equation is linear.

## Main statement

* `FiniteField.forall_exists_ne_zero_sum_mul_sq_eq_zero_iff`
-/

public section

namespace FiniteField

variable {F : Type*} [Field F]

/-- A zero with `y = 0` can be moved to one with no zero coordinate, by means of a suitable `t`. -/
private theorem exists_ne_zero_of_add_eq_zero {a b c x t : F} (h2 : (2 : F) ≠ 0) (ha : a ≠ 0)
    (hx : x ≠ 0) (ht : t ≠ 0) (hab : b ^ 2 * t ^ 4 ≠ a ^ 2) (h : a * x ^ 2 + c = 0) :
    ∃ x y z : F, x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ a * x ^ 2 + b * y ^ 2 + c * z ^ 2 = 0 := by
  have h1 : (b * t ^ 2 - a) * (b * t ^ 2 + a) ≠ 0 := fun h0 ↦ hab (by linear_combination h0)
  refine ⟨x * (b * t ^ 2 - a), 2 * a * x * t, b * t ^ 2 + a,
    mul_ne_zero hx (left_ne_zero_of_mul h1), by simp [h2, ha, hx, ht],
    right_ne_zero_of_mul h1, ?_⟩
  linear_combination (b * t ^ 2 + a) ^ 2 * h

variable [Fintype F]

/-- In a field with more than five elements, `b ^ 2 * t ^ 4 = a ^ 2` fails for some `t ≠ 0`. -/
private theorem exists_mul_pow_four_ne {a b : F} (hF : 5 < Fintype.card F) (hb : b ≠ 0) :
    ∃ t : F, t ≠ 0 ∧ b ^ 2 * t ^ 4 ≠ a ^ 2 := by
  classical
  by_contra! hno
  have hsub : (Finset.univ.erase (0 : F)) ⊆ (Polynomial.nthRoots 4 (a ^ 2 / b ^ 2)).toFinset := by
    intro t ht
    rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots (by norm_num)]
    have := hno t (Finset.ne_of_mem_erase ht)
    field_simp
    linear_combination this
  have h1 := (Finset.card_le_card hsub).trans
    ((Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots 4 _))
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at h1
  omega

/-- Odd characteristic. -/
private theorem exists_ne_zero_of_odd {a b c : F} (hF : 5 < Fintype.card F)
    (h2 : ringChar F ≠ 2) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    ∃ x y z : F, x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ a * x ^ 2 + b * y ^ 2 + c * z ^ 2 = 0 := by
  have h2' : (2 : F) ≠ 0 := Ring.two_ne_zero h2
  obtain ⟨x, y, h⟩ := FiniteField.exists_root_sum_quadratic
    (f := Polynomial.C a * Polynomial.X ^ 2)
    (g := Polynomial.C b * Polynomial.X ^ 2 + Polynomial.C c)
    (Polynomial.degree_C_mul_X_pow 2 ha) (by compute_degree!) (odd_card_of_char_ne_two h2)
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X] at h
  by_cases hy : y = 0
  · subst hy
    have h' : a * x ^ 2 + c = 0 := by linear_combination h
    obtain ⟨t, ht, hab⟩ := exists_mul_pow_four_ne (a := a) hF hb
    exact exists_ne_zero_of_add_eq_zero h2' ha
      (by rintro rfl; exact hc (by linear_combination h')) ht hab h'
  by_cases hx : x = 0
  · subst hx
    obtain ⟨t, ht, hab⟩ := exists_mul_pow_four_ne (a := b) hF ha
    obtain ⟨u, v, w, hu, hv, hw, e⟩ :=
      exists_ne_zero_of_add_eq_zero (c := c) h2' hb hy ht hab (by linear_combination h)
    exact ⟨v, u, w, hv, hu, hw, by linear_combination e⟩
  · exact ⟨x, y, 1, hx, hy, one_ne_zero, by linear_combination h⟩

/-- Characteristic two, where every element is a square. -/
private theorem exists_ne_zero_of_char_two {a b c : F} (hF : 2 < Fintype.card F)
    (h2 : ringChar F = 2) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    ∃ x y z : F, x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ a * x ^ 2 + b * y ^ 2 + c * z ^ 2 = 0 := by
  classical
  have h2' : (2 : F) = 0 := by
    have := ringChar.Nat.cast_ringChar (R := F)
    rw [h2] at this
    exact_mod_cast this
  obtain ⟨v, hv⟩ : ∃ v : F, v ∉ ({0, 1} : Finset F) := by
    by_contra! hno
    have := Finset.card_le_card fun v (_ : v ∈ Finset.univ) ↦ hno v
    have h3 : ({0, 1} : Finset F).card ≤ 2 := Finset.card_le_two
    rw [Finset.card_univ] at this
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
  have hw : 1 + v ≠ 0 := fun h ↦ hv.2 (by linear_combination h - h2')
  have key {d u : F} (hd : d ≠ 0) (hu : u ≠ 0) : ∃ x : F, x ≠ 0 ∧ d * x ^ 2 = u := by
    obtain ⟨x, hx⟩ := isSquare_of_char_two h2 (u / d)
    refine ⟨x, ?_, by rw [pow_two, ← hx, mul_div_cancel₀ _ hd]⟩
    rintro rfl
    exact div_ne_zero hu hd (by simpa using hx)
  obtain ⟨x, hx, ex⟩ := key ha one_ne_zero
  obtain ⟨y, hy, ey⟩ := key hb hv.1
  obtain ⟨z, hz, ez⟩ := key hc hw
  exact ⟨x, y, z, hx, hy, hz, by rw [ex, ey, ez]; linear_combination (1 + v) * h2'⟩

/-- **Euler's theorem on `a x² + b y² + c z²`** over a finite field: all these forms with nonzero
coefficients have a zero with three nonzero coordinates if and only if the field does not have
`2`, `3` or `5` elements. -/
theorem forall_exists_ne_zero_sum_mul_sq_eq_zero_iff :
    (∀ a b c : F, a ≠ 0 → b ≠ 0 → c ≠ 0 →
      ∃ x y z : F, x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ a * x ^ 2 + b * y ^ 2 + c * z ^ 2 = 0) ↔
    Fintype.card F ≠ 2 ∧ Fintype.card F ≠ 3 ∧ Fintype.card F ≠ 5 := by
  have hcard := cast_card_eq_zero F
  refine ⟨fun h ↦ ⟨fun hF ↦ ?_, fun hF ↦ ?_, fun hF ↦ ?_⟩, fun ⟨h2, h3, h5⟩ a b c ha hb hc ↦ ?_⟩
  · obtain ⟨x, y, z, hx, hy, hz, e⟩ := h 1 1 1 one_ne_zero one_ne_zero one_ne_zero
    have ex := pow_card_sub_one_eq_one x hx
    have ey := pow_card_sub_one_eq_one y hy
    have ez := pow_card_sub_one_eq_one z hz
    rw [hF] at ex ey ez hcard
    simp only [Nat.reduceSub, pow_one] at ex ey ez
    subst ex ey ez
    push_cast at hcard
    exact one_ne_zero (α := F) (by linear_combination e - hcard)
  · obtain ⟨x, y, z, hx, hy, hz, e⟩ := h 1 1 (-1) one_ne_zero one_ne_zero (by simp)
    have ex := pow_card_sub_one_eq_one x hx
    have ey := pow_card_sub_one_eq_one y hy
    have ez := pow_card_sub_one_eq_one z hz
    rw [hF] at ex ey ez
    simp only [Nat.reduceSub] at ex ey ez
    exact one_ne_zero (α := F) (by linear_combination e - ex - ey + ez)
  · obtain ⟨x, y, z, hx, hy, hz, e⟩ := h 1 1 1 one_ne_zero one_ne_zero one_ne_zero
    have sq {u : F} (hu : u ≠ 0) : u ^ 2 = 1 ∨ u ^ 2 = -1 := by
      have := pow_card_sub_one_eq_one u hu
      rw [hF] at this
      simp only [Nat.reduceSub] at this
      have h0 : (u ^ 2 - 1) * (u ^ 2 + 1) = 0 := by linear_combination this
      rcases mul_eq_zero.1 h0 with h1 | h1
      · exact .inl (by linear_combination h1)
      · exact .inr (by linear_combination h1)
    rw [hF] at hcard
    push_cast at hcard
    rcases sq hx with ex | ex <;> rcases sq hy with ey | ey <;> rcases sq hz with ez | ez <;>
      rw [ex, ey, ez] at e <;> apply one_ne_zero (α := F)
    · linear_combination 2 * e - hcard
    all_goals first
      | linear_combination e
      | linear_combination -e
      | linear_combination -2 * e - hcard
  · by_cases hc2 : ringChar F = 2
    · have := Fintype.one_lt_card (α := F)
      exact exists_ne_zero_of_char_two (by omega) hc2 ha hb hc
    · have := Fintype.one_lt_card (α := F)
      have hodd := odd_card_of_char_ne_two hc2
      exact exists_ne_zero_of_odd (by omega) hc2 ha hb hc

end FiniteField
