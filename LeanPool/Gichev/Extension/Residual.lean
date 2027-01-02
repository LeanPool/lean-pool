/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Final.Conic

/-!
# Residual intersections in squared coordinates
-/

@[expose] public section

noncomputable section
namespace Conic
/-- The non-axis solution in squared coordinates, including its uniqueness. -/
theorem residual_intersection {a b c d e f : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hb : 5 * a < -b) (hbc : 5 * c < -b) (hd : 0 < d) (he : 0 < e) (hf : e < -f) :
    ∃ x y z : ℝ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 5 * y < x + z ∧ ∀ X Y Z : ℝ,
      (X + Y + Z = 1 ∧ a * X + b * Y + c * Z = 0 ∧ d * X + e * Y + f * Z = 0) ↔
        X = x ∧ Y = y ∧ Z = z := by
  let i := b * f - c * e
  let j := c * d - a * f
  let k := a * e - b * d
  let t := i + j + k
  have hn : 0 < -b := by linarith
  have hm : 0 < -f := by linarith
  have hi : 0 < i := by
    unfold i
    nlinarith only [mul_pos (show 0 < -b - c by linarith) he, mul_pos hn (sub_pos.mpr hf)]
  have hj : 0 < j := by unfold j; nlinarith only [mul_pos hc hd, mul_pos ha hm]
  have hk : 0 < k := by unfold k; nlinarith only [mul_pos ha he, mul_pos hn hd]
  have ht : 0 < t := by unfold t; linarith
  have eq : a * i + b * j + c * k = 0 := by unfold i j k; ring
  have eq' : d * i + e * j + f * k = 0 := by unfold i j k; ring
  refine ⟨i / t, j / t, k / t, div_pos hi ht, div_pos hj ht, div_pos hk ht, ?_, ?_⟩
  · rw [← mul_div_assoc, ← add_div, div_lt_div_iff_of_pos_right ht]
    apply lt_of_mul_lt_mul_left _ hn.le
    nlinarith only [eq, mul_pos (sub_pos.mpr hb) hi, mul_pos (sub_pos.mpr hbc) hk]
  intro X Y Z
  constructor
  · rintro ⟨hs, hu, hv⟩
    refine ⟨(eq_div_iff ht.ne').mpr ?_, (eq_div_iff ht.ne').mpr ?_, (eq_div_iff ht.ne').mpr ?_⟩
    · unfold t i j k
      linear_combination (b * f - c * e) * hs + (e - f) * hu + (c - b) * hv
    · unfold t i j k
      linear_combination (c * d - a * f) * hs + (f - d) * hu + (a - c) * hv
    · unfold t i j k
      linear_combination (a * e - b * d) * hs + (d - e) * hu + (b - a) * hv
  · rintro ⟨rfl, rfl, rfl⟩
    constructor
    · rw [← add_div, ← add_div, div_self ht.ne']
    constructor
    · rw [← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc, ← add_div, ← add_div, eq, zero_div]
    · rw [← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc, ← add_div, ← add_div, eq', zero_div]

theorem residual_axis {e f : ℝ} (he : 0 < e) (hf : e < -f) :
    ∃ r s : ℝ, 0 < r ∧ 0 < s ∧ s < r ∧ ∀ Y Z : ℝ,
      (Y + Z = 1 ∧ e * Y + f * Z = 0) ↔ Y = r ∧ Z = s := by
  have ht : 0 < e - f := by linarith
  refine ⟨-f / (e - f), e / (e - f), div_pos (by linarith) ht, div_pos he ht,
    (div_lt_div_iff_of_pos_right ht).mpr hf, ?_⟩
  intro Y Z
  constructor
  · rintro ⟨hs, hr⟩
    constructor
    · apply (eq_div_iff ht.ne').mpr
      linear_combination hr - f * hs
    · apply (eq_div_iff ht.ne').mpr
      linear_combination e * hs - hr
  · rintro ⟨rfl, rfl⟩
    constructor <;> field_simp <;> ring
end Conic
end
