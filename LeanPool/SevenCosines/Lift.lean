/-
Copyright (c) 2026 Florent Tariolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florent Tariolle
-/
/- Modified for Lean Pool. Imports, proofs and formatting adapted to the pinned toolchain. -/

module

public import LeanPool.SevenCosines.Axis

/-! # Lifting cyclotomic residue-field constraints -/

@[expose] public section

namespace Sept
noncomputable section
variable {K E : Type} [Field K] [Field E] [CharP E 2]
variable {m : ℕ} {f : Ints K →+* E} {x : K} {u : E}

/-- The algebraic equation characterizing the signed golden ratio and its reciprocal. -/
def Golden (x : K) := (x ^ 2 - 1) ^ 2 = x ^ 2

theorem Axis.lift (hm : Odd m) (h : Axis f m false x u) (hu : u ≠ 0) (h4 : u ^ 4 = u) :
    (u = 1 → x ^ 2 = 1) ∧ (u ≠ 1 → Golden x) := by
  obtain ⟨z, a, hz, ha, hza, rfl, hx⟩ := h
  have hn := odd_ne hm hz
  have h2 : tr z ^2 = tr (z ^ 2) + 2 := by unfold tr; field_simp; ring
  have he : x ^ 2 = tr z ^2 := by rcases hx with rfl | rfl <;> simp
  have H (j : ℕ) (hj : a ^ j + (a⁻¹) ^ j = a + a⁻¹) : z ^ j = z ∨ z ^ j = z⁻¹ := by
    rw [inv_pow] at hj
    have H1 : (z ^ j) ^ m = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul, hz, one_pow]
    rcases trace_equal (pow_ne_zero _ ha) ha hj with ht|ht
    · have hJ := hza.pow j
      rw [ht] at hJ
      exact Or.inl (hJ.lift_eq hza hm H1 hz)
    · have hJ := hza.pow j
      rw [ht] at hJ
      exact Or.inr (hJ.lift_eq (hza.inv ha) hm H1 (by rw [inv_pow, hz, inv_one]))
  have hne : tr z ≠ 2 := by
    intro ht
    have hz1 : z = 1 := by
      unfold tr at ht; field_simp at ht
      have hh : (z - 1) ^ 2 = 0 := by linear_combination ht
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hh)
    subst z
    have ha1 := hza.unique (atTwo.one f)
    apply hu
    rw [ha1, inv_one]
    grind only
  constructor
  · intro hu1
    have hh := H 2 (by rw [← show (a + a⁻¹) ^ 2 = a ^ 2 + (a⁻¹) ^ 2 by grind only, hu1, one_pow])
    have hh' : tr (z ^ 2) = tr z := by rcases hh with hh|hh <;> rw [hh]; simp [tr, add_comm]
    have h3 : (tr z - 2) * (tr z + 1) = 0 := by linear_combination h2 + hh'
    have h1 := (mul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr hne)
    rw [he, show tr z = -1 by linear_combination h1]
    norm_num
  · intro hu1
    have hh := H 4 (by rw [← show (a + a⁻¹) ^ 4 = a ^ 4 + (a⁻¹) ^ 4 by grind only, h4])
    have h3 : z ^ 4 = z⁻¹ := by
      apply hh.resolve_left
      intro heq
      have h3 : z ^ 3 = 1 := by
        apply mul_right_cancel₀ hn
        rw [← pow_succ, one_mul]; exact heq
      have h4 := hza.pow 3
      rw [h3] at h4
      have ha3 := h4.unique (atTwo.one f)
      have ha1 : a ≠ 1 := by intro h; apply hu; rw [h, inv_one]; grind only
      have h5 : a ^ 2 + a + 1 = 0 := by
        apply mul_right_cancel₀ (sub_ne_zero.mpr ha1)
        linear_combination ha3
      apply hu1
      field_simp
      linear_combination (norm := (clear * -; grind only)) h5
    have h5 : z ^ 5 = 1 := by rw [show (5 : ℕ) = 4 + 1 by decide, pow_succ, h3, inv_mul_cancel₀ hn]
    have hz1 : z ≠ 1 := by intro H; apply hne; rw [H]; simp [tr, one_add_one_eq_two]
    have hg : z ^ 4 + z ^ 3 + z ^ 2 + z + 1 = 0 := by
      apply mul_right_cancel₀ (sub_ne_zero.mpr hz1)
      linear_combination h5
    have h6 : tr z ^2 + tr z - 1 = 0 := by unfold tr; field_simp; linear_combination hg
    unfold Golden
    rw [he]
    linear_combination (tr z ^2 - tr z - 1) * h6

end
end Sept
