/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.RootRamp

/-! From exceptional-set bounds to Euclidean almost periods. -/

@[expose] public noncomputable section
namespace BGT.Root
open Matrix Walks Finset Equiv Spectral

variable {ι : Type} [Fintype ι] {B k : ℕ} {v : ι → ℝ} {a b d : ℝ}

theorem unit_direction (p : 0 < len v) : len (direction v) = 1 := by
  rw [direction, len_smul, abs_of_pos (inv_pos.mpr p), inv_mul_cancel₀ p.ne']

namespace Ramp
variable (R : Ramp v B k)

theorem len_pos (kp : 0 < k) : 0 < len R.raw := by
  have p := (Nat.cast_pos.mpr kp).trans_le R.lower
  exact lt_of_le_of_ne (len_nn _) (fun e => by rw [← e] at p; norm_num at p)

theorem support {z : ι} (nz : direction R.raw z ≠ 0) : 0 < v z := by
  apply R.pos
  exact fun e => nz (by simp [direction, e])

end Ramp

variable [DecidableEq ι] {s : Perm ι}

theorem jump_direction (h : 0 < len v) (dp : 0 ≤ d)
    (bound : len (jump v s) ^ 2 ≤ len v ^ 2 * d ^ 2) : len (jump (direction v) s) ≤ d := by
  rw [direction, jump, mulVec_smul, ← smul_sub, len_smul, abs_of_pos (inv_pos.mpr h),
    inv_mul_le_iff₀ h]
  apply le_of_sq_le_sq _ (mul_nonneg h.le dp)
  rw [mul_pow]
  exact bound

theorem jump_square (v : ι → ℝ) (s : Perm ι) :
    len (jump v s) ^ 2 = ∑ z, (v (s z) - v z) ^ 2 := by
  rw [← jump_inv, len_sq, normSq]
  simp only [jump, Pi.sub_apply, Local.Paths.shift_apply]
  rfl

open Classical in
omit [DecidableEq ι] in
theorem sum_with_errors (g : ι → ℝ) (E F : Finset ι) (bd : ∀ z, |g z| ≤ 1)
    (small : ∀ z ∉ E, |g z| ≤ a) (supp : ∀ z ∉ F, g z = 0) :
    ∑ z, (g z) ^ 2 ≤ E.card + F.card * a ^ 2 := by
  have p (z) : (g z) ^ 2 ≤ (if z ∈ E then (1 : ℝ) else 0) + (if z ∈ F then a ^ 2 else 0) := by
    by_cases hz : z ∈ F
    · rw [ite_eq_left hz]
      split
      · have d := pow_le_pow_left₀ (abs_nonneg _) (bd z) 2
        rw [sq_abs] at d
        linarith only [d, sq_nonneg a]
      rw [zero_add, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (small z (by assumption)) _
    rw [supp z hz]
    split_ifs <;> norm_num
  apply (sum_le_sum (s := univ) (fun z _ => p z)).trans_eq
  simp only [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const,
    nsmul_eq_mul, mul_one]

namespace Ramp
variable (R : Ramp v B k)

theorem jump_bound (h : Almost v s a b) :
    len (jump R.raw s) ^ 2 ≤ b + (4 * len R.raw ^ 2) * (B * a) ^ 2 := by
  obtain ⟨E, sz, small⟩ := h
  have car := exceptions s R.small R.small
  rw [jump_square]
  apply le_trans _ (add_le_add sz (mul_le_mul_of_nonneg_right
    (car.trans_eq (by ring : 2 * len R.raw ^ 2 + 2 * len R.raw ^ 2 = 4 * len R.raw ^ 2))
        (sq_nonneg _)))
  apply sum_with_errors
  · intro z
    rw [abs_le]
    constructor <;> linarith [R.bd z, R.bd (s z)]
  · exact fun z hz => (R.diff _ _).trans (mul_le_mul_of_nonneg_left (small z hz) (Nat.cast_nonneg
      _))
  intro z hz
  obtain ⟨p, q⟩ := safe hz
  rw [not_ne_iff.mp (mt (R.supp _) p), not_ne_iff.mp (mt (R.supp _) q), sub_self]

theorem near (kp : 0 < k) (dp : 0 ≤ d) {η : ℝ}
    (room : 2 * η ^ 2 + 4 * (B * (2 * η)) ^ 2 ≤ d ^ 2)
    (h : Almost v s (2 * η) (2 * ((k : ℝ) * η ^ 2))) :
    len (jump (direction R.raw) s) ≤ d := by
  apply jump_direction (R.len_pos kp) dp
  linarith only [R.jump_bound h, mul_le_mul_of_nonneg_left room (sq_nonneg (len R.raw)),
    mul_le_mul_of_nonneg_right R.lower (sq_nonneg η)]

end Ramp
end BGT.Root
