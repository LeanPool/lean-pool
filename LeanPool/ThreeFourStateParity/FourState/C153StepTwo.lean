/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.ThreeFourStateParity.FourState.C153SlowMass
/-! # Exact binomial remainder for translation on either parity lattice -/

@[expose] public section

noncomputable section
open scoped lp

namespace C153.SlowParity

open FastSmoothing IntegerSmoothing

private def changeTwo (j : ℤ) (f : Mass) : Mass :=
  shift (2 * j) (diffTwo f) - diffTwo f

/-- After removing the constant and linear terms, a translation by `2*j`
has coefficient `j*(j-1)/2`, for both signs of the skew. -/
def remainderTwo (j : ℤ) (f : Mass) : Mass :=
  shift (2 * j) f - f - (j : ℝ) • diffTwo f

private theorem change_succ (j : ℤ) (f : Mass) :
    changeTwo (j + 1) f = changeTwo j f + shift (2 * j) (diffTwo (diffTwo f)) := by
  ext x
  simp only [changeTwo, diffTwo, FunLike.coe_sub, FunLike.coe_add,
    Pi.sub_apply, Pi.add_apply, shift_apply]
  rw [show x - 2 * (j + 1) = x - 2 * j - 2 by omega]
  ring

private theorem remainder_succ (j : ℤ) (f : Mass) :
    remainderTwo (j + 1) f = remainderTwo j f + changeTwo j f := by
  ext x
  simp only [remainderTwo, changeTwo, diffTwo, FunLike.coe_sub, FunLike.coe_add, FunLike.coe_smul,
    Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, shift_apply, Int.cast_add, Int.cast_one]
  rw [show x - 2 * (j + 1) = x - 2 * j - 2 by omega]
  ring

private theorem change_pred (j : ℤ) (f : Mass) :
    changeTwo (j - 1) f = changeTwo j f - shift (2 * (j - 1)) (diffTwo (diffTwo f)) := by
  have h := change_succ (j - 1) f
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

private theorem remainder_pred (j : ℤ) (f : Mass) :
    remainderTwo (j - 1) f = remainderTwo j f - changeTwo (j - 1) f := by
  have h := remainder_succ (j - 1) f
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

private theorem forward_two (f : Mass) (n : ℕ) :
    ‖changeTwo (n : ℤ) f‖ ≤ (n : ℝ) * ‖diffTwo (diffTwo f)‖ ∧
      ‖remainderTwo (n : ℤ) f‖ ≤ ((n : ℝ) * ((n : ℝ) - 1) / 2) * ‖diffTwo (diffTwo f)‖ := by
  induction n with
  | zero => simp [changeTwo, remainderTwo]
  | succ n ih =>
    push_cast
    constructor
    · rw [change_succ]
      refine (norm_add_le _ _).trans ?_
      rw [norm_shift, add_mul, one_mul]
      exact add_le_add ih.1 (le_refl _)
    · rw [remainder_succ]
      calc
        _ ≤ ‖remainderTwo (n : ℤ) f‖ + ‖changeTwo (n : ℤ) f‖ := norm_add_le _ _
        _ ≤ _ := (add_le_add ih.2 ih.1).trans_eq (by ring)

private theorem backward_two (f : Mass) (n : ℕ) :
    ‖changeTwo (-(n : ℤ)) f‖ ≤ (n : ℝ) * ‖diffTwo (diffTwo f)‖ ∧
      ‖remainderTwo (-(n : ℤ)) f‖ ≤ ((n : ℝ) * ((n : ℝ) + 1) / 2) * ‖diffTwo (diffTwo f)‖ := by
  induction n with
  | zero => simp [changeTwo, remainderTwo]
  | succ n ih =>
    push_cast
    rw [show -((n : ℤ) + 1) = -(n : ℤ) - 1 by omega]
    have hc : ‖changeTwo (-(n : ℤ) - 1) f‖ ≤ ((n : ℝ) + 1) * ‖diffTwo (diffTwo f)‖ := by
      rw [change_pred]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_shift, add_mul, one_mul]
      exact add_le_add ih.1 (le_refl _)
    refine ⟨hc, ?_⟩
    rw [remainder_pred]
    exact (norm_sub_le _ _).trans ((add_le_add ih.2 hc).trans_eq (by ring))

/-- The all-integer parity remainder bound needed in (D.4). -/
theorem norm_remainderTwo (j : ℤ) (f : Mass) :
    ‖remainderTwo j f‖ ≤ (((j : ℝ) * ((j : ℝ) - 1)) / 2) * ‖diffTwo (diffTwo f)‖ := by
  cases j with
  | ofNat n => exact (forward_two f n).2
  | negSucc n =>
    change ‖remainderTwo (-((n + 1 : ℕ) : ℤ)) f‖ ≤
      (((-((n + 1 : ℕ) : ℤ) : ℤ) : ℝ) *
        (((-((n + 1 : ℕ) : ℤ) : ℤ) : ℝ) - 1)) / 2 * ‖diffTwo (diffTwo f)‖
    refine (backward_two f (n + 1)).2.trans_eq ?_
    rw [Int.cast_neg, Int.cast_natCast]
    ring

end C153.SlowParity
