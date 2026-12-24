/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Shift.Error

/-! # Enclosing the two exponential weights -/

public section
namespace Lieb.Shift
open Scalar Real LiebAll.Cycles

/-- The real integral bound obtained by decoding the difference and dividing by the common
quadrature normalization. -/
@[expose] noncomputable def Diff.score (d : Diff) :=
  ((d.p:ℝ)-d.q)/(1000000000*12800*scale*exp 8)

theorem Diff.add_score (d e : Diff) : (d.add e).score = d.score + e.score := by
  unfold add score
  push_cast
  ring

theorem Diff.score_nonneg {d : Diff} (hd : d.ok = true) : 0 ≤ d.score := by
  have : d.q ≤ d.p := of_decide_eq_true hd
  exact div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr this)) (by positivity)

theorem coord_mono {j k : ℕ} (h : j ≤ k) : (coord j).val ≤ (coord k).val := by
  simp only [coord,Frac.val_mk]
  gcongr

theorem remaining_eq {j : ℕ} (h : j ≤ 320) : (remaining j).val = 8 - (coord j).val := by
  have hj : j*j ≤ 102400 := Nat.mul_le_mul h h
  simp only [remaining,coord,Frac.val_mk,Nat.cast_sub hj]
  push_cast
  ring

theorem Diff.term_le (d : Diff) {j : ℕ} (hj : j ≤ 320) (w : ℕ) :
    (d.term j w).score ≤ d.val * (w/12800 * exp (-(coord j).val)) := by
  have hv : (remaining j).valid = true := by
    unfold remaining Frac.valid
    simp only [decide_eq_true_eq]
    omega
  have hs := Nat.cast_pos (α := ℝ) |>.mpr scale_pos
  have hlo := (remaining j).down_exp
  have hhi := Frac.exp_up hv
  rw [remaining_eq hj, sub_eq_add_neg, exp_add] at hlo hhi
  change ((remaining j).down.num:ℝ)/scale ≤ _ at hlo
  change _ ≤ ((remaining j).up.num:ℝ)/scale at hhi
  have hp := mul_le_mul_of_nonneg_left ((div_le_iff₀ hs).mp hlo)
    (show 0 ≤ (d.p:ℝ)*w by positivity)
  have hq := mul_le_mul_of_nonneg_left ((le_div_iff₀ hs).mp hhi)
    (show 0 ≤ (d.q:ℝ)*w by positivity)
  unfold term score val
  push_cast
  rw [div_le_iff₀ (by positivity)]
  linear_combination hp + hq

theorem Diff.entry_le (d : Diff) {j : ℕ} (hj : j + 1 ≤ 320) (w : ℕ → ℕ) :
    (d.entry j w).score ≤ d.val *
      (w j / 12800 * exp (-(coord j).val) - w (j+1) / 12800 * exp (-(coord (j+1)).val)) := by
  rw [entry, add_score]
  refine (add_le_add (d.term_le (Nat.le_of_succ_le hj) _) (d.flip.term_le hj _)).trans_eq ?_
  unfold flip val
  ring

end Lieb.Shift
