/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.LocalClockInterface.Attainment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Calibrated clock observations and admissible relaxation

Two distinct known depths and the common scale make the squared redshift
ratio invertible on the positive-rate domain. During relaxation, a
sign-reversing step can impose a further width constraint beyond
positivity at time zero.
-/

namespace LeanPool.LocalClockInterface

public section

/-- Width recovered from a squared redshift ratio at two calibrated depths and a known scale. -/
@[expose] def widthFromRedshift (deep shallow scale ratio : Rat) : Rat :=
  scale * (ratio * (deep - 1) + (1 - shallow)) / (ratio - 1)

/-- For distinct ordered depths and a positive deeper squared rate, the observed
squared redshift ratio is above one and recovers the common nonnegative width. -/
theorem widthFromRedshift_eq {deep shallow H sigma ratio : Rat} (hH : 0 < H)
    (hs : 0 ≤ sigma) (hdepth : shallow < deep) (hr : 0 < rateSq deep H sigma)
    (hread : redshiftSq deep shallow H sigma = ratio) :
    1 < ratio ∧ widthFromRedshift deep shallow H ratio = sigma := by
  have hratio := (redshiftSq_gt_one hH hs hdepth hr).trans_eq hread
  have hscale : H + sigma ≠ 0 := by linarith
  change rateSq shallow H sigma / rateSq deep H sigma = ratio at hread
  have hmul := (div_eq_iff hr.ne').mp hread
  unfold rateSq effDepth at hmul
  have hcross : H + sigma - shallow * H = ratio * (H + sigma - deep * H) := by
    calc
      H + sigma - shallow * H = (1 - shallow * H / (H + sigma)) * (H + sigma) := by
        field_simp
      _ = (ratio * (1 - deep * H / (H + sigma))) * (H + sigma) := by rw [hmul]
      _ = ratio * (H + sigma - deep * H) := by field_simp
  refine ⟨hratio, ?_⟩
  unfold widthFromRedshift
  apply (div_eq_iff (sub_pos.mpr hratio).ne').mpr
  nlinarith only [hcross]

private theorem relax_below_one {target gain start : Rat} (hg : 0 < gain) (hg2 : gain < 2) :
    (∀ n : Nat, relaxIter target gain start n < 1) ↔
      start < 1 ∧ if gain < 1 then target ≤ 1 else relaxIter target gain start 1 < 1 := by
  constructor
  · intro hall
    refine ⟨hall 0, ?_⟩
    split
    · by_contra! htarget
      obtain ⟨n, hn⟩ := deviation_tolerance
        (target := target) (x := start) hg hg2 (sub_pos.mpr htarget)
      have h := neg_le_absR (relaxIter target gain start n - target)
      linarith [hall n]
    · exact hall 1
  · rintro ⟨hstart, hcondition⟩
    by_cases hgain : gain < 1
    · have htarget : target ≤ 1 := by simpa [hgain] using hcondition
      intro n
      induction n with
      | zero => exact hstart
      | succ n ih =>
        rw [relaxIter_succ]
        nlinarith only [mul_pos (sub_pos.mpr hgain) (sub_pos.mpr ih),
          mul_nonneg hg.le (sub_nonneg.mpr htarget)]
    · have hone : relaxIter target gain start 1 < 1 := by simpa [hgain] using hcondition
      have ht : target < 1 := by
        rw [relaxIter_one] at hone
        by_contra! htarget
        have hprev :=
          mul_nonneg (sub_nonneg.mpr (le_of_not_gt hgain)) (sub_pos.mpr hstart).le
        nlinarith only [hone, hprev, mul_nonneg hg.le (sub_nonneg.mpr htarget)]
      have hstep (n : Nat) (hn : relaxIter target gain start n < 1) :
          relaxIter target gain start (n + 1 + 1) < 1 := by
        rw [relaxIter_succ, relaxIter_succ]
        nlinarith only [
          mul_nonneg (sq_nonneg (1 - gain)) (sub_pos.mpr hn).le,
          mul_pos (mul_pos hg (sub_pos.mpr hg2)) (sub_pos.mpr ht)]
      have hpair (n : Nat) : relaxIter target gain start n < 1 ∧
          relaxIter target gain start (n + 1) < 1 := by
        induction n with
        | zero => exact ⟨hstart, hone⟩
        | succ n ih => exact ⟨ih.2, hstep n ih.1⟩
      exact fun n => (hpair n).1

/-- The width must clear the initial depth threshold. For a gain strictly below one,
all squared-rate samples stay positive precisely when the target depth is at most one.
From unit gain through the sign-reversing stable regime, the first update must also
have positive squared rate. -/
theorem all_clock_samples_positive_iff {depth H sigma target gain : Rat} (hH : 0 < H)
    (hs : 0 ≤ sigma) (hg : 0 < gain) (hg2 : gain < 2) :
    (∀ n : Nat, 0 < 1 - relaxIter target gain (effDepth depth H sigma) n) ↔
      H * (depth - 1) < sigma ∧
        if gain < 1 then target ≤ 1
        else relaxIter target gain (effDepth depth H sigma) 1 < 1 := by
  simp only [sub_pos]
  rw [relax_below_one hg hg2]
  have initial : effDepth depth H sigma < 1 ↔ H * (depth - 1) < sigma :=
    sub_pos.symm.trans (rateSq_pos_iff hH hs)
  rw [initial]

end

end LeanPool.LocalClockInterface
