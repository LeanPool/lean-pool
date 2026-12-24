/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200PaperRead
public import LeanPool.ConservedThermalRegister.LogDesign

/-! # Elapsed -/

@[expose] public section
noncomputable section
namespace C200.Physical.Patch.Array

/-- The interval actually fed to the Poissonized process in `paperRead`, in
physical time (not in proposals or in discrete ticks). -/
def paperElapsed (d m : ℕ) (u T η : ℝ) : ℝ :=
  readInterval u T 1 ((2 * clockBase d m η) * (paperGap d m T η : ℝ) / 2) (d + 2)

/-- Each of K ordered report intervals on the explicit sparse array has the
same deterministic physical duration. The bound counts all K, at the actual
rates of the old clocks, anchors, and marked dry contacts. -/
theorem total_elapsed_poly {d : ℕ} (hd : 0 < d) (K : ℕ) (u : ℝ) {T η p : ℝ} (hT : 0 < T)
    (hη : 0 < η) (hη1 : η ≤ 1) (hfloor : ((d : ℝ) + 2) ^ (-p) ≤ η) :
    K * paperElapsed d (logBudget d) u T η ≤
      (K * readExponent u T 1 * rateScale T) * ((d : ℝ) + 2) ^ (p + 10 * costSlope T + 1) :=
  by
  let D : ℝ := d + 2
  let q : ℝ := p + 10 * costSlope T
  let b : ℝ := (2 * clockBase d (logBudget d) η) * (paperGap d (logBudget d) T η : ℝ)
  let r := readExponent u T 1
  have hp : 0 < D := by dsimp [D]; positivity
  have hscale : 0 < rateScale T := (by norm_num : (0 : ℝ) < 1).trans_le (le_max_left _ _)
  have hrat : D ^ (-q) / rateScale T ≤ b := logBudget_clock hd hT hη hη1 hfloor
  have hb : 0 < b := (div_pos (Real.rpow_pos_of_pos hp _) hscale).trans_le hrat
  have hr : 0 ≤ r := by dsimp [r, readExponent]; positivity
  have invp : 1 ≤ rateScale T * D ^ q * b :=
    by
    have a := (div_le_iff₀ hscale).mp hrat
    have aq := mul_le_mul_of_nonneg_right a (Real.rpow_nonneg hp.le q)
    rw [← Real.rpow_add hp, neg_add_cancel, Real.rpow_zero] at aq
    linarith only [aq, mul_comm b (rateScale T), mul_assoc b (rateScale T) (D ^ q),
      mul_comm b (rateScale T * D ^ q)]
  have rp : D ^ (q + 1) = D ^ q * D := by rw [Real.rpow_add hp, Real.rpow_one]
  change
    (K : ℝ) * (r * ((d + 2 : ℕ) : ℝ) / (2 * (b / 2))) ≤ (K * r * rateScale T) * D ^ (q + 1)
  rw [show ((d + 2 : ℕ) : ℝ) = D by dsimp [D]; push_cast; rfl, show 2 * (b / 2) = b by ring,
    rp]
  rw [← mul_div_assoc, div_le_iff₀ hb]
  nlinarith only [mul_le_mul_of_nonneg_left invp (show 0 ≤ (K : ℝ) * r * D by positivity)]
end C200.Physical.Patch.Array
