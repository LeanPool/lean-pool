/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativePhysicalFlip

/-! # Native Physical Reverse Clock -/

@[expose] public section

noncomputable section

open MeasureTheory Measure ProbabilityTheory Set Filter Metric
open scoped NNReal ENNReal BoundedContinuousFunction Topology ContDiff ComplexConjugate

namespace C201.AppendixB.Selector.Common.Restart
open _root_.C201.AppendixB.Selector.Cells
open _root_.C201.AppendixB.Path
open scoped unitInterval

namespace Actual

variable {ι : Type} [Fintype ι] [Nonempty ι] (R : Recipe ι)

theorem backint {s t : ℝ≥0} (h : s ≤ t) {f g : ℝ≥0 → ℝ} (c : Continuous f)
    (e : ∀ u ≤ t, g u = f (t - u)) :
    (∫ r in 0..(s : ℝ), g r.toNNReal) =
      (∫ r in 0..(t : ℝ), f r.toNNReal) - ∫ r in 0..((t - s : ℝ≥0) : ℝ), f r.toNNReal := by
  let F := fun r : ℝ => f r.toNNReal
  have k := c.comp continuous_real_toNNReal
  rw [NNReal.coe_sub h, eq_sub_iff_add_eq, add_comm]
  have a : (∫ r in 0..(s : ℝ), g r.toNNReal) = ∫ r in 0..(s : ℝ), F (t - r) := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le s.coe_nonneg] at hr
    dsimp only [F]
    rw [e _ (Real.toNNReal_le_iff_le_coe.mpr (hr.2.trans h))]
    congr 1
    apply NNReal.eq
    simp [NNReal.coe_sub_def, Real.coe_toNNReal _ hr.1]
  rw [a, intervalIntegral.integral_comp_sub_left, sub_zero]
  exact
    intervalIntegral.integral_add_adjacent_intervals (k.intervalIntegrable _ _)
      (k.intervalIntegrable _ _)

theorem sflip {s t : ℝ≥0} (h : s ≤ t) (z : SelectorState) :
    (selectorFlow R.γ s (flipS R t z)).1 = (selectorFlow R.γ (t - s) z).1 := by
  change
    z.1 + selectorQuotient R.γ (z.2.1 t) + selectorQuotient R.γ ((flipW t z.2).1 s) =
      z.1 + selectorQuotient R.γ (z.2.1 (t - s))
  rw [fw _ h, map_sub, add_add_sub_cancel]

theorem clock_flip {s t : ℝ≥0} (h : s ≤ t) (z : SelectorState) (i : ι) :
    (clock R s (flipS R t z) i : ℝ) = (clock R t z i : ℝ) - (clock R (t - s) z i : ℝ) := by
  let a := selectorRate (R.B.a i)
  have e :=
    backint h (f := fun u => a (selectorFlow R.γ u z)) (g := fun u =>
      a (selectorFlow R.γ u (flipS R t z)))
      (a.continuous.comp ((selectorFlow R.γ).continuous continuous_id continuous_const))
      (fun u hu => congrArg (R.B.a i) (sflip R hu z))
  unfold clock selectorClock weightedOccupationClock
  simp only [NNReal.coe_mul, ← mul_sub]
  exact congrArg _ e

theorem flipB_read {s t : ℝ≥0} (h : s ≤ t) (z : SelectorState) (b : Bank ι) (i : ι)
    (j : Fin 2) :
    (flipB R t z b (i, j)).1 (clock R s (flipS R t z) i) =
      (b (i, j)).1 (clock R (t - s) z i) - (b (i, j)).1 (clock R t z i) := by
  have a : clock R s (flipS R t z) i ≤ clock R t z i :=
    NNReal.coe_le_coe.mp ((clock_flip R h z i).trans_le (sub_le_self _ (NNReal.coe_nonneg _)))
  have e : clock R t z i - clock R s (flipS R t z) i = clock R (t - s) z i := by
    apply NNReal.eq
    rw [NNReal.coe_sub a, clock_flip R h, sub_sub_cancel]
  exact (fw (b (i, j)) a).trans (by rw [e])

end Actual
end C201.AppendixB.Selector.Common.Restart
