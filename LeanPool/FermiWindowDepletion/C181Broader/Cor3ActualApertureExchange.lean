/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Cor3ActualApertureExchangeKernel
public import LeanPool.FermiWindowDepletion.C181Broader.Cor3ActualNegativePressure
import LeanPool.FermiWindowDepletion.C181Broader.Eq22ActualAngularScalingPressure

/-! # Actual spatial–frequency exchange at the printed common radius -/
@[expose] public section
noncomputable section
open Filter Set
open scoped Pointwise Topology
namespace C181Broader

/-- The finite exchange retains the original physical radius and discount:
the new aperture is R times the old momentum body, and the new momentum
body is the old unscaled aperture. -/
theorem cor3_actual_angular_series_exchange_radius {d : ℕ}
    (A F : Set (PhysicalSpace d)) (hA : IsCompact A) (hF : IsCompact F)
    {R : ℝ} (hR : 0 < R) (z : ℝ) :
    eq10AngularSeries F (R • A) z = eq10AngularSeries A (R • F) z :=
  (cor3_actual_angular_series_exchange F (R • A) hF (hA.smul _) z).trans
    (eq22_actual_angular_series_scale A F hR z)

/-- The actual all-real-radius Eq. (16) pressure is invariant under
interchanging spatial and momentum bodies at the same negative field. -/
theorem cor3_actual_pressure_exchange {d : ℕ}
    (A F : Set (PhysicalSpace d)) (hA : IsCompact A) (hF : IsCompact F) (u : ℝ) :
    cor3ActualPressure A F u = cor3ActualPressure F A u := by
  unfold cor3ActualPressure limUnder
  congr 1
  apply Filter.map_congr
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  rw [cor3_actual_angular_series_exchange_radius A F hA hF hR]

end C181Broader
