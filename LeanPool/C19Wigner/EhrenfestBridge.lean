/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanWignerDerivation. -/
module

public import LeanPool.C19Wigner.Streaming
public import LeanPool.C19Ehrenfest.Continuum

/-! # Cross-check of the Wigner streaming velocity against the native Ehrenfest readout -/

@[expose] public section

open LeanDirac Ehrenfest

namespace C19Wigner

/-- The Ehrenfest dispersion and the Wigner dispersion use the same native
rest rate and spatial symbol, including outside the long-wave regime. -/
theorem ehrenfest_energy_eq_wigner_rate (u : Fin 3 → ℝ) :
    energySq (toTorus u) = nativeRate (radians u) := by
  unfold energySq nativeRate
  rw [spatial_on_lift]
  norm_num [LeanEinstein.V37Substrate.chi0]

/-- The exact Ehrenfest velocity has the free Wigner streaming slope 12/19 in
the long-wave and small-timestep chart. The first remainder comes from the
native centered rate and the second from reading momentum on the C19 bonds. -/
theorem ehrenfest_wigner_velocity_bound (h r : ℝ) (hh : 0 < h) (hs : h ≤ 1 / 25)
    (hr : 0 ≤ r) (u : Fin 3 → ℝ) (hu : ∀ i, |radians u i| ≤ r) (i : Fin 3) :
    |velocity h i (toTorus u) - (12 / 19 : ℝ) * radians u i| ≤
      12 * (r + 3*r^3) * (r^2 + 15*h^2) + (12 / 19 : ℝ) * (3*r^3) := by
  let v := velocity h i (toTorus u)
  let p := momentumSymbol i (toTorus u)
  have hv := velocity_error h r hh hs hr u hu i
  have hp := momentum_calibration u i r hr hu
  calc
    _ ≤ |v - (12/19 : ℝ) * p| + |(12/19 : ℝ) * (p - radians u i)| := by
      convert abs_add_le (v - (12/19 : ℝ) * p) ((12/19 : ℝ) * (p - radians u i)) using 2
      ring
    _ ≤ _ := by
      refine add_le_add hv ?_
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 12/19)]
      exact mul_le_mul_of_nonneg_left hp (by norm_num)

end C19Wigner
