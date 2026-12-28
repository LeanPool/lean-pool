/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanSchrodingerPoissonDerivation. -/
module

public import LeanPool.SchrodingerPoissonConvergence.Bounds
public import LeanPool.SchrodingerPoissonConvergence.MassShell.Schrodinger009ChiPotential
public import LeanPool.C19FieldSectors.Stage2.C19GreenAsymptotic

/-! # Reuse of the free mass shell and of the inverse-distance Green response -/

@[expose] public section

namespace C19SchrodingerPoisson

open Filter Topology
noncomputable section

/-- The three-dimensional stencil symbol contributes the factor 12 on the
scaled momentum. The upstream mass-shell remainder controls the resulting
free envelope coefficient. -/
theorem free_shell_comparison (k : ℝ) :
    |SchrodingerFormal.restPhaseRemovedEnergy 19 (Real.sqrt 12 * k) -
      (6 / 19 : ℝ) * k ^ 2| ≤ (18 / 6859 : ℝ) * k ^ 4 := by
  have he := SchrodingerFormal.rest_phase_removed_energy_eq_schrodinger_plus_remainder
    19 (Real.sqrt 12 * k) (by norm_num)
  have h := SchrodingerFormal.schrodinger_remainder_bound
    19 (Real.sqrt 12 * k) (by norm_num)
  have hs : (Real.sqrt (12 : ℝ)) ^ 2 = 12 := Real.sq_sqrt (by norm_num)
  have hkin : SchrodingerFormal.schrodingerEnergy 19 (Real.sqrt 12 * k) =
      (6 / 19 : ℝ) * k ^ 2 := by
    unfold SchrodingerFormal.schrodingerEnergy
    rw [mul_pow, hs]
    ring
  rw [he, hkin, add_sub_cancel_left]
  convert h using 1
  rw [mul_pow, show (Real.sqrt (12 : ℝ)) ^ 4 = ((Real.sqrt 12) ^ 2) ^ 2 by ring, hs]
  ring

/-- When the reference and perturbed axial magnitudes stay positive, the
upstream rest-phase potential is exactly the rescaled axial perturbation. -/
theorem potential_comparison (e V : ℝ) (hV : 0 ≤ 19 + e * V) :
    SchrodingerFormal.c40ChiDerivedPotential (19 + e * V) 19 = e * V := by
  have h := SchrodingerFormal.c40_native_mass_is_reference_mass_plus_potential
    (19 + e * V) 19
  unfold SchrodingerFormal.c40NativeRestMass at h
  rw [abs_of_nonneg hV, abs_of_pos (by norm_num : (0 : ℝ) < 19)] at h
  linarith

/-- Rescale the previously proved unit-source Green tail by the coefficient
from the regulator residual. This is a static point-source comparison. -/
theorem signed_point_source_tail (M : ℝ) :
    Tendsto (fun i => LeanEinstein.latticeRadius i *
      (-(19 / 12 : ℝ) * M * LeanEinstein.c19SliceKernel i)) cofinite
      (𝓝 (-(19 * M) / (48 * Real.pi))) := by
  have h := LeanEinstein.c19_slice_kernel_asymptotic.const_mul (-(19 / 12 : ℝ) * M)
  convert h using 1
  · ext i
    ring
  · congr 1
    have hp : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hp]
    ring

end
end C19SchrodingerPoisson
