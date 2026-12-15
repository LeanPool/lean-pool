/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq10ApertureSpectrum
public import LeanPool.FermiWindowDepletion.C181Broader.Eq10OriginalPlaneApertureEnergy
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Native Eq. (10) physical Haar prefactor, factored separately from Fourier.LpSpace. -/
public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal Pointwise

namespace C181Broader

private theorem eq10CycleBand_measurable {d : ℕ} {F : Set (PhysicalSpace d)} (hF : MeasurableSet
  F) :
    MeasurableSet (eq10CycleBand F) :=
  hF.preimage (continuous_const_smul (2 * Real.pi : ℝ)).measurable

private theorem fixedBody_plane_scaled_volume {d : ℕ} {R : ℝ} (hR : 0 ≤ R)
    (A : Set (PhysicalSpace d)) :
    volume.real (R • A) = R^d * volume.real A := by
  simp only [measureReal_def, Measure.addHaar_smul_of_nonneg volume hR,
    finrank_euclideanSpace_fin, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hR _)]

theorem eq10CycleBand_measurable_native {d : ℕ} {F : Set (PhysicalSpace d)}
    (hF : MeasurableSet F) : MeasurableSet (eq10CycleBand F) :=
  eq10CycleBand_measurable hF

/-- Actual double-volume term of the uniform-amplitude kernel on the original
dilated aperture and its physical cycle band. The angular factor is not supplied. -/
theorem eq10CycleBand_dilatedHaarProduct {d : ℕ} (A F : Set (PhysicalSpace d))
    {R : ℝ} (hR : 0 ≤ R) :
    volume.real (R • A) * volume.real (eq10CycleBand F) =
      (volume.real A * volume.real F / (2 * Real.pi)^d) * R^d := by
  rw [fixedBody_plane_scaled_volume hR A, eq10CycleBand_volume]
  ring

end C181Broader
