/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.ContragredientPhysicalCoefficients
public import LeanPool.FermiWindowDepletion.C181Broader.PhysicalHardRateBothVariables

/-! # Hard Rate Affine Covariance -/

public section
noncomputable section
open Set MeasureTheory Filter
open scoped Pointwise
namespace C181Broader

private theorem smul_image_linear {d : ℕ} (M : PhysicalSpace d ≃L[ℝ] PhysicalSpace d) (R : ℝ)
    (A : Set (PhysicalSpace d)) : R • (M '' A)=M '' (R • A) := by
  ext x
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨R • a, ⟨a, ha, rfl⟩, M.map_smul _ _⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨M a, ⟨a, ha, rfl⟩, (M.map_smul _ _).symm⟩

/-- Genuine Eq.(6), for EVERY invertible physical linear map M, with actual
inverse transpose of M (not a chosen dual map). Invariance already holds for
the finite-R angular power series, and hence its physical hard rate limit. -/
theorem physicalHardRate_contragredient_GL {d : ℕ} (M : PhysicalSpace d ≃L[ℝ] PhysicalSpace d)
    (A F : Set (PhysicalSpace d)) (ac : IsCompact A) :
    (∀ R z : ℝ, eq10AngularSeries ((physicalInverseTranspose M) '' F) (R • (M '' A)) z =
      eq10AngularSeries F (R • A) z) ∧
    physicalHardRate (M '' A) ((physicalInverseTranspose M) '' F)=physicalHardRate A F := by
  have ser (R z : ℝ) : eq10AngularSeries ((physicalInverseTranspose M) '' F) (R • (M '' A)) z =
      eq10AngularSeries F (R • A) z := by
    rw [smul_image_linear]
    exact tsum_congr fun n => congrArg ((z-1)^n*·) (true_contragredient_Fourier_coefficient M (R
      • A) F (ac.smul _) n)
  refine ⟨ser, ?_⟩
  unfold physicalHardRate
  simp_rw [ser]

end C181Broader
