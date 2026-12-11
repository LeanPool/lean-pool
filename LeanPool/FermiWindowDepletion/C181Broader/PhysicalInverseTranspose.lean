/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq10AngularCountKernel
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Tactic.Ring

/-! # Physical Inverse Transpose -/

public section
noncomputable section
open scoped InnerProductSpace
namespace C181Broader

/-- Canonical physical contragredient M^(-T), not an independent supplied
frequency relabeling or a map asserted to preserve the Fourier pairing. -/
@[expose] def physicalInverseTranspose {d : ℕ} (M : PhysicalSpace d ≃L[ℝ] PhysicalSpace d) :
    PhysicalSpace d ≃L[ℝ] PhysicalSpace d :=
  let f : PhysicalSpace d →ₗ[ℝ] PhysicalSpace d := M
  let g : PhysicalSpace d →ₗ[ℝ] PhysicalSpace d := M.symm
  let fg : f.comp g=LinearMap.id := LinearMap.ext fun x => M.apply_symm_apply x
  let gf : g.comp f=LinearMap.id := LinearMap.ext fun x => M.symm_apply_apply x
  (LinearEquiv.ofLinearMap g.adjoint f.adjoint (by rw [←
    LinearMap.adjoint_comp, fg, LinearMap.adjoint_id])
    (by rw [← LinearMap.adjoint_comp, gf, LinearMap.adjoint_id])).toContinuousLinearEquiv

theorem physicalInverseTranspose_pair {d : ℕ} (M : PhysicalSpace d ≃L[ℝ] PhysicalSpace d)
    (p x : PhysicalSpace d) : inner ℝ (physicalInverseTranspose M p) (M x)=inner ℝ p x := by
  change inner ℝ ((M.symm : PhysicalSpace d →ₗ[ℝ] PhysicalSpace d).adjoint p) (M x) = _
  rw [LinearMap.adjoint_inner_left]
  change inner ℝ p (M.symm (M x))=inner ℝ p x
  rw [M.symm_apply_apply]

/-- The inverse transpose's physical Haar Jacobian is exactly the reciprocal
of the spatial Jacobian, even for orientation-reversing transformations. -/
theorem physicalInverseTranspose_abs_det {d : ℕ} (M : PhysicalSpace d ≃L[ℝ] PhysicalSpace d) :
    |LinearMap.det (physicalInverseTranspose M : PhysicalSpace d →ₗ[ℝ] PhysicalSpace d)| =
    |LinearMap.det (M : PhysicalSpace d →ₗ[ℝ] PhysicalSpace d)|⁻¹ := by
  classical
  let g : PhysicalSpace d →ₗ[ℝ] PhysicalSpace d := M.symm
  let e := stdOrthonormalBasis ℝ (PhysicalSpace d)
  have adj : g.adjoint.det=g.det := by
    rw [← LinearMap.det_toMatrix e.toBasis g.adjoint, LinearMap.toMatrix_adjoint,
      Matrix.det_conjTranspose, LinearMap.det_toMatrix]
    rfl
  change |g.adjoint.det|=_
  rw [adj]
  change |LinearMap.det (M.toLinearEquiv.symm : PhysicalSpace d →ₗ[ℝ] PhysicalSpace d)|=_
  rw [LinearEquiv.det_coe_symm, abs_inv]

end C181Broader
