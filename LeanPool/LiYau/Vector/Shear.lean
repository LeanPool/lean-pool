/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Topology.Algebra.Module.Determinant
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.SimpleRing.Principal

/-! # Jacobian of a shear with variable displacement -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped ContDiff
namespace LiYau.VectorForm
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ρ : E → ℝ} {v o x : E} {l : E →L[ℝ] ℝ}

theorem shear_det [FiniteDimensional ℝ E] (l : E →L[ℝ] ℝ) (v : E) :
    (1 + l.smulRight v : E →L[ℝ] E).det = 1 + l v := by
  classical
  let B := Module.finBasis ℝ E
  let u := fun i => B.repr v i
  let w := fun i => l (B i)
  have e : LinearMap.toMatrix B B (l.smulRight v).toLinearMap =
      Matrix.replicateCol Unit u * Matrix.replicateRow Unit w := by
    ext i j
    simp [LinearMap.toMatrix_apply,Matrix.mul_apply,u,w,mul_comm]
  change LinearMap.det (1 + (l.smulRight v).toLinearMap) = _
  rw [← LinearMap.det_toMatrix B,map_add,LinearMap.toMatrix_one,e,
    Matrix.det_one_add_replicateCol_mul_replicateRow]
  have h := congrArg l (B.sum_repr v)
  simp only [map_sum,map_smul,smul_eq_mul] at h
  simpa only [dotProduct,u,w,mul_comm] using congrArg (fun x : ℝ => 1+x) h

/-- Add a displacement in the chosen vector direction. -/
def shear (v : E) (g : E → ℝ) (x : E) := x + g x • v

theorem shear_jacobian [FiniteDimensional ℝ E] (v : E) (h : DifferentiableAt ℝ ρ x) :
    (fderiv ℝ (shear v ρ) x).det = 1 + fderiv ℝ ρ x v := by
  have b : HasFDerivAt (shear v ρ) (1 + (fderiv ℝ ρ x).smulRight v) x :=
    (hasFDerivAt_id x).add (h.hasFDerivAt.smul_const v)
  rw [b.fderiv,shear_det]

end
end LiYau.VectorForm
