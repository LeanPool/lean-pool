/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.LinearAlgebra.Trace
public import LeanPool.LiYau.Vector.DGReduction

/-! # Divergence for a system enlarged by independent constant directions -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
namespace LiYau.VectorForm
noncomputable section
variable {E F ι β : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  {V : ι → Field 𝓘(ℝ, E) E} {D : β → F}
local notation "J" => 𝓘(ℝ,E)
local notation "P" => 𝓘(ℝ,E × F)

/-- The product lift by the original fields and constant fields in the auxiliary directions. -/
def liftSystem (V : ι → Field J E) (D : β → F) : ι ⊕ β → Field P (E × F) :=
  Sum.elim (fun i => ⟨fun z => ((V i).val z.1,(0:F)),
    contMDiff_vectorSpace_iff_contDiff.mpr
      (((contMDiff_vectorSpace_iff_contDiff.mp (V i).property).comp contDiff_fst).prodMk
        contDiff_const)⟩)
    (fun j => ⟨fun _ => ((0:E),D j),contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const⟩)

theorem divE_trace {Y : E → E} {x : E} (h : DifferentiableAt ℝ Y x) :
    divE Y x = LinearMap.trace ℝ E (fderiv ℝ Y x).toLinearMap := by
  classical
  let B := Module.finBasis ℝ E
  rw [LinearMap.trace_eq_matrix_trace ℝ B]
  unfold divE Matrix.trace
  apply Finset.sum_congr rfl
  intro i _
  have g := ((B.coord i).toContinuousLinearMap.hasFDerivAt.comp x h.hasFDerivAt).fderiv
  change fderiv ℝ ((B.coord i).toContinuousLinearMap ∘ Y) x (B i) = _
  rw [g,Matrix.diag_apply,LinearMap.toMatrix_apply]
  rfl

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem lift_differential {Y : E → E} {z : E × F} (h : DifferentiableAt ℝ Y z.1) :
    HasFDerivAt (fun p : E × F => (Y p.1,(0:F)))
      ((fderiv ℝ Y z.1).prodMap (0 : F →L[ℝ] F)) z := by
  exact (h.hasFDerivAt.comp z (hasFDerivAt_fst)).prodMk (hasFDerivAt_const _ _)

theorem lift_correction (V : ι → Field J E) (D : β → F) (z : E × F) (i : ι) :
    euclideanCorrection (liftSystem V D) (.inl i) z = euclideanCorrection V i z.1 := by
  let Y : E → E := fun x => (V i).val x
  have c : ContDiff ℝ ∞ Y := contMDiff_vectorSpace_iff_contDiff.mp (V i).property
  have d := c.differentiable (by simp) z.1
  have g := lift_differential (z:=z) d
  change -divE (fun p : E × F => (Y p.1,(0:F))) z = -divE Y z.1
  rw [divE_trace g.differentiableAt,divE_trace d,g.fderiv]
  change -LinearMap.trace ℝ (E × F) ((fderiv ℝ Y z.1).toLinearMap.prodMap
    (0 : F →ₗ[ℝ] F)) = _
  rw [LinearMap.trace_prodMap',map_zero,add_zero]

end
end LiYau.VectorForm
