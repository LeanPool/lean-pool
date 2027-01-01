/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Order.CompleteBooleanAlgebra
public import Mathlib.Probability.Kernel.Disintegration.Density
public import LeanPool.LiYau.Smooth.Parameter

/-! # The left invariant density in a smooth Lie group chart -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [Group X] [LieGroup I ∞ X]
namespace HaarChart
variable [FiniteDimensional ℝ E] {e : OpenPartialHomeomorph X E}
  {y x : X} {z : E} {ρ : E → ℝ}

omit [LieGroup I ∞ X] in
theorem det_smooth {F : E → E →L[ℝ] E} (h : ContDiffAt ℝ ∞ F z) :
    ContDiffAt ℝ ∞ (fun w => (F w).det) z := by
  classical
  let b := Module.finBasis ℝ E
  simp only [ContinuousLinearMap.det,← LinearMap.det_toMatrix b,Matrix.det_apply,
    LinearMap.toMatrix_apply]
  apply ContDiffAt.sum
  intro σ _
  change ContDiffAt ℝ ∞ (fun w => (Equiv.Perm.sign σ : ℤ) • ∏ i, b.repr ((F w) (b i)) (σ i)) z
  simp only [zsmul_eq_mul]
  apply contDiffAt_const.mul
  apply contDiffAt_prod
  intro i _
  exact (b.coord (σ i)).toContinuousLinearMap.contDiff.contDiffAt.comp z
    (h.clm_apply contDiffAt_const)

/-- Left translation transported to a local coordinate chart. -/
def trans (e : OpenPartialHomeomorph X E) (x : X) (z : E) := e (x * e.symm z)

/-- Regularity of the chart and its inverse used to compare left-translation Jacobians. -/
structure Frame (I : ModelWithCorners ℝ E H) (e : OpenPartialHomeomorph X E) : Prop where
  forward : ∀ x ∈ e.source, ContMDiffAt I 𝓘(ℝ,E) ∞ e x
  inverse : ∀ z ∈ e.target, ContMDiffAt 𝓘(ℝ,E) I ∞ e.symm z

variable (a : Frame I e)
include a
omit [FiniteDimensional ℝ E] in
theorem Frame.smooth (i : z ∈ e.target) (j : x * e.symm z ∈ e.source) :
    ContMDiffAt (𝓘(ℝ,E).prod I) 𝓘(ℝ,E) ∞ (fun p => trans e p.2 p.1) (z,x) :=
  (a.forward _ j).comp (z,x) (contMDiffAt_snd.mul ((a.inverse z i).comp _ contMDiffAt_fst))


omit [FiniteDimensional ℝ E] in
theorem Frame.diff (i : z ∈ e.target) (j : x * e.symm z ∈ e.source) :
    DifferentiableAt ℝ (trans e x) z :=
  (contMDiffAt_iff_contDiffAt.mp
    ((a.forward _ j).comp z (contMDiffAt_const.mul (a.inverse z i)))).differentiableAt (by simp)

variable [IsTopologicalGroup X]
omit [FiniteDimensional ℝ E] in
theorem Frame.chain (i : z ∈ e.target) (j : x * e.symm z ∈ e.source)
    (k : y * (x * e.symm z) ∈ e.source) :
    (fderiv ℝ (trans e (y*x)) z).det =
      (fderiv ℝ (trans e y) (trans e x z)).det * (fderiv ℝ (trans e x) z).det := by
  have l : trans e (y*x) =ᶠ[𝓝 z] trans e y ∘ trans e x := by
    filter_upwards [(continuousAt_const (y:=x) |>.mul (a.inverse z i).continuousAt).eventually
      (e.open_source.mem_nhds j)] with w hw
    simp only [Function.comp_apply, trans,
      e.left_inv (show x * e.symm w ∈ e.source from hw), mul_assoc]
  have b : y * e.symm (trans e x z) ∈ e.source := by rwa [trans,e.left_inv j]
  rw [l.fderiv_eq, fderiv_comp z (g := trans e y) (f := trans e x)
    (a.diff (x := y) (z := trans e x z) (e.map_source j) b) (a.diff i j)]
  exact LinearMap.det_comp _ _


/-- The absolute Jacobian determinant of the left translation taking the current point to y. -/
def density (e : OpenPartialHomeomorph X E) (y : X) (z : E) :=
  |(fderiv ℝ (trans e (y*(e.symm z)⁻¹)) z).det|

omit [FiniteDimensional ℝ E] in
theorem Frame.positive (k : y ∈ e.source) (i : z ∈ e.target) : 0 < density e y z := by
  let g := y*(e.symm z)⁻¹
  have j : g * e.symm z ∈ e.source := by simpa [g]
  have b := a.chain (y:=g⁻¹) i j (by simpa using e.map_target i)
  have l : trans e (1:X) =ᶠ[𝓝 z] id := by
    filter_upwards [e.open_target.mem_nhds i] with w hw
    simp [trans,e.right_inv hw]
  rw [inv_mul_cancel,l.fderiv_eq,fderiv_id] at b
  apply abs_pos.mpr
  intro t
  change (fderiv ℝ (trans e g) z).det = 0 at t
  simp [t,ContinuousLinearMap.det] at b


omit [FiniteDimensional ℝ E] in
theorem Frame.invariant (k : y ∈ e.source) (i : z ∈ e.target) (j : x * e.symm z ∈ e.source) :
    density e y z = |(fderiv ℝ (trans e x) z).det| * density e y (trans e x z) := by
  have b := a.chain (y:=y * (x * e.symm z)⁻¹) i j (by rw [mul_assoc,inv_mul_cancel,mul_one];exact k)
  rw [mul_inv_rev,← mul_assoc, mul_assoc _ x⁻¹ x,inv_mul_cancel,mul_one] at b
  unfold density
  rw [b,abs_mul,mul_comm]
  simp only [trans,e.left_inv j,mul_inv_rev,← mul_assoc]

theorem Frame.regular (k : y ∈ e.source) (i : z ∈ e.target) : ContDiffAt ℝ ∞ (density e y) z := by
  have l := a.smooth (x:=y*(e.symm z)⁻¹) i (by simpa)
  have b := smooth_partial (f:=fun w g => trans e g w) l
  have c := b.comp z (contMDiffAt_id.prodMk (contMDiffAt_const.mul (a.inverse z i).inv))
  exact (det_smooth (contMDiffAt_iff_contDiffAt.mp c)).abs (abs_pos.mp (a.positive k i))

end HaarChart
end
end LiYau
