/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Geometry.Manifold.GroupLieAlgebra
public import LeanPool.LiYau.Haar.Automorphism

/-! # The modulus of a graded automorphism from a weighted tangent basis -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff Pointwise
namespace LiYau
noncomputable section
namespace HaarChart
variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [Group X] [LieGroup I ∞ X] [I.Boundaryless]
  [FiniteDimensional ℝ E]
variable [IsTopologicalGroup X] [LocallyCompactSpace X]
variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
variable {κ : Type*} [Fintype κ]

omit [FiniteDimensional ℝ E] in
theorem diagonal_det (B : Module.Basis κ ℝ E) (L : E →L[ℝ] E)
    (f : κ → ℝ) (p : ∀ i, L (B i) = f i • B i) :
    L.det = ∏ i, f i := by
  classical
  have e : LinearMap.toMatrix B B L.toLinearMap = Matrix.diagonal f := by
    ext i j
    rw [LinearMap.toMatrix_apply,ContinuousLinearMap.coe_coe,p,map_smul,B.repr_self]
    by_cases a : i = j
    · subst i
      simp
    simp [a]
  rw [ContinuousLinearMap.det,← LinearMap.det_toMatrix B,e,Matrix.det_diagonal]

omit [IsTopologicalGroup X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ E] [LieGroup I ∞ X] in
theorem eigen {T : X ≃* X} (m : ContMDiff I I ∞ T) {v : GroupLieAlgebra I X} {a : ℝ}
    (h : mfderiv I I T 1 v = a • mulInvariantVectorField v (T 1)) :
    fderiv ℝ (atOne I T) (extChartAt I (1:X) 1) (tangentSpaceCastModel I (1:X) v) =
      a • tangentSpaceCastModel I (1:X) v := by
  have i := (m 1).mdifferentiableAt (by simp)
  rw [mfderiv,ite_eq_left i,I.range_eq_univ,fderivWithin_univ] at h
  have y := congrArg (tangentSpaceCastModel I (T 1)) h
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.apply_symm_apply,map_smul] at y
  have e : writtenInExtChartAt I I 1 T = atOne I T := by
    unfold writtenInExtChartAt
    rw [map_one]
    rfl
  rw [e,map_one] at y
  have u : mulInvariantVectorField v 1 = v := by
    unfold mulInvariantVectorField
    rw [show (fun x : X => 1*x) = id by ext; simp,mfderiv_id]
    rfl
  rwa [u] at y

theorem graded (T : X ≃ₜ* X) (m : ContMDiff I I ∞ T)
    (B : Module.Basis κ ℝ (GroupLieAlgebra I X)) (w : κ → ℕ)
    (h : ∀ i, mfderiv I I T 1 (B i) =
      ((2 : ℝ) ^ w i) • mulInvariantVectorField (B i) (T 1)) :
    (mulEquivHaarChar T : ℝ) = 2 ^ ∑ i, w i := by
  rw [char_det T m,diagonal_det (B.map (tangentSpaceCastModel I (1:X)).toLinearEquiv)
    (fderiv ℝ (atOne I T) (extChartAt I (1 : X) 1)) (fun i => (2 : ℝ) ^ w i)
    (fun i => eigen (T := T.toMulEquiv) m (h i)),
    Finset.prod_pow_eq_pow_sum,abs_of_pos (by positivity)]

end HaarChart
end
end LiYau
