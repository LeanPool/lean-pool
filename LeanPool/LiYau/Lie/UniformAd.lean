/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
public import LeanPool.LiYau.Lie.FrameProduct
public import LeanPool.LiYau.Lie.ControlMetric
public import LeanPool.LiYau.Balanced.Cover

/-! # Uniform control of compactly supported tests by the adjoint action -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [Group X] [LieGroup I ∞ X]
  {v : GroupLieAlgebra I X} [Fintype ι] {V : ι → GroupLieAlgebra I X}
  {f g : X → ℝ} {x : X}
namespace Horizontal
variable [I.Boundaryless] [FiniteDimensional ℝ E]
open FormData.IsDirichlet
omit [Fintype ι]
local notation "T" => tangentSpaceCastModel I (1:X)

omit [I.Boundaryless] in
theorem test_bound (c : CMDiff ∞ f) (k : HasCompactSupport f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : X, ∀ v : E,
      |horizontal ((T).symm v) f x| ≤ C * ‖v‖ := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let D := fun x => ((mvfderiv I f x).comp (mfderiv I I (x * ·) (1:X))).comp
    (T).symm.toContinuousLinearMap
  have b (v : E) : ∃ C : ℝ, ∀ x, ‖D x v‖ ≤ C := by
    obtain ⟨C,j⟩ := k.isCompact.exists_bound_of_continuousOn
      (horizontal_continuous ((T).symm v) c).continuousOn
    refine ⟨max C 0,fun x => ?_⟩
    change ‖horizontal ((T).symm v) f x‖ ≤ _
    by_cases h : x ∈ tsupport f
    · exact (j x h).trans (le_max_left _ _)
    rw [horizontal_congr _ (notMem_tsupport_iff_eventuallyEq.mp h)]
    simp [horizontal,mvfderiv_zero]
  obtain ⟨C,l⟩ := banach_steinhaus b
  exact ⟨C,(norm_nonneg _).trans (l 1),fun x v =>
    ((D x).le_opNorm v).trans (mul_le_mul_of_nonneg_right (l x) (norm_nonneg _))⟩

omit [I.Boundaryless] [FiniteDimensional ℝ E] in
theorem test_conjugate (c : CMDiff ∞ f) (v : GroupLieAlgebra I X) (x g : X) :
    horizontal v (f ∘ conjugate g) x =
      horizontal ((T).symm (Ad I g (T v))) f (conjugate g x) := by
  have h : f ∘ conjugate g = (f ∘ (· * g⁻¹)) ∘ (g * ·) := rfl
  rw [h,horizontal_shift v (c.comp (contMDiff_mul_right (n:=∞)))]
  unfold horizontal
  rw [mvfderiv_comp_apply _ ((c _).mdifferentiableAt (by simp)) (Weighted.rightD (I:=I) g⁻¹ (g*x))]
  have l := Weighted.frame_right (I:=I) (g*x) g⁻¹ (T v)
  rw [inv_inv,ContinuousLinearEquiv.symm_apply_apply] at l
  rw [l]
  rfl

end Horizontal
end
end LiYau
