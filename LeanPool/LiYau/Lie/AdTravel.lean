/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.AdQuotient
public import LeanPool.LiYau.Lie.AdCentral
public import LeanPool.LiYau.Lie.Reverse
public import LeanPool.LiYau.PathContinue

/-! # Integrating an adjoint speed bound along subunit travel -/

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
local notation "T" => tangentSpaceCastModel I (1:X)


variable {R M t : ℝ} {y : X}

theorem Travel.ad_norm (A : ControlDistance V) (m : 0 ≤ M)
    (b : ∀ x : X, dist x 1 ≤ R → ∀ a : ι → ℝ, (∑ i, a i ^ 2) ≤ 1 →
      ‖Ad I x * bracketOp (∑ i, a i • V i)‖ ≤ M)
    (h : Travel V x y t) (u : dist x 1 + t ≤ R) :
    ‖Ad I y‖ ≤ ‖Ad I x‖ + M*t := by
  induction h with
  | @join x y z r s h l i j =>
    have e : dist x 1 + r ≤ R := by linarith [l.nonneg]
    have a : dist y x ≤ r := (A _ _).1 h.reverse
    have d : dist y 1 + s ≤ R := by linarith [dist_triangle y x 1]
    linarith [j d,i e]
  | @arc r γ p c d =>
    have l := (smooth_Ad I).continuous.comp_continuousOn c
    refine (segment_speed p m l ?_).trans (by rw [sub_zero]; exact le_rfl)
    intro s hs
    obtain ⟨a,k,q⟩ := d s hs
    have f : Travel V (γ 0) (γ s) s :=
      Travel.arc hs.1.le (c.mono (Icc_subset_Icc_right hs.2.le))
        (fun z hz => d z ⟨hz.1,hz.2.trans hs.2⟩)
    have j : dist (γ s) (γ 0) ≤ s := (A _ _).1 f.reverse
    exact ⟨_,Weighted.derivative_Ad _ q,b _ (by
      linarith [dist_triangle (γ s) (γ 0) 1,hs.2]) a k⟩

theorem ad_speed (V : ι → GroupLieAlgebra I X) :
    ∃ B : ℝ, 0 < B ∧ ∀ x : X, ∀ a : ι → ℝ, (∑ i, a i ^ 2) ≤ 1 →
      ‖Ad I x * bracketOp (∑ i, a i • V i)‖ ≤
        B * ‖(adjointDerivative I X).comp (Ad I x)‖ ^ 2 := by
  let L := 1 + ∑ i, ‖T (V i)‖
  have p : 0 < L := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  obtain ⟨K,k,h⟩ := adjoint_product I X
  refine ⟨L*K,mul_pos p k,fun x a ha => ?_⟩
  let v := ∑ i, a i • V i
  have l : ‖T v‖ ≤ L := by
    unfold v
    rw [map_sum]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum ?_).trans
      (le_add_of_nonneg_left zero_le_one))
    intro i _
    have w : |a i| ≤ 1 := by
      apply le_of_sq_le_sq _ zero_le_one
      rw [sq_abs,one_pow]
      exact (Finset.single_le_sum (f:=fun i => a i ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ _)).trans ha
    rw [map_smul,norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) w
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  have e : (Ad I x * bracketOp v) w = adjointDerivative I X (Ad I x (T v)) (Ad I x w) := by
    rw [adjoint_natural]
    change Ad I x (bracketOp v w) =
      Ad I x (bracketOp ((T).symm (T v)) (Ad I x⁻¹ (Ad I x w)))
    rw [ContinuousLinearEquiv.symm_apply_apply,← Ad_mul,inv_mul_cancel,Ad_one]
    rfl
  rw [e]
  let D := (adjointDerivative I X).comp (Ad I x)
  refine (h _ _).trans ?_
  have b := (D.le_opNorm (T v)).trans (mul_le_mul_of_nonneg_left l (norm_nonneg _))
  exact (mul_le_mul b (mul_le_mul_of_nonneg_left (D.le_opNorm w) k.le)
    (by positivity) (by positivity)).trans (le_of_eq (by unfold D; ring))

end Horizontal
end
end LiYau
