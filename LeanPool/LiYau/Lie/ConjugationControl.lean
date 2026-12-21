/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.UniformAd

/-! # Equicontinuity for any family of conjugations bounded in Ad -/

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

variable [LocallyCompactSpace X] [SecondCountableTopology X]

omit [I.Boundaryless] in
theorem ControlDistance.uniform_family (A : ControlDistance V) {S : Set X}
    {B : ℝ} (h : ∀ g ∈ S, ‖Ad I g‖ ≤ B) {U : Set X} (o : U ∈ 𝓝 (1 : X)) :
    ∀ᶠ x in 𝓝 (1:X), ∀ g ∈ S, g*x*g⁻¹ ∈ U := by
  obtain ⟨W,w,j,s,k⟩ := exists_open_between_and_isCompact_closure isCompact_singleton
    isOpen_interior (singleton_subset_iff.mpr (mem_interior_iff_mem_nhds.mpr o))
  obtain ⟨f,c,_,l,e⟩ := exists_contMDiff_support_eq_eq_one_iff I w isClosed_singleton j
  have a : HasCompactSupport f := by rw [HasCompactSupport,tsupport,l];exact k
  obtain ⟨C,hC,b⟩ := test_bound c a
  let D := fun i => C * (B * ‖T (V i)‖)
  let M := 1 + ∑ i, D i ^ 2
  have m : 1 ≤ M := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have q := zero_lt_one.trans_le m
  filter_upwards [ball_mem_nhds (1:X) (inv_pos.mpr q)] with x hx g hg
  let F := f ∘ conjugate g
  have d : CMDiff ∞ F :=
    c.comp ((contMDiff_const.mul contMDiff_id).mul contMDiff_const)
  have t (z) : horizontalPair V (M⁻¹ • F) (M⁻¹ • F) z ≤ 1 := by
    rw [pair_scale V d,inv_pow,inv_mul_le_iff₀ (show 0 < M ^ 2 by positivity),mul_one]
    have r : horizontalPair V F F z ≤ ∑ i, D i ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      unfold F
      rw [test_conjugate c,← sq,← sq_abs]
      have y := ((Ad I g).le_opNorm (T (V i))).trans
        (mul_le_mul_of_nonneg_right (h g hg) (norm_nonneg _))
      exact pow_le_pow_left₀ (abs_nonneg _) ((b _ _).trans (mul_le_mul_of_nonneg_left y hC)) 2
    exact r.trans ((le_add_of_nonneg_left zero_le_one : _ ≤ M).trans (by nlinarith))
  have u := (A.lipschitz (show CMDiff ∞ (M⁻¹ • F) from contMDiff_const.mul d) t).dist_le_mul 1 x
  by_contra v
  have z : f (conjugate g x) = 0 := not_not.mp fun r => v (interior_subset
    (s (subset_closure (l ▸ (show conjugate g x ∈ Function.support f from r)))))
  have f₁ : F 1 = 1 := by simpa [F,conjugate] using (e 1).mp (mem_singleton _)
  change F x = 0 at z
  simp only [NNReal.coe_one,one_mul,Real.dist_eq,Pi.smul_apply,smul_eq_mul,f₁,z,mul_one,
    mul_zero,sub_zero,abs_of_pos (inv_pos.mpr q)] at u
  rw [dist_comm] at u
  exact (mem_ball.mp hx).not_ge u

end Horizontal
end
end LiYau
