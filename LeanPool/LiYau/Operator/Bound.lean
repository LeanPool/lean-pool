/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-! # Local operator norm bounds from smooth evaluations -/

@[expose] public section

open Set Filter Topology Metric
open scoped ContDiff
namespace LiYau.OperatorSmooth
noncomputable section
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {s : Set E} {x : E}
  {f : E → F →L[ℝ] G} (o : IsOpen s) (h : ∀ v, ContDiffOn ℝ ∞ (fun x => f x v) s)
include o h

theorem bound (i : x ∈ s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in 𝓝 x, ‖f y - f x‖ ≤ C * ‖y - x‖ := by
  obtain ⟨r,j,k⟩ := nhds_basis_closedBall.mem_iff.mp (o.mem_nhds i)
  let B := closedBall x r
  let L : B → F →L[ℝ] G := fun y => ‖y.val - x‖⁻¹ • (f y.val - f x)
  have a (v : F) : ∃ C : ℝ, ∀ y, ‖L y v‖ ≤ C := by
    obtain ⟨C,c⟩ := ((h v).mono k).exists_lipschitzOnWith (by simp)
      (convex_closedBall _ _) (isCompact_closedBall _ _)
    refine ⟨C,fun y => ?_⟩
    change ‖‖y.val - x‖⁻¹ • (f y.val v - f x v)‖ ≤ _
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ ‖y.val - x‖⁻¹)]
    by_cases b : y.val = x
    · simp [b]
    rw [inv_mul_le_iff₀ (norm_sub_pos_iff.mpr b),mul_comm]
    simpa only [dist_eq_norm] using c.dist_le_mul _ y.property _ (mem_closedBall_self j.le)
  obtain ⟨C,c⟩ := banach_steinhaus a
  refine ⟨max C 0,le_max_right _ _,?_⟩
  filter_upwards [closedBall_mem_nhds x j] with y hy
  by_cases b : y = x
  · simp [b]
  have z := (c ⟨y,hy⟩).trans (le_max_left C 0)
  change ‖‖y-x‖⁻¹ • (f y - f x)‖ ≤ _ at z
  rwa [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ ‖y-x‖⁻¹),
    inv_mul_le_iff₀ (norm_sub_pos_iff.mpr b),mul_comm] at z

theorem continuous (i : x ∈ s) : ContinuousAt f x := by
  obtain ⟨C,_,a⟩ := bound o h i
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ =>
    norm_nonneg _) a (by simpa using
      (((continuous_id.sub continuous_const).norm.const_mul C).tendsto x :
        Tendsto (fun y => C * ‖y-x‖) (𝓝 x) _)))

end
end LiYau.OperatorSmooth
