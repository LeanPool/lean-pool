/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.FiniteLipschitz
public import LeanPool.LiYau.Vector.ACShort

/-! # Lipschitz bounds for smooth projections of finite travel -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
namespace VectorForm
variable {v : Field I X} [Fintype ι] {V : ι → Field I X}
  {f g : X → ℝ} {x : X}
variable {y z : X} {r s t : ℝ} {γ : ℝ → X} {a : ι → ℝ}

open scoped NNReal
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {φ : X → F}

theorem Velocity.project (h : Velocity V γ t a) (c : CMDiff ∞ φ) :
    HasDerivAt (φ ∘ γ) (∑ i, a i • push φ (V i) (γ t)) t := by
  have derivative := hasDerivAt_comp_of_hasMFDerivAt h ((c (γ t)).mdifferentiableAt (by simp))
  simpa only [push, map_sum, map_smul] using derivative

theorem projected_lipschitz {S : Set ℝ} (k : S.Finite) (c : ContinuousOn γ (Icc 0 r))
    (d : ∀ t ∈ Ioo 0 r, t ∉ S → ∃ a : ι → ℝ, (∑ i, a i ^ 2) ≤ 1 ∧ Velocity V γ t a)
    (b : CMDiff ∞ φ) : ∃ C : ℝ≥0, LipschitzOnWith C (φ ∘ γ) (Icc 0 r) := by
  have j : ContinuousOn (fun t => ∑ i, ‖push φ (V i) (γ t)‖) (Icc 0 r) :=
    continuousOn_finsetSum _ (fun i _ =>
      ((push_smooth b (V i)).continuous.comp_continuousOn c).norm)
  obtain ⟨C,m⟩ := isCompact_Icc.exists_bound_of_continuousOn j
  refine ⟨‖C‖₊,finite_lipschitz k (b.continuous.comp_continuousOn c) ?_⟩
  intro t i o
  obtain ⟨a,u,v⟩ := d t i o
  have w := v.project b
  refine ⟨w.differentiableAt,?_⟩
  rw [w.deriv]
  change ‖∑ l, a l • push φ (V l) (γ t)‖ ≤ ‖C‖
  refine (norm_sum_le _ _).trans (le_trans ?_ ((le_abs_self _).trans
    ((m t (Ioo_subset_Icc_self i)).trans (le_abs_self _))))
  apply Finset.sum_le_sum
  intro l _
  rw [norm_smul,Real.norm_eq_abs]
  apply mul_le_of_le_one_left (norm_nonneg _)
  apply le_of_sq_le_sq _ zero_le_one
  rw [sq_abs,one_pow]
  exact (Finset.single_le_sum (f:=fun i => a i^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ _)).trans u

end VectorForm
end
end LiYau
