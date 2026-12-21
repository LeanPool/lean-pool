/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import LeanPool.LiYau.Lie.Core
public import LeanPool.LiYau.HilbertUltra

/-! # Lower semicontinuity before imposing the Markov property -/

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
variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
namespace Horizontal
omit [LieGroup I ∞ X] [BorelSpace X]

theorem lower {u : ℕ → Space μ V} {v : Lp ℝ 2 μ} {C : ℕ → ℝ} {M : ℝ}
    (t : Tendsto (fun n => (form μ V).j (u n)) atTop (𝓝 v))
    (b : ∀ n, (form μ V).energy (u n) (u n) ≤ C n) (l : Tendsto C atTop (𝓝 M)) :
    ∃ a : Space μ V, (form μ V).j a = v ∧ (form μ V).energy a a ≤ M := by
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have p : U.toFilter ≤ atTop := Ultrafilter.of_le _
  have s := ((t.norm.pow 2).add l).mono_left p
  have h (n) : ‖u n‖^2 ≤ ‖(form μ V).j (u n)‖^2 + C n := by
    rw [graph_norm]
    exact add_le_add_right (b n) _
  obtain ⟨a,q⟩ := weak_ultralimit (a:=u) (C:=√(‖v‖^2+M+1)) U (by
    intro z
    filter_upwards [s.eventually (gt_mem_nhds (lt_add_one _))] with n hn
    rw [mul_comm]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (Real.le_sqrt_of_sq_le ((h n).trans hn.le)) (norm_nonneg z)))
  have e : (form μ V).j a = v := by
    apply ext_inner_left ℝ
    intro z
    have w := q ((form μ V).j.adjoint z)
    simp only [ContinuousLinearMap.adjoint_inner_left] at w
    exact tendsto_nhds_unique w (tendsto_const_nhds.inner (t.mono_left p))
  refine ⟨a,e,?_⟩
  have y : 2 * inner ℝ a a ≤ ‖a‖^2 + (‖v‖^2+M) := by
    apply le_of_tendsto_of_tendsto ((q a).const_mul 2) (s.const_add _)
    filter_upwards with n
    have i := sq_nonneg ‖a-u n‖
    rw [norm_sub_sq_real] at i
    linarith [h n]
  rw [real_inner_self_eq_norm_sq,graph_norm,e] at y
  linarith

end Horizontal
end
end LiYau
