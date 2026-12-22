/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import LeanPool.LiYau.Lie.Control

/-! # The horizontal gradient controls oscillation along every subunit arc -/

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
variable {y z : X} {r s t : ℝ} {γ : ℝ → X} {a : ι → ℝ}
omit [LieGroup I ∞ X]

theorem Travel.bound (h : Travel V x y r) (c : CMDiff ∞ f)
    (b : ∀ w, horizontalPair V f f w ≤ 1) : |f x - f y| ≤ r := by
  induction h with
  | join _ _ i j => exact (abs_sub_le _ _ _).trans (add_le_add i j)
  | @arc r γ p l d =>
    rcases p.eq_or_lt with e|q
    · subst r
      simp
    have k (t) (i : t ∈ Ioo 0 r) : HasDerivAt (f ∘ γ) (deriv (f ∘ γ) t) t ∧
        |deriv (f ∘ γ) t| ≤ 1 := by
      obtain ⟨a,z,u⟩ := d t i
      have j := u.apply c
      refine ⟨j.differentiableAt.hasDerivAt,?_⟩
      rw [j.deriv]
      apply le_of_sq_le_sq _ zero_le_one
      rw [sq_abs,one_pow]
      have g : ∑ i, horizontal (V i) f (γ t) ^ 2 ≤ 1 := by
        simpa only [sq,horizontalPair] using b (γ t)
      exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a
        (fun i => horizontal (V i) f (γ t))).trans ((mul_le_of_le_one_left
          (Finset.sum_nonneg fun _ _ => sq_nonneg _) z).trans g)
    obtain ⟨t,i,e⟩ := exists_deriv_eq_slope (f ∘ γ) q (c.continuous.comp_continuousOn l)
      (fun t i => (k t i).1.differentiableAt.differentiableWithinAt)
    have y := (k t i).2
    rw [e,sub_zero,abs_div,abs_of_pos q,div_le_iff₀ q,one_mul,abs_sub_comm] at y
    exact y

theorem ControlDistance.lipschitz (h : ControlDistance V) (c : CMDiff ∞ f)
    (b : ∀ w, horizontalPair V f f w ≤ 1) : LipschitzWith 1 f := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one,one_mul,Real.dist_eq]
  exact (h x y).2 fun _ a => Travel.bound a c b

end Horizontal
end
end LiYau
