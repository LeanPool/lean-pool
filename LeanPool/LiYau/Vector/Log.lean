/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.Projection

/-! # Pointwise logarithmic energy of a smooth positive slice -/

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
variable {t s R : ℝ} {u w : ℝ → X → ℝ} {A : ι → X → ℝ}
local notation "P" => ModelWithCorners.prod 𝓘(ℝ,ℝ) I
local notation "S" => 𝓘(ℝ,ℝ)
variable {D T : Set (ℝ × X)} {m : ℝ}

theorem horizontal_log (v : Field I X) (c : CMDiffAt ∞ f x) (p : 0 < f x) :
    horizontal v (Real.log ∘ f) x = horizontal v f x / f x := by
  have d := Real.hasDerivAt_log p.ne'
  unfold horizontal
  rw [mvfderiv_comp_apply _ d.differentiableAt.mdifferentiableAt
    (c.mdifferentiableAt (by simp)),mvfderiv_eq_fderiv,d.hasFDerivAt.fderiv]
  change mvfderiv I f x (v.val x) * (f x)⁻¹ = mvfderiv I f x (v.val x) / f x
  rw [div_eq_mul_inv]

theorem log_energy (V : ι → Field I X) (c : CMDiffAt ∞ f x) (p : 0 < f x) :
    horizontalPair V (Real.log ∘ f) (Real.log ∘ f) x =
      (horizontalNorm V f x / f x)^2 := by
  rw [div_pow,horizontalNorm,sq_sqrt (horizontalPair_nonneg _ _ _)]
  simp only [horizontalPair,horizontal_log _ c p,Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => by ring

end VectorForm
end
end LiYau
