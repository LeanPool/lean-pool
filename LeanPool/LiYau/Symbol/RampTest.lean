/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Symbol.Ramp
public import LeanPool.LiYau.Symbol.Laplacian

/-! # Pointwise estimate for a smooth positive-part energy test -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
open VectorForm
variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
namespace DiffusionSymbol
variable {f g : X → ℝ} {x : X} (A : DiffusionSymbol I X)
namespace Comparison
variable {w : X → ℝ} {M B : ℝ}

theorem ramp_test (c : CMDiff ∞ f) (d : CMDiff ∞ g) (i : f x ≤ M) :
    -(M^2 * A.pair g g x) ≤ A.pair f ((ramp ∘ f)*(g*g)) x := by
  let v := A.grad c
  have b : CMDiff ∞ (ramp ∘ f) := ramp_smooth.contMDiff.comp c
  change _ ≤ VectorForm.horizontal v ((ramp ∘ f)*(g*g)) x
  rw [VectorForm.horizontal_mul v b (d.mul d),VectorForm.horizontal_mul v d d,
    VectorForm.chain _ c ramp_smooth,Pi.mul_apply,Function.comp_apply]
  change _ ≤ ramp (f x) * (g x * A.pair f g x + g x * A.pair f g x) +
    g x * g x * (A.pair f f x * deriv ramp (f x))
  have h := mul_le_mul_of_nonneg_left (ramp_deriv (f x))
    (mul_nonneg (sq_nonneg (g x)) (A.pair_nonneg f x))
  have e : 0 ≤ Real.smoothTransition (f x) * A.pair (f*g) (f*g) x :=
    mul_nonneg (Real.smoothTransition.nonneg _) (A.pair_nonneg _ _)
  have z : A.pair (f*g) (f*g) x = f x^2 * A.pair g g x +
      2 * f x * g x * A.pair f g x + g x^2 * A.pair f f x := by
    change VectorForm.horizontal (A.grad (c.mul d)) (f*g) x = _
    rw [VectorForm.horizontal_mul _ c d]
    change f x * A.pair (f*g) g x + g x * A.pair (f*g) f x = _
    rw [A.pair_comm _ g,A.pair_comm (f*g) f]
    change f x * VectorForm.horizontal (A.grad d) (f*g) x +
      g x * VectorForm.horizontal (A.grad c) (f*g) x = _
    rw [VectorForm.horizontal_mul _ c d,VectorForm.horizontal_mul _ c d]
    change f x * (f x * A.pair g g x + g x * A.pair g f x) +
      g x * (f x * A.pair f g x + g x * A.pair f f x) = _
    rw [A.pair_comm g f]
    ring
  have a : Real.smoothTransition (f x) * f x^2 ≤ M^2 := by
    rcases le_total (f x) 0 with j|j
    · rw [Real.smoothTransition.zero_of_nonpos j,zero_mul]
      exact sq_nonneg _
    exact (mul_le_of_le_one_left (sq_nonneg _) (Real.smoothTransition.le_one _)).trans
      (pow_le_pow_left₀ j i _)
  rw [z] at e
  rw [show ramp (f x) = f x * Real.smoothTransition (f x) from rfl]
  linarith only [e,h,mul_le_mul_of_nonneg_right a (A.pair_nonneg g x)]

end Comparison
end DiffusionSymbol
end
end LiYau
