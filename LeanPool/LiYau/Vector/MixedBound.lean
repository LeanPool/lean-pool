/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.MixedControl

/-! # Control of the Bochner error at step two -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau.VectorForm
noncomputable section
variable {E H X ι α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [Fintype ι] [Fintype α] {V : ι → Field I X} {Z : α → Field I X}
  {f g : X → ℝ} {x : X} {A : ι → X → ℝ}
local notation "Y" => horizontal
variable [FiniteDimensional ℝ E]
namespace Bochner
variable [MeasurableSpace X] {μ : Measure X}
  [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure] [Nontrivial E]
  [CompactSpace X] (s : SmoothDensity I μ ν) (b : ∀ x, StepTwo V x)
include s b
variable (z : ∀ x, FullRank (Sum.elim V Z) x)
include z
theorem mixed_error (i j : ι) {a : X → ℝ} (d : CMDiff ∞ a) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : X → ℝ, CMDiff ∞ f → ∀ x,
      error (V j) (V i) a f x ^ 2 ≤ C * (horizontalPair V f f x + hessian V f x
        + mixed V Z f x) := by
  obtain ⟨B,p,l⟩ := jet_control s b (lie (V j) (V i))
  obtain ⟨D,e,g⟩ := transverse_control s b z j (lie (V j) (V i))
  obtain ⟨M,q,t⟩ := jet_control s b (lie (V j) (lie (V j) (V i)))
  obtain ⟨R,k⟩ := isCompact_univ.exists_bound_of_continuousOn d.continuous.continuousOn
  obtain ⟨S,u⟩ :=
    isCompact_univ.exists_bound_of_continuousOn (smooth (V i) d).continuous.continuousOn
  refine ⟨4 * (4*D + M + R^2*B + S^2) + 1,by positivity,?_⟩
  intro f c x
  rw [error_eq s _ _ d c]
  have z := pair_pos V f x
  have y := hessian_pos V f x
  have r := g x f c
  have P := mixed_nonneg V Z f x
  have m := t x f c
  have v := l x f c
  have n := component V j f x
  have o (a b c d : ℝ) : (2*a + b - c + d)^2 ≤ 4*(4*a^2+b^2+c^2+d^2) := by
    nlinarith [sq_nonneg (2*a-b),sq_nonneg (c+d),sq_nonneg (2*a+b+c-d)]
  refine (o _ _ _ _).trans ?_
  rw [mul_pow,mul_pow]
  have K : (a x)^2 ≤ R^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (k x trivial) _
  have U : (Y (V i) a x)^2 ≤ S^2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (u x trivial) _
  have w := mul_le_mul K v (sq_nonneg _) (sq_nonneg R)
  have W := mul_le_mul U n (sq_nonneg _) (sq_nonneg S)
  nlinarith [mul_nonneg q P,mul_nonneg (mul_nonneg (sq_nonneg R) p) P,
    mul_nonneg (sq_nonneg S) (add_nonneg y P)]

end Bochner
end
end LiYau.VectorForm
