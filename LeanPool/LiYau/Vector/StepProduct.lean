/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.StepTwo

/-! # Product rules for the corrected sum of squares -/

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

omit [FiniteDimensional ℝ E]
theorem product (V : ι → Field I X) (A : ι → X → ℝ)
    (c : CMDiff ∞ f) (d : CMDiff ∞ g) (x : X) :
    laplace V A (f*g) x = f x * laplace V A g x + g x * laplace V A f x +
      2 * horizontalPair V f g x := by
  simp only [laplace,horizontalPair,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have t : Y (V i) (f*g) = f * Y (V i) g + g * Y (V i) f := funext (horizontal_mul _ c d)
  rw [t,add _ (c.mul (smooth _ d)) (d.mul (smooth _ c))]
  simp only [Pi.mul_apply,Pi.add_apply,horizontal_mul _ c (smooth _ d),
    horizontal_mul _ d (smooth _ c)]
  ring

theorem laplace_double (V : ι → Field I X) (A : ι → X → ℝ) (c : CMDiff ∞ f) :
    laplace V A (f+f) = laplace V A f + laplace V A f := by
  ext x
  simp only [laplace,add _ c c,add _ (smooth _ c) (smooth _ c),Pi.add_apply,mul_add,
    Finset.sum_add_distrib,Finset.sum_sub_distrib]
  ring

theorem laplace_smooth (V : ι → Field I X) (a : ∀ i, CMDiff ∞ (A i)) (c : CMDiff ∞ f) :
    CMDiff ∞ (laplace V A f) :=
  ContMDiff.sum fun i _ => (smooth _ (smooth _ c)).sub ((a i).mul (smooth _ c))

omit [Fintype α] in
theorem Symmetries.gamma (r : Symmetries V A Z) (a : ∀ i, CMDiff ∞ (A i))
    (k : α) (c : CMDiff ∞ f) (x : X) :
    Y (Z k) (horizontalPair V f f) x = 2 * horizontalPair V f (Y (Z k) f) x := by
  have d := r k _ (c.mul c)
  have l := laplace_smooth V a c
  have u : CMDiff ∞ (horizontalPair V f f) :=
    ContMDiff.sum fun i _ => (smooth _ c).mul (smooth _ c)
  have e : laplace V A (f*f) = (f * laplace V A f + horizontalPair V f f) +
      (f * laplace V A f + horizontalPair V f f) := by
    ext y
    rw [product _ _ c c]
    simp only [Pi.mul_apply,Pi.add_apply]
    ring
  have t : Y (Z k) (f*f) = f * Y (Z k) f + f * Y (Z k) f := funext (horizontal_mul _ c c)
  have b := (c.mul l).add u
  rw [e,t,add _ b b,add _ (c.mul l) u,laplace_double _ _ (c.mul (smooth _ c))] at d
  have p := congrFun d x
  simp only [Pi.add_apply,horizontal_mul _ c l,r k _ c,product _ _ c (smooth _ c)] at p
  linarith

end Bochner
end
end LiYau.VectorForm
