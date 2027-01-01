/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.StepProduct

/-! # Commuting energies and the vertical iterated carré du champ -/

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
theorem Symmetries.pair (r : Symmetries V A Z) (a : ∀ i, CMDiff ∞ (A i))
    (c : CMDiff ∞ f) :
    horizontalPair V f (horizontalPair Z f f) = horizontalPair Z f (horizontalPair V f f) := by
  ext x
  let G := fun k => Y (Z k) f
  have b (k) : CMDiff ∞ (G k) := smooth _ c
  change (∑ i, Y (V i) f x * Y (V i) (fun y => ∑ k, (G k * G k) y) x) =
    ∑ k, G k x * Y (Z k) (horizontalPair V f f) x
  simp_rw [sum _ (F:=fun k => G k * G k) (fun k => (b k).mul (b k)),Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [r.gamma a k c,horizontalPair,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [horizontal_mul _ (b k) (b k)]
  unfold G
  ring

theorem Symmetries.vertical (r : Symmetries V A Z) (c : CMDiff ∞ f) (x : X) :
    laplace V A (horizontalPair Z f f) x / 2 - horizontalPair Z f (laplace V A f) x =
      mixed V Z f x := by
  let G := fun k => Y (Z k) f
  have b (k) : CMDiff ∞ (G k) := smooth _ c
  have h : laplace V A (horizontalPair Z f f) x = ∑ k, laplace V A (G k * G k) x := by
    change (∑ j, part (V j) (A j) (fun y => ∑ k, (G k * G k) y) x) = _
    simp_rw [part_sum _ _ (F:=fun k => G k * G k) (fun k => (b k).mul (b k))]
    rw [Finset.sum_comm]
    rfl
  rw [h,Finset.sum_div]
  change _ - (∑ k, G k x * Y (Z k) (laplace V A f) x) = _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [product _ _ (b k) (b k),r k f c]
  unfold G
  ring

end Bochner
end
end LiYau.VectorForm
