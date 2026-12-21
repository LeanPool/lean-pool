/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.StepControl

/-! # Mixed derivative control in a transverse frame -/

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

theorem transverse_control (v : ι) (w : Field I X) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ∀ f : X → ℝ, CMDiff ∞ f →
      Y w (Y (V v) f) x ^ 2 ≤ C * (horizontalPair V f f x + hessian V f x + mixed V Z f x) := by
  obtain ⟨C,c,d⟩ := s.field_bound z w
  choose B p l using fun k => jet_control s b (lie (Z k) (V v))
  have a : 0 ≤ ∑ k, B k := Finset.sum_nonneg fun k _ => p k
  refine ⟨C*(3+2*∑ k, B k),by positivity,fun x f h => ?_⟩
  have t (k) : Y (Z k) (Y (V v) f) x ^ 2 ≤
      2 * (B k * (horizontalPair V f f x + hessian V f x) +
        horizontalPair V (Y (Z k) f) (Y (Z k) f) x) := by
    have r := l k x f h
    rw [s.action _ _ h] at r
    nlinarith [component V v (Y (Z k) f) x,
      sq_nonneg (Y (Z k) (Y (V v) f) x - 2*Y (V v) (Y (Z k) f) x)]
  have r := Finset.sum_le_sum (s:=Finset.univ) (fun k _ => t k)
  simp only [sq,← Finset.mul_sum,Finset.sum_add_distrib,← Finset.sum_mul] at r
  change horizontalPair Z (Y (V v) f) (Y (V v) f) x ≤
    2 * ((∑ k, B k) * (horizontalPair V f f x + hessian V f x) + mixed V Z f x) at r
  refine (d x _ (smooth _ h)).trans ?_
  rw [combined,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ c
  nlinarith [column V v f x,pair_pos V f x,hessian_pos V f x,mixed_nonneg V Z f x,
    mul_nonneg a (mixed_nonneg V Z f x)]

end Bochner
end
end LiYau.VectorForm
