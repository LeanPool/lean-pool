/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.StepTwo

/-! # First derivatives controlled by horizontal jets at step two -/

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

theorem jet_control (w : Field I X) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ∀ f : X → ℝ, CMDiff ∞ f →
      Y w f x ^ 2 ≤ C * (horizontalPair V f f x + hessian V f x) := by
  obtain ⟨C,c,d⟩ := s.field_bound (V:=Sum.elim V (brackets V)) b w
  let m : ℝ := Fintype.card (ι × ι)
  refine ⟨C*(1+m*4),by unfold m; positivity,fun x f a => ?_⟩
  have t (p : ι × ι) : Y (brackets V p) f x ^ 2 ≤ 4 * hessian V f x := by
    rw [brackets,s.action _ _ a]
    have l (i j) := (component V i (Y (V j) f) x).trans (column V j f x)
    nlinarith [l p.1 p.2,l p.2 p.1,
      sq_nonneg (Y (V p.1) (Y (V p.2) f) x + Y (V p.2) (Y (V p.1) f) x)]
  have l := Finset.sum_le_sum (s:=Finset.univ) (fun p _ => t p)
  simp only [sq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at l
  change horizontalPair (brackets V) f f x ≤ m * (4 * hessian V f x) at l
  refine (d x f a).trans ?_
  rw [combined,mul_assoc]
  have z : 0 ≤ m := by unfold m; positivity
  exact mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg z (pair_pos V f x),hessian_pos V f x]) c

theorem vertical_control (Z : α → Field I X) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, ∀ f : X → ℝ, CMDiff ∞ f →
      horizontalPair Z f f x ≤ C * (horizontalPair V f f x + hessian V f x) := by
  choose C p l using fun k => jet_control s b (Z k)
  refine ⟨(∑ k, C k)+1,by linarith [Finset.sum_nonneg (s:=Finset.univ) (fun k _ => p k)],
    fun x f a => ?_⟩
  have r := Finset.sum_le_sum (s:=Finset.univ) (fun k _ => l k x f a)
  simp only [sq,← Finset.sum_mul] at r
  exact r.trans (mul_le_mul_of_nonneg_right (by linarith) (add_nonneg (pair_pos _ _ _)
    (hessian_pos _ _ _)))

end Bochner
end
end LiYau.VectorForm
