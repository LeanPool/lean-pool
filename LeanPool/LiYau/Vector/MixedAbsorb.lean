/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.MixedBound

/-! # Splitting the mixed error between the two energy terms -/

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

omit [FiniteDimensional ℝ E] in
theorem split_error {u e g h m C δ t : ℝ} (p : 0 < C) (d : 0 < δ) (j : 0 < t)
    (a : u ^ 2 ≤ g) (l : 0 ≤ h) (k : 0 ≤ m) (b : e ^ 2 ≤ C * (g + h + m)) :
    -((C/δ+δ)+(C/δ)/t)*g - δ*h - δ*t*m ≤ u*e := by
  let r := δ*t/(1+t)
  have y : 0 < r := by unfold r; positivity
  have v := absorb p y a (h:=h+m) (by rwa [← add_assoc])
  have i : r ≤ δ := by unfold r; rw [div_le_iff₀ (by positivity)]; linarith
  have w : r ≤ δ*t := div_le_self (by positivity) (by linarith)
  rw [show C/r = C/δ + (C/δ)/t by unfold r; field_simp; ring] at v
  linarith [mul_le_mul_of_nonneg_right i (le_trans (sq_nonneg u) a),
    mul_le_mul_of_nonneg_right i l,mul_le_mul_of_nonneg_right w k]

variable [MeasurableSpace X] {μ : Measure X}
  [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure] [Nontrivial E]
  [CompactSpace X] (s : SmoothDensity I μ ν) (b : ∀ x, StepTwo V x)
include s b
variable (z : ∀ x, FullRank (Sum.elim V Z) x)
include z

theorem mixed_bound (a : ∀ i, CMDiff ∞ (A i)) :
    ∃ R K : ℝ, 0 ≤ K ∧ ∀ f : X → ℝ, CMDiff ∞ f → ∀ x, ∀ t > 0,
      hessian V f x / 2 - (R + K/t) * horizontalPair V f f x ≤
        laplace V A (horizontalPair V f f) x / 2 - horizontalPair V f (laplace V A f) x +
          t * mixed V Z f x := by
  choose C p h using fun i j => mixed_error s b z i j (a j)
  let m : ℝ := Fintype.card ι
  let δ : ℝ := 1 / (2 * (m^2 + 1))
  have d : 0 < δ := by unfold δ; positivity
  have t : m * (m * δ) ≤ 1/2 := by
    unfold δ
    field_simp
    linarith
  refine ⟨∑ i, ∑ j, (C i j / δ + δ),∑ i, ∑ j, C i j / δ,
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => (div_pos (p i j) d).le,?_⟩
  intro f c x u j
  rw [expansion _ a c]
  have v := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    Finset.sum_le_sum (s:=Finset.univ) fun k _ =>
      split_error (p i k) d j (component V i f x) (hessian_pos V f x)
        (mixed_nonneg V Z f x) (h i k f c x)
  simp only [Finset.sum_sub_distrib,neg_mul,Finset.sum_neg_distrib,
    ← Finset.sum_mul,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Finset.sum_add_distrib,← Finset.sum_div] at v
  have l := mul_le_mul_of_nonneg_right t (hessian_pos V f x)
  have w := mul_le_mul_of_nonneg_right (t.trans (by norm_num : (1:ℝ)/2 ≤ 1))
    (mul_nonneg j.le (mixed_nonneg V Z f x))
  unfold m at l w
  simp only [Finset.sum_add_distrib,← Finset.sum_div,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul]
  linarith

end Bochner
end
end LiYau.VectorForm
