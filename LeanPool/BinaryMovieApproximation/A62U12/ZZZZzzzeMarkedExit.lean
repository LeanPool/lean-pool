/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzzcAgeInformation
public import LeanPool.BinaryMovieApproximation.A62U12.LBins

/-! Supports the binary-movie formalization, beginning with `selectedSlope`. -/

@[expose] public section

noncomputable section



namespace A62U12.Ideal
open A62U12.Flow A62U12.Path Matrix NormedSpace Filter MeasureTheory Set
open scoped Matrix.Norms.Operator Topology
variable {B E : Type*} [Fintype B] [DecidableEq B] [Fintype E] (P : Passage B E)
/-- Derivative contribution from the surviving-row velocity to the selected exit density. -/
def selectedSlope (a : B → E → ℝ) (t : ℝ) :=
  ∑ i, ∑ e, velocity P t i * P.out i e * a i e
theorem success_slope (a : B → E → ℝ) (t : ℝ) :
    HasDerivAt (successDensity P a) (selectedSlope P a t) t :=
  HasDerivAt.fun_sum fun i _ =>
    HasDerivAt.fun_sum fun _e _ => ((age_forward P t i).mul_const _).mul_const _
theorem selected_square (a : B → E → ℝ) (ha : ∀ i e, a i e ∈ Icc 0 1) (t : ℝ)
    (hp : ∀ i, 0 < ageRow P t i) :
    A62U12.scoreEnergy (successDensity P a) (selectedSlope P a) t ≤ lossScore P t := by
  let f := successDensity P a t
  let n := f + t * selectedSlope P a t
  let k := n / f
  let w (i : B) (e : E) := ageRow P t i * P.out i e * a i e
  let l (i : B) := 1 + liveScore P t i
  have v (i : B) : ageRow P t i * l i = ageRow P t i + clockTangent P t i := by
    dsimp [l, liveScore]; field_simp [(hp i).ne']
  have wf : (∑ i, ∑ e, w i e) = f := rfl
  have wn : (∑ i, ∑ e, w i e * l i) = n := by
    dsimp [n, f, successDensity, selectedSlope]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro e _
    dsimp [w]; unfold clockTangent at v; linear_combination P.out i e * a i e * (v i)
  have hL : (∑ i, ∑ e, w i e * (l i) ^ 2) ≤ lossScore P t := by
    unfold lossScore; simp only [escapePart, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_le_sum; intro i _; apply Finset.sum_le_sum; intro e _
    exact
      mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (mul_nonneg (hp i).le (P.out0 ..)) (ha i e).2) (sq_nonneg _)
  apply le_trans _ hL
  have sq (i : B) (e : E) : 2 * k * (w i e * l i) - k ^ 2 * w i e ≤ w i e * (l i) ^ 2 := by
    have nn := mul_nonneg (mul_nonneg (hp i).le (P.out0 i e)) (ha i e).1
    change 0 ≤ w i e at nn
    nlinarith only [mul_nonneg nn (sq_nonneg (l i - k))]
  have s :=
    Finset.sum_le_sum (s := Finset.univ) fun (i : B) _ =>
      Finset.sum_le_sum (s := Finset.univ) fun (e : E) _ => sq i e
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, wf, wn] at s
  change n ^ 2 / f ≤ _
  by_cases hf : f = 0
  · rw [hf, div_zero];
    exact
      Finset.sum_nonneg fun i _ =>
        Finset.sum_nonneg fun e _ =>
          mul_nonneg (mul_nonneg (mul_nonneg (hp i).le (P.out0 ..)) (ha ..).1) (sq_nonneg _)
  · convert s using 1; dsimp [k]; field_simp; ring
theorem gated_info_balance (a : B → E → ℝ) (ha : ∀ i e, a i e ∈ Icc 0 1) (t : ℝ) (ht : 0 ≤ t)
    (hp : ∀ i, 0 < ageRow P t i) :
    infoRate P t + A62U12.scoreEnergy (successDensity P a) (selectedSlope P a) t ≤
      fractionalExpense P t :=
  by linarith [selected_square P a ha t hp, information_loss P t ht hp]
end A62U12.Ideal
