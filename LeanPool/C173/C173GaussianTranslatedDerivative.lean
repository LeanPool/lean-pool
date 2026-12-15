/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173GaussianOccurrenceMoments
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Differentiation of the actual translated Gaussian occurrence product -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace C173

noncomputable section

variable {ι : Type}

private theorem hasDerivAt_occurrence_translate (x c : ι → ℝ) (xs : List ι) (t : ℝ) :
    HasDerivAt (fun u ↦ Call29.occurrenceProduct (fun j ↦ x j + u * c j) xs)
      (Call29.shiftLinear (fun j ↦ x j + t * c j) c xs) t := by
  induction xs with
  | nil => exact hasDerivAt_const t 1
  | cons i is ih =>
    have hi : HasDerivAt (fun u ↦ x i + u * c i) (c i) t := by
      simpa only [id_eq, one_mul, zero_add] using
        (hasDerivAt_const t (x i)).fun_add ((hasDerivAt_id t).mul_const (c i))
    exact hi.mul ih

/-- A finite occurrence product of measurable scalar legs is measurable. -/
theorem measurable_occurrence {E : Type*} [MeasurableSpace E]
    {x : ι → E → ℝ} (hx : ∀ i, Measurable (x i)) (xs : List ι) :
    Measurable (fun y ↦ Call29.occurrenceProduct (fun i ↦ x i y) xs) := by
  induction xs with
  | nil => exact measurable_const
  | cons i is ih => exact (hx i).mul ih

private theorem measurable_shiftLinear {E : Type*} [MeasurableSpace E]
    {x : ι → E → ℝ} (hx : ∀ i, Measurable (x i)) (c : ι → ℝ) (xs : List ι) :
    Measurable (fun y ↦ Call29.shiftLinear (fun i ↦ x i y) c xs) := by
  induction xs with
  | nil => exact measurable_const
  | cons i is ih =>
    exact (measurable_const.mul (measurable_occurrence hx is)).add ((hx i).mul ih)

private theorem norm_occurrence_and_shiftLinear_le {x c : ι → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hx : ∀ i, ‖x i‖ ≤ B) (hc : ∀ i, ‖c i‖ ≤ B) (xs : List ι) :
    ‖Call29.occurrenceProduct x xs‖ ≤ B ^ xs.length ∧
    ‖Call29.shiftLinear x c xs‖ ≤ (xs.length : ℝ) * B ^ xs.length := by
  induction xs with
  | nil => simp [Call29.occurrenceProduct, Call29.shiftLinear]
  | cons i is ih =>
    have h₁ := mul_le_mul (hx i) ih.1 (norm_nonneg _) hB
    have h₂ := mul_le_mul (hc i) ih.1 (norm_nonneg _) hB
    have h₃ := mul_le_mul (hx i) ih.2 (norm_nonneg _) hB
    constructor
    · simpa only [Call29.occurrenceProduct, norm_mul, List.length_cons, pow_succ'] using h₁
    · simp only [Call29.shiftLinear, List.length_cons, Nat.cast_add, Nat.cast_one, pow_succ']
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      calc
        _ ≤ B * B ^ is.length + B * ((is.length : ℝ) * B ^ is.length) := add_le_add h₂ h₃
        _ = _ := by ring

variable [Fintype ι]

omit [Fintype ι] in
/-- For every finite occurrence list, the actual Gaussian integral after
a common coordinate translation has the first derivative given by the
finite occurrence polynomial. -/
theorem hasDerivAt_gaussian_translated_occurrence [Finite ι]
    (μ : Measure (EuclideanSpace ℝ ι)) [IsGaussian μ]
    (c : ι → ℝ) (xs : List ι) :
    HasDerivAt (fun t : ℝ ↦ ∫ x, Call29.occurrenceProduct (fun j ↦ x j + t * c j) xs ∂μ)
      (∫ x, Call29.shiftLinear (fun j ↦ x j) c xs ∂μ) 0 := by
  let : Fintype ι := Fintype.ofFinite ι
  let E := EuclideanSpace ℝ ι
  let U (t : ℝ) (x : E) := Call29.occurrenceProduct (fun j ↦ x j + t * c j) xs
  let U' (t : ℝ) (x : E) := Call29.shiftLinear (fun j ↦ x j + t * c j) c xs
  let s : Set ℝ := Metric.ball 0 1
  let A : ℝ := 1 + ∑ i, ‖c i‖
  let bound (x : E) := (xs.length : ℝ) * A ^ xs.length * (1 + ‖x‖) ^ xs.length
  have hA : 1 ≤ A := by
    unfold A
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hc (i : ι) : ‖c i‖ ≤ A := by
    have h := Finset.single_le_sum (f := fun i ↦ ‖c i‖)
      (fun j _ ↦ norm_nonneg _) (Finset.mem_univ i)
    unfold A
    linarith
  have hX (t : ℝ) (j : ι) : Measurable (fun x : E ↦ x j + t * c j) :=
    ((measurable_pi_apply j).comp (WithLp.measurable_ofLp _ _)).add_const _
  have hbound : Integrable bound μ := by
    simpa only [bound, zero_mul, Real.exp_zero, mul_one] using
      (gaussian_radial_polynomial_exp_integrable μ xs.length 0).const_mul
        ((xs.length : ℝ) * A ^ xs.length)
  have hUniform (x : E) (t : ℝ) (ht : t ∈ s) : ‖U' t x‖ ≤ bound x := by
    have ht' : ‖t‖ ≤ 1 := by
      exact le_of_lt (by simpa only [s, Metric.mem_ball, dist_zero_right] using ht)
    let B := A * (1 + ‖x‖)
    have hAB : A ≤ B := by
      unfold B
      nlinarith only [mul_nonneg (show 0 ≤ A by linarith) (norm_nonneg x)]
    have hXB (j : ι) : ‖x j + t * c j‖ ≤ B := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul]
      have hprod : ‖t‖ * ‖c j‖ ≤ A := by
        exact le_trans (mul_le_of_le_one_left (norm_nonneg _) ht') (hc j)
      have hx := PiLp.norm_apply_le x j
      unfold B
      nlinarith only [hA, hc j, hprod, hx, norm_nonneg x,
        mul_nonneg (sub_nonneg.mpr hA) (norm_nonneg x)]
    have hd := (norm_occurrence_and_shiftLinear_le (show 0 ≤ B by linarith)
      hXB (fun j ↦ (hc j).trans hAB) xs).2
    exact hd.trans_eq (by simp only [B, bound, mul_pow]; ring)
  have hs : s ∈ nhds (0 : ℝ) := Metric.ball_mem_nhds _ (by norm_num)
  have hu0 : Integrable (U 0) μ := by
    simpa only [U, zero_mul, add_zero] using gaussian_occurrence_integrable μ xs
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := U) (F' := U') hs
    (.of_forall fun t ↦ (measurable_occurrence (hX t) xs).aestronglyMeasurable)
    hu0 (measurable_shiftLinear (hX 0) c xs).aestronglyMeasurable
    (.of_forall hUniform) hbound
    (.of_forall fun x t _ ↦ hasDerivAt_occurrence_translate (fun j ↦ x j) c xs t)).2
  simpa only [U, U', zero_mul, add_zero] using hd

end
end C173
