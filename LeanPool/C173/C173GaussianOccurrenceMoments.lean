/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173Call31GaussianCoordinateTilt
public import LeanPool.C173.C173Call29ConditionalWickCore
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-! # Integrable occurrence products at arbitrary Gaussian covariance -/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace C173.Call29

/-- An occurrence product of continuous factors is continuous. -/
theorem continuous_occurrenceProduct {X : Type*} {L A : Type} [Lean.Grind.CommRing A]
    [TopologicalSpace X] [TopologicalSpace A]
    [ContinuousMul A] {x : L → X → A} (hx : ∀ i, Continuous (x i)) (xs : List L) :
    Continuous (fun y ↦ occurrenceProduct (fun i ↦ x i y) xs) := by
  induction xs with
  | nil => exact continuous_const
  | cons i xs ih => exact (hx i).mul ih

end C173.Call29

namespace C173

noncomputable section

/-- Gaussian square-exponential integrability dominates every polynomial
times a linear exponential of the norm, including at singular covariance. -/
theorem gaussian_radial_polynomial_exp_integrable {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ : Measure E) [IsGaussian μ] (n : ℕ) (d : ℝ) :
    Integrable (fun x : E ↦ (1 + ‖x‖)^n * Real.exp (d * ‖x‖)) μ := by
  obtain ⟨c, hc, hμ⟩ := IsGaussian.exists_integrable_exp_sq μ
  let b : ℝ := (n : ℝ) + d
  let M : ℝ := b^2 / (4*c)
  refine (hμ.const_mul (Real.exp M)).mono' (by fun_prop) (Filter.Eventually.of_forall fun x ↦ ?_)
  let r := ‖x‖
  have hr : 0 ≤ r := norm_nonneg _
  change ‖(1+r)^n * Real.exp (d*r)‖ ≤ Real.exp M * Real.exp (c*r^2)
  have hn : 0 ≤ (1+r)^n * Real.exp (d*r) := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hn, ← Real.exp_add]
  calc
    _ ≤ Real.exp (r)^n * Real.exp (d*r) := by
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (by simpa only [add_comm] using Real.add_one_le_exp r) n)
        (Real.exp_pos _).le
    _ = Real.exp (b*r) := by rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; unfold b; ring
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      apply (mul_le_mul_iff_left₀ (show 0 < 4*c by positivity)).mp
      have hM : M * (4*c) = b^2 := by unfold M; field_simp [hc.ne']
      calc
        _ ≤ M * (4*c) + (c*r^2) * (4*c) := by
          rw [hM]
          nlinarith only [sq_nonneg (2*c*r - b)]
        _ = _ := (add_mul _ _ _).symm

variable {ι : Type} [Fintype ι]

/-- Products track occurrences, so this bound remains valid with repeated labels. -/
theorem norm_occurrenceProduct_le (x : EuclideanSpace ℝ ι) (xs : List ι) :
    ‖Call29.occurrenceProduct (fun i ↦ x i) xs‖ ≤ ‖x‖^xs.length := by
  induction xs with
  | nil => simp [Call29.occurrenceProduct]
  | cons i is ih =>
    simp only [Call29.occurrenceProduct, norm_mul, List.length_cons, pow_succ']
    exact mul_le_mul (PiLp.norm_apply_le x i) ih (norm_nonneg _) (norm_nonneg _)

omit [Fintype ι] in
/-- All finite products of actual Gaussian coordinates are integrable. -/
theorem gaussian_occurrence_integrable [Finite ι] (μ : Measure (EuclideanSpace ℝ ι))
    [IsGaussian μ] (xs : List ι) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦ Call29.occurrenceProduct (fun i ↦ x i) xs) μ := by
  let : Fintype ι := Fintype.ofFinite ι
  have hM : Measurable
      (fun x : EuclideanSpace ℝ ι ↦ Call29.occurrenceProduct (fun i ↦ x i) xs) := by
    induction xs with
    | nil => exact measurable_const
    | cons i is ih =>
      exact (((measurable_pi_apply i).comp (WithLp.measurable_ofLp _ _)).mul ih)
  refine (gaussian_radial_polynomial_exp_integrable μ xs.length 0).mono' hM.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [zero_mul, Real.exp_zero, mul_one]
  exact (norm_occurrenceProduct_le x xs).trans
    (pow_le_pow_left₀ (norm_nonneg _) (by linarith) _)

omit [Fintype ι] in
/-- The scalar tilt derivative is dominated for every actual occurrence
polynomial. The Gaussian covariance need not be invertible. -/
theorem gaussian_occurrence_tilt_integrable [Finite ι] (μ : Measure (EuclideanSpace ℝ ι))
    [IsGaussian μ] (a : ι) (xs : List ι) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦ (|x a| * Real.exp |x a|) *
        |Call29.occurrenceProduct (fun i ↦ x i) xs|) μ := by
  let : Fintype ι := Fintype.ofFinite ι
  have hX : Measurable (fun x : EuclideanSpace ℝ ι ↦ x a) :=
    (measurable_pi_apply a).comp (WithLp.measurable_ofLp _ _)
  have hXabs : Measurable (fun x : EuclideanSpace ℝ ι ↦ |x a|) := by
    simpa only [Real.norm_eq_abs] using hX.norm
  have hM : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ ι ↦ |Call29.occurrenceProduct (fun i ↦ x i) xs|) μ := by
    simpa only [Real.norm_eq_abs] using
      (gaussian_occurrence_integrable μ xs).aestronglyMeasurable.norm
  refine (gaussian_radial_polynomial_exp_integrable μ (xs.length + 1) 1).mono'
    (((hXabs.mul (Real.continuous_exp.measurable.comp hXabs)).aestronglyMeasurable).mul hM)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  have hx : |x a| ≤ ‖x‖ := PiLp.norm_apply_le x a
  have hp := norm_occurrenceProduct_le x xs
  rw [Real.norm_eq_abs] at hp
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), one_mul, pow_succ']
  calc
    _ ≤ (‖x‖ * Real.exp ‖x‖) * ‖x‖^xs.length := by
      exact mul_le_mul
        (mul_le_mul hx (Real.exp_le_exp.mpr hx) (Real.exp_pos _).le (norm_nonneg _))
        hp (abs_nonneg _) (by positivity)
    _ = (‖x‖ * ‖x‖^xs.length) * Real.exp ‖x‖ := by ring
    _ ≤ _ := by
      gcongr
      · linarith
      · linarith

end
end C173
