/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173GaussianTranslatedDerivative

/-! # Actual Gaussian occurrence moments satisfy Wick's recursion -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Matrix

namespace C173

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The actual moment associated with an occurrence list, including repeats. -/
def gaussianOccurrenceMoment (m : EuclideanSpace ℝ ι) (C : Matrix ι ι ℝ) (xs : List ι) : ℝ :=
  ∫ x, Call29.occurrenceProduct (fun i ↦ x i) xs ∂multivariateGaussian m C

private theorem integral_occurrence_list_sum {A E : Type*} [MeasurableSpace E]
    (μ : Measure E) (f : A → E → ℝ) (xs : List A)
    (hf : ∀ a ∈ xs, Integrable (f a) μ) :
    Integrable (fun x ↦ (xs.map (fun a ↦ f a x)).sum) μ ∧
      (∫ x, (xs.map (fun a ↦ f a x)).sum ∂μ) = (xs.map (fun a ↦ ∫ x, f a x ∂μ)).sum := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    have h₁ := hf a (by simp)
    have h₂ := ih (fun b hb ↦ hf b (by simp [hb]))
    constructor
    · exact h₁.add h₂.1
    · simp only [List.map_cons, List.sum_cons]
      rw [integral_add h₁ h₂.1, h₂.2]

private theorem integral_exp_occurrence_translate
    (m : EuclideanSpace ℝ ι) {C : Matrix ι ι ℝ} (hC : C.PosSemidef)
    (a : ι) (xs : List ι) (t : ℝ) :
    let P := multivariateGaussian m C
    let Z := t * m a + t ^ 2 * C a a / 2
    (∫ x, Real.exp (t * x a) * Call29.occurrenceProduct (fun i ↦ x i) xs ∂P) =
      Real.exp Z * (∫ x, Call29.occurrenceProduct (fun i ↦ x i + t * C i a) xs ∂P) := by
  dsimp only
  let F (x : EuclideanSpace ℝ ι) := Call29.occurrenceProduct (fun i ↦ x i) xs
  have hF : Measurable F := measurable_occurrence
    (fun i ↦ (measurable_pi_apply i).comp (WithLp.measurable_ofLp _ _)) xs
  let Z := t * m a + t ^ 2 * C a a / 2
  have h := Call31.integral_gaussian_coordinate_tilt m hC a t F hF
  change (∫ x, Real.exp (t * x a - Z) * F x ∂multivariateGaussian m C) =
    ∫ x, Call29.occurrenceProduct (fun i ↦ x i + t * C i a) xs ∂multivariateGaussian m C at h
  rw [← h, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  change Real.exp (t * x a) * F x = Real.exp Z * (Real.exp (t * x a - Z) * F x)
  rw [← mul_assoc, ← Real.exp_add, show Z + (t * x a - Z) = t * x a by ring]

/-- Wick's first-occurrence recursion for the actual finite Gaussian law,
including repeated coordinates and singular positive-semidefinite covariance. -/
theorem gaussian_occurrence_moment_recurrence
    (m : EuclideanSpace ℝ ι) {C : Matrix ι ι ℝ} (hC : C.PosSemidef)
    (a : ι) (xs : List ι) :
    gaussianOccurrenceMoment m C (a :: xs) = m a * gaussianOccurrenceMoment m C xs +
      ((Call17.chooseOne xs).map (fun p ↦ C a p.1 * gaussianOccurrenceMoment m C p.2)).sum := by
  let μ := multivariateGaussian m C
  let F (x : EuclideanSpace ℝ ι) := Call29.occurrenceProduct (fun i ↦ x i) xs
  let c : ι → ℝ := fun i ↦ C i a
  have hF : Measurable F := measurable_occurrence
    (fun i ↦ (measurable_pi_apply i).comp (WithLp.measurable_ofLp _ _)) xs
  have hL := Call31.hasDerivAt_gaussian_coordinate_weighted m C a F hF
    (gaussian_occurrence_integrable μ xs) (gaussian_occurrence_tilt_integrable μ a xs)
  have hShift := hasDerivAt_gaussian_translated_occurrence μ c xs
  have hZ : HasDerivAt (fun t : ℝ ↦ t * m a + t^2 * C a a / 2) (m a) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).mul_const (m a)).fun_add
      ((((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (C a a)).div_const 2)
    simpa using h
  have hR := hZ.exp.mul hShift
  have hEq := (hR.congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ integral_exp_occurrence_translate m hC a xs t))
  have h := hL.unique hEq
  have hRead :
      (∫ x, Call29.shiftLinear (fun i ↦ x i) c xs ∂μ) =
        ((Call17.chooseOne xs).map (fun p ↦ C a p.1 * gaussianOccurrenceMoment m C p.2)).sum := by
    simp_rw [Call29.shift_linear_chooseOne]
    have hSum := integral_occurrence_list_sum μ
      (fun p : ι × List ι ↦ fun x : EuclideanSpace ℝ ι ↦
        c p.1 * Call29.occurrenceProduct (fun i ↦ x i) p.2)
      (Call17.chooseOne xs)
      (fun p _ ↦ (gaussian_occurrence_integrable μ p.2).const_mul (c p.1))
    rw [hSum.2]
    simp only [integral_const_mul, c, gaussianOccurrenceMoment, μ,
      hC.isHermitian.isSymm.apply _ a]
  have hZero (x : EuclideanSpace ℝ ι) :
      (fun j ↦ x j + (0 : ℝ) * c j) = (fun j ↦ x j) := by
    funext j
    simp
  simp_rw [hZero] at h
  simpa only [zero_mul, zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_add, zero_div,
    Real.exp_zero, one_mul, gaussianOccurrenceMoment, Call29.occurrenceProduct, F, hRead, μ] using h

/-- The verified finite Wick engine computes the actual Gaussian moment. -/
theorem gaussian_occurrence_moment_eq_wick
    (m : EuclideanSpace ℝ ι) {C : Matrix ι ι ℝ} (hC : C.PosSemidef) (xs : List ι) :
    gaussianOccurrenceMoment m C xs = Call17.wickFuel (fun i ↦ m i) C xs.length xs := by
  symm
  apply Call17.wick_matches_moment _ _ (gaussianOccurrenceMoment m C)
  · simp [gaussianOccurrenceMoment, Call29.occurrenceProduct]
  · exact gaussian_occurrence_moment_recurrence m hC
  · exact le_rfl

end
end C173
