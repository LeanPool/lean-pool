/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

/- Modified by Lean Pool contributors when importing this project. -/

/- Ported from PaperLib, release v4.36.0.
https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Probability/HypoellipticDiffusion/GaussianSteinFisher.lean
-/

public import LeanPool.GaussianFourthMoment.ObservableGrowth
public import Mathlib.Probability.Distributions.Gaussian.Real

import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Basic

/-!
# Products of centered Gaussian measures and integration by parts

This file defines the product of centered Gaussian measures of common variance `T` on `ι → ℝ` and
proves integrability of functions of polynomial growth and the Gaussian integration by parts
formula.

## Main declarations

* `ProbabilityTheory.gaussianRefMeasure`: the product measure.
* `ProbabilityTheory.integrable_gaussianRefMeasure_of_aestronglyMeasurable_of_hasPolynomialGrowth`,
  `ProbabilityTheory.integrable_gaussianRefMeasure_of_hasPolynomialGrowth`: integrability of
  functions of polynomial growth.
* `ProbabilityTheory.integral_eval_mul_eq_mul_integral_coordPartial_gaussianRefMeasure`: the
  integral of `x i * F x` is `T` times the integral of the `i`-th partial derivative of `F`.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff NNReal ENNReal

namespace ProbabilityTheory

section GaussianReferenceMeasure

/-- Homogeneous zero-mean Gaussian product reference measure $\nu_T = \bigotimes_{i \in \iota}
\mathcal{N}(0, T)$ on $\iota \to \mathbb{R}$. -/
noncomputable def gaussianRefMeasure (ι : Type*) [Fintype ι] (T : ℝ≥0) : Measure (ι → ℝ) :=
  Measure.pi fun _ : ι ↦ gaussianReal 0 T

/-- Definitional equation for `ProbabilityTheory.gaussianRefMeasure` as a product measure. -/
@[grind =] lemma gaussianRefMeasure_def (ι : Type*) [Fintype ι] (T : ℝ≥0) :
    gaussianRefMeasure ι T = Measure.pi fun _ : ι ↦ gaussianReal 0 T := rfl

/-- The homogeneous Gaussian product measure $\nu_T$ is a probability measure on $\iota \to
\mathbb{R}$. -/
instance instIsProbabilityMeasureGaussianRefMeasure (ι : Type*) [Fintype ι] (T : ℝ≥0) :
    IsProbabilityMeasure (gaussianRefMeasure ι T) := by
  rw [gaussianRefMeasure_def]; infer_instance

/-- Every a.e.-strongly measurable polynomial-growth function on $\iota \to \mathbb{R}$ is
integrable with respect to `ProbabilityTheory.gaussianRefMeasure`. -/
theorem integrable_gaussianRefMeasure_of_aestronglyMeasurable_of_hasPolynomialGrowth
    {ι : Type*} [Fintype ι] (T : ℝ≥0) {F : (ι → ℝ) → ℝ}
    (hF_meas : AEStronglyMeasurable F (gaussianRefMeasure ι T))
    (hF_poly : HasPolynomialGrowth F) : Integrable F (gaussianRefMeasure ι T) := by
  rw [hasPolynomialGrowth_iff] at hF_poly
  obtain ⟨C, k, _, hb⟩ := hF_poly
  let μ := gaussianRefMeasure ι T
  have hcoord : ∀ i : ι, MemLp (fun x : ι → ℝ ↦ x i) k μ := fun i ↦
    (memLp_id_gaussianReal' (μ := 0) (v := T) k (ENNReal.natCast_ne_top k)).comp_measurePreserving
      (measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 T) i)
  have hsum := memLp_finsetSum Finset.univ fun i _ ↦ (hcoord i).norm
  have hpow : Integrable (fun x : ι → ℝ ↦ ‖x‖ ^ k) μ := by
    refine hsum.integrable_norm_pow'.mono' (continuous_norm.pow k).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg x) k),
      Real.norm_of_nonneg (Finset.sum_nonneg fun i _ ↦ norm_nonneg (x i))]
    exact pow_le_pow_left₀ (norm_nonneg x) ((pi_norm_le_iff_of_nonneg
      (Finset.sum_nonneg fun i _ ↦ norm_nonneg (x i))).mpr fun i ↦
        Finset.single_le_sum (fun j _ ↦ norm_nonneg (x j)) (Finset.mem_univ i)) k
  exact (((integrable_const (1 : ℝ)).add hpow).const_mul C).mono' hF_meas (ae_of_all _ hb)

/-- Every continuous polynomial-growth observable on $\iota \to \mathbb{R}$ is integrable with
respect to `ProbabilityTheory.gaussianRefMeasure`. -/
theorem integrable_gaussianRefMeasure_of_hasPolynomialGrowth {ι : Type*} [Fintype ι]
    (T : ℝ≥0) {F : (ι → ℝ) → ℝ} (hF_cont : Continuous F) (hF_poly : HasPolynomialGrowth F) :
    Integrable F (gaussianRefMeasure ι T) :=
  integrable_gaussianRefMeasure_of_aestronglyMeasurable_of_hasPolynomialGrowth T
    hF_cont.aestronglyMeasurable hF_poly

end GaussianReferenceMeasure

section GaussianIntegrationByParts

private lemma integral_eval_mul_eq_mul_integral_coordPartial_fin {m : ℕ} (i : Fin m) (T : ℝ≥0)
    {F : (Fin m → ℝ) → ℝ}
    (hF_diff : ∀ x : Fin m → ℝ, Differentiable ℝ (fun t : ℝ ↦ F (Function.update x i t)))
    (hi1 : Integrable (coordPartial i F) (gaussianRefMeasure (Fin m) T))
    (hi2 : Integrable (fun x : Fin m → ℝ ↦ x i * F x) (gaussianRefMeasure (Fin m) T)) :
    ∫ x, x i * F x ∂(gaussianRefMeasure (Fin m) T) =
      (T : ℝ) * ∫ x, coordPartial i F x ∂(gaussianRefMeasure (Fin m) T) := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ n =>
    rw [gaussianRefMeasure_def] at hi1 hi2 ⊢; let μ := fun _ : Fin (n + 1) ↦ gaussianReal 0 T
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i).symm
    have hmp : MeasurePreserving e
        ((gaussianReal 0 T).prod (Measure.pi fun _ : Fin n ↦ gaussianReal 0 T)) (Measure.pi μ) :=
      (measurePreserving_piFinSuccAbove μ i).symm
    have he_upd : ∀ (t : ℝ) (z : Fin n → ℝ) (s : ℝ),
        Function.update (e (t, z)) i s = e (s, z) := fun t z s ↦ by
      ext j; simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
      by_cases hj : j = i
      · subst hj; simp
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj; simp [Fin.succAbove_ne]
    have he_i : ∀ (t : ℝ) (z : Fin n → ℝ), e (t, z) i = t := fun t z ↦ by
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    rw [← hmp.integral_comp', ← hmp.integral_comp']
    have hp1 : Integrable (fun p ↦ coordPartial i F (e p)) _ :=
      (hmp.integrable_comp_emb e.measurableEmbedding).mpr hi1
    have hp2 : Integrable (fun p ↦ e p i * F (e p)) _ :=
      (hmp.integrable_comp_emb e.measurableEmbedding).mpr hi2
    rw [integral_prod_symm _ hp2, integral_prod_symm _ hp1, ← integral_const_mul]
    refine integral_congr_ae ?_; filter_upwards [hp1.prod_left_ae, hp2.prod_left_ae] with z hz1 hz2
    have hcp : ∀ t : ℝ, coordPartial i F (e (t, z)) = deriv (fun s ↦ F (e (s, z))) t := fun t ↦ by
      simp only [coordPartial_eq_deriv_update, he_i]; congr 1; ext s; rw [he_upd]
    simp_rw [hcp, he_i] at hz1 hz2 ⊢
    have hdiff : Differentiable ℝ (fun s ↦ F (e (s, z))) := by
      rw [show (fun s ↦ F (e (s, z))) = fun s ↦ F (Function.update (e (0, z)) i s) from
        funext fun _ ↦ by rw [he_upd]]
      exact hF_diff (e (0, z))
    simpa only [sub_zero] using
      TauCeti.Probability.integral_sub_mul_eq_mul_integral_deriv_gaussianReal 0 T
        (fun s ↦ F (e (s, z))) hdiff (by simpa only [sub_zero] using hz2) hz1

private lemma coordPartial_piCongrLeft {ι ι' : Type*} [DecidableEq ι] [DecidableEq ι']
    (e : ι' ≃ ι) (i' : ι') (F : (ι → ℝ) → ℝ) (y : ι' → ℝ) :
    coordPartial i' (fun z : ι' → ℝ ↦ F (e.piCongrLeft (fun _ ↦ ℝ) z)) y =
      coordPartial (e i') F (e.piCongrLeft (fun _ ↦ ℝ) y) := by
  simp only [coordPartial_eq_deriv_update]
  have h1 : e.piCongrLeft (fun _ ↦ ℝ) y (e i') = y i' := by simp
  rw [h1]; congr 1; ext t; congr 1; ext j
  obtain ⟨k, rfl⟩ := e.surjective j
  by_cases hk : k = i'
  · subst hk; simp
  · simp [hk, e.injective.ne hk]

/-- Coordinate Gaussian Stein integration-by-parts identity $\int x_i F(x) \, d\nu_T(x) = T \int
\partial_i F(x) \, d\nu_T(x)$ on $\iota \to \mathbb{R}$, valid for every variance $T \in
\mathbb{R}_{\ge 0}$ (including $T = 0$). -/
theorem integral_eval_mul_eq_mul_integral_coordPartial_gaussianRefMeasure
    {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) (T : ℝ≥0) {F : (ι → ℝ) → ℝ}
    (hF_diff : ∀ x : ι → ℝ, Differentiable ℝ (fun t : ℝ ↦ F (Function.update x i t)))
    (hi1 : Integrable (coordPartial i F) (gaussianRefMeasure ι T))
    (hi2 : Integrable (fun x : ι → ℝ ↦ x i * F x) (gaussianRefMeasure ι T)) :
    ∫ x, x i * F x ∂(gaussianRefMeasure ι T) =
      (T : ℝ) * ∫ x, coordPartial i F x ∂(gaussianRefMeasure ι T) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let em := MeasurableEquiv.piCongrLeft (fun _ : ι ↦ ℝ) e
  have hmp : MeasurePreserving em (gaussianRefMeasure (Fin (Fintype.card ι)) T)
      (gaussianRefMeasure ι T) := measurePreserving_piCongrLeft (fun _ : ι ↦ gaussianReal 0 T) e
  let i' : Fin (Fintype.card ι) := e.symm i; have hei' : e i' = i := e.apply_symm_apply i
  rw [← hmp.integral_comp', ← hmp.integral_comp']
  have hem_coe : ∀ y, em y = e.piCongrLeft (fun _ ↦ ℝ) y := fun _ ↦ rfl
  have hcp_eq : (fun y ↦ coordPartial i F (em y)) = coordPartial i' (fun y ↦ F (em y)) :=
    funext fun y ↦ by simp only [hem_coe, ← hei']; exact (coordPartial_piCongrLeft e i' F y).symm
  have hmul_eq : (fun y ↦ em y i * F (em y)) = fun y ↦ y i' * F (em y) :=
    funext fun y ↦ by simp [hem_coe, ← hei']
  have hf1 : Integrable (coordPartial i' (fun y ↦ F (em y)))
      (gaussianRefMeasure (Fin (Fintype.card ι)) T) := by
    rw [← hcp_eq]; exact (hmp.integrable_comp_emb em.measurableEmbedding).mpr hi1
  have hf2 : Integrable (fun y ↦ y i' * F (em y))
      (gaussianRefMeasure (Fin (Fintype.card ι)) T) := by
    rw [← hmul_eq]; exact (hmp.integrable_comp_emb em.measurableEmbedding).mpr hi2
  have hdiff' : ∀ y : Fin (Fintype.card ι) → ℝ,
      Differentiable ℝ (fun t : ℝ ↦ F (em (Function.update y i' t))) := fun y ↦ by
    have hfun : (fun t : ℝ ↦ F (em (Function.update y i' t))) =
        fun t : ℝ ↦ F (Function.update (em y) i t) := funext fun t ↦ congrArg F <| funext fun j ↦ by
      obtain ⟨k, rfl⟩ := e.surjective j
      by_cases hk : k = i'
      · subst hk; simp [hem_coe, ← hei']
      · simp [hem_coe, hk, ← hei', e.injective.ne hk]
    rw [hfun]; exact hF_diff (em y)
  simp_rw [hcp_eq, hmul_eq]
  exact integral_eval_mul_eq_mul_integral_coordPartial_fin i' T hdiff' hf1 hf2

end GaussianIntegrationByParts

end ProbabilityTheory
