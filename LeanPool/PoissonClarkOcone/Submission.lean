/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.PoissonClarkOcone.ItoIsometry
public import LeanPool.PoissonClarkOcone.Representation
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

open MeasureTheory Set
open scoped ENNReal

public theorem problem_ae_eq_integral_add_poissonKabanovInt :
    ∀ {Y : Type*} [MeasurableSpace Y] {μ_t : Measure ℝ} {μ_y : Measure Y}
      [SigmaFinite μ_t] [SigmaFinite μ_y] [NullSingletonClass μ_t] {S C : ℝ},
      0 ≤ S → μ_t (Ioc 0 S) < ∞ →
      ∀ {F : Measure (ℝ × Y) → ℝ}, Measurable F →
      (∀ μ, F (μ.restrict (Ioc 0 S ×ˢ univ)) = F μ) →
      Integrable F (μ_t.prod μ_y).poissonLaw →
      ∀ {U : (ℝ × Y) × Measure (ℝ × Y) → ℝ}, IsPredictableConfigIntegrand U →
      (∀ p μ, |U (p, μ)| ≤ C) →
      (∀ p μ, p.1 ∉ Ioc 0 S → U (p, μ) = 0) →
      Integrable U ((μ_t.prod μ_y).prod (μ_t.prod μ_y).poissonLaw) →
      (∀ᵐ p ∂((μ_t.prod μ_y).restrict (Ioc 0 S ×ˢ (univ : Set Y))),
        Integrable (addOneDiff F p) (μ_t.prod μ_y).poissonLaw ∧
        (μ_t.prod μ_y).poissonLaw[addOneDiff F p | productLeftHistory Y p.1]
          =ᵐ[(μ_t.prod μ_y).poissonLaw] fun μ ↦ U (p, μ)) →
      F =ᵐ[(μ_t.prod μ_y).poissonLaw]
        fun μ ↦ (∫ ν, F ν ∂(μ_t.prod μ_y).poissonLaw) +
          poissonKabanovInt (μ_t.prod μ_y) U μ :=
  _root_.TauCeti.Probability.ae_eq_integral_add_poissonKabanovInt

public theorem problem_ae_eq_zero_of_condExp_addOneDiff_eq_zero :
    ∀ {Y : Type*} [MeasurableSpace Y] {μ_t : Measure ℝ} {μ_y : Measure Y}
      [SigmaFinite μ_t] [SigmaFinite μ_y] [NullSingletonClass μ_t] {S : ℝ},
      0 ≤ S → μ_t (Ioc 0 S) < ∞ →
      ∀ {F : Measure (ℝ × Y) → ℝ}, Measurable F →
      (∀ μ, F (μ.restrict (Ioc 0 S ×ˢ univ)) = F μ) →
      Integrable F (μ_t.prod μ_y).poissonLaw →
      ∫ μ, F μ ∂(μ_t.prod μ_y).poissonLaw = 0 →
      (∀ᵐ p ∂((μ_t.prod μ_y).restrict (Ioc 0 S ×ˢ (univ : Set Y))),
        Integrable (addOneDiff F p) (μ_t.prod μ_y).poissonLaw ∧
        (μ_t.prod μ_y).poissonLaw[addOneDiff F p | productLeftHistory Y p.1]
          =ᵐ[(μ_t.prod μ_y).poissonLaw] 0) →
      F =ᵐ[(μ_t.prod μ_y).poissonLaw] 0 :=
  _root_.TauCeti.Probability.ae_eq_zero_of_condExp_addOneDiff_eq_zero

public theorem problem_integral_sq_poissonKabanovInt_of_predictable :
    ∀ {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] {P : Measure Ω}
      {N : Ω → Measure (ℝ × Y)} {Λ : Measure (ℝ × Y)} [SigmaFinite Λ],
      TauCeti.Probability.IsPoissonRandomMeasure P N Λ →
      ∀ {U : (ℝ × Y) × Measure (ℝ × Y) → ℝ}, IsPredictableConfigIntegrand U →
      Integrable (fun q : (ℝ × Y) × Ω ↦ U (q.1, N q.2)) (Λ.prod P) →
      MemLp (fun q : (ℝ × Y) × Ω ↦ U (q.1, N q.2)) 2 (Λ.prod P) →
      ∫ ω, (poissonKabanovInt Λ U (N ω)) ^ 2 ∂P =
        ∫ q : (ℝ × Y) × Ω, U (q.1, N q.2) ^ 2 ∂(Λ.prod P) :=
  _root_.TauCeti.Probability.IsPoissonRandomMeasure.integral_sq_poissonKabanovInt_of_predictable

public theorem problem_exists_clarkOcone_atomic_time_counterexample :
    let μ_t : Measure ℝ := Measure.dirac 1
    let μ_y : Measure Unit := Measure.dirac ()
    let Λ : Measure (ℝ × Unit) := μ_t.prod μ_y
    let P₀ : Measure (Measure (ℝ × Unit)) := Λ.poissonLaw
    μ_t (Ioc 0 1) < ∞ ∧
    ∃ F : Measure (ℝ × Unit) → ℝ,
      Measurable F ∧
      (∀ μ, F (μ.restrict (Ioc 0 1 ×ˢ univ)) = F μ) ∧
      Integrable F P₀ ∧
      ∫ μ, F μ ∂P₀ = 0 ∧
      (∀ᵐ p ∂(Λ.restrict (Ioc 0 1 ×ˢ univ)),
        Integrable (addOneDiff F p) P₀ ∧
        P₀[addOneDiff F p | productLeftHistory Unit p.1] =ᵐ[P₀] 0) ∧
      ∫ μ, (F μ) ^ 2 ∂P₀ = 2 ∧
      ENNReal.ofReal (Real.exp (-1)) ≤ P₀ {μ | F μ ≠ 0} ∧
      ¬ (F =ᵐ[P₀] 0) :=
  _root_.TauCeti.Probability.exists_clarkOcone_atomic_time_counterexample
