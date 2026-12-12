/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.Tilted
public import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# The Gibbs variational principle (Donsker–Varadhan formula for `log ∫ exp f`)

For a probability measure `ρ` and a function `f` with `exp f` and `exp f · f` integrable,
`log ∫ exp f dρ` is the greatest value of `∫ f dμ - KL(μ ‖ ρ)` over the probability measures
`μ ≪ ρ` with finite relative entropy against which `f` is integrable, and the maximum is attained
at the tilted measure `ρ.tilted f`, of density `exp f / ∫ exp f dρ`.

The inequality `∫ f dμ - KL(μ ‖ ρ) ≤ log ∫ exp f dρ` is Tau Ceti's Donsker–Varadhan lower bound
`TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv`; this file adds the equality case and
the resulting `IsGreatest` statement, dual to Tau Ceti's
`TauCeti.klDiv_eq_iSup_integral_sub_log_integral_exp`.

## Main results

* `InformationTheory.integral_sub_toReal_klDiv_tilted`: the tilted measure attains
  `∫ f d(ρ.tilted f) - KL(ρ.tilted f ‖ ρ) = log ∫ exp f dρ`.
* `InformationTheory.isGreatest_integral_sub_toReal_klDiv`: the variational formula
  `log ∫ exp f dρ = max_μ (∫ f dμ - KL(μ ‖ ρ))`.

## References

* M. D. Donsker and S. R. S. Varadhan, *Asymptotic evaluation of certain Markov process
  expectations for large time, I*, Comm. Pure Appl. Math. 28 (1975) 1–47,
  doi:10.1002/cpa.3160280102.
-/

@[expose] public section

open MeasureTheory Real

namespace InformationTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
variable {μ ρ : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ] {f : Ω → ℝ}

/-- The tilted measure `ρ.tilted f`, of density `exp f / ∫ exp f dρ`, attains equality in the
Donsker-Varadhan inequality. -/
theorem integral_sub_toReal_klDiv_tilted (hfρ : Integrable (fun x ↦ exp (f x)) ρ)
    (hf : Integrable (fun x ↦ exp (f x) * f x) ρ) :
    ∫ x, f x ∂(ρ.tilted f) - (klDiv (ρ.tilted f) ρ).toReal = log (∫ x, exp (f x) ∂ρ) := by
  have := isProbabilityMeasure_tilted hfρ
  have hllr : llr (ρ.tilted f) ρ =ᵐ[ρ] fun x ↦ f x - log (∫ x, exp (f x) ∂ρ) :=
    log_rnDeriv_tilted_left_self hfρ
  rw [toReal_klDiv_of_measure_eq (tilted_absolutelyContinuous ρ f) (by simp),
    integral_congr_ae ((tilted_absolutelyContinuous ρ f).ae_eq hllr),
    integral_sub ((integrable_tilted_iff hfρ f).2 hf) (integrable_const _)]
  simp

/-- **Donsker–Varadhan variational formula** (Gibbs variational principle):
`log ∫ exp f dρ` is the greatest value of `∫ f dμ - KL(μ ‖ ρ)` over probability measures
`μ ≪ ρ` for which `f` and the log-likelihood ratio are `μ`-integrable. -/
theorem isGreatest_integral_sub_toReal_klDiv (hfρ : Integrable (fun x ↦ exp (f x)) ρ)
    (hf : Integrable (fun x ↦ exp (f x) * f x) ρ) :
    IsGreatest {r | ∃ μ : Measure Ω, IsProbabilityMeasure μ ∧ μ ≪ ρ ∧ Integrable f μ ∧
      Integrable (llr μ ρ) μ ∧ r = ∫ x, f x ∂μ - (klDiv μ ρ).toReal}
      (log (∫ x, exp (f x) ∂ρ)) := by
  have := isProbabilityMeasure_tilted hfρ
  have hfT := (integrable_tilted_iff hfρ f).2 hf
  refine ⟨⟨ρ.tilted f, this, tilted_absolutelyContinuous ρ f, hfT, (integrable_congr
    ((tilted_absolutelyContinuous ρ f).ae_eq (log_rnDeriv_tilted_left_self hfρ))).2
    (hfT.sub (integrable_const _)), (integral_sub_toReal_klDiv_tilted hfρ hf).symm⟩, ?_⟩
  rintro r ⟨μ, hμ, hμρ, hfμ, h_int, rfl⟩
  linarith [(ENNReal.ofReal_le_iff_le_toReal (klDiv_ne_top hμρ h_int)).1
    (TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv hfμ hfρ)]

end InformationTheory
