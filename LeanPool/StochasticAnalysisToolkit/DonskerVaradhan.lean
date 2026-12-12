/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.Tilted
public import TauCeti.InformationTheory.KullbackLeibler.Variational
import Mathlib.Tactic.Linarith

/-!
# The Gibbs variational principle (Donsker–Varadhan formula for `log ∫ exp f`)

For a probability measure `ρ` and a function `f` with `exp f` and `exp f · f` integrable,
`log ∫ exp f dρ` is the greatest value of `∫ f dμ - KL(μ ‖ ρ)` over the probability measures
`μ ≪ ρ` with finite relative entropy against which `f` is integrable, and the maximum is attained
at the tilted measure `ρ.tilted f`, of density `exp f / ∫ exp f dρ`.

Mathlib's `MeasureTheory.integral_llr_tilted_right` identifies the difference between this
objective and the log normalizer as the negative relative entropy against the tilted measure.
Nonnegativity bounds the objective, and self-divergence gives equality at the tilt.
The `IsGreatest` statement optimizes over the measure for a fixed potential, dual to Tau Ceti's
`TauCeti.klDiv_eq_iSup_integral_sub_log_integral_exp`, which optimizes over potentials.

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

private lemma integrable_llr_tilted_self
    (hfρ : Integrable (fun x ↦ exp (f x)) ρ) (hf : Integrable f (ρ.tilted f)) :
    Integrable (llr (ρ.tilted f) ρ) (ρ.tilted f) := by
  unfold llr
  rw [integrable_congr ((tilted_absolutelyContinuous ρ f).ae_eq
    (log_rnDeriv_tilted_left_self hfρ))]
  exact hf.sub (integrable_const _)

private lemma toReal_klDiv_tilted_right (hμρ : μ ≪ ρ) (hfμ : Integrable f μ)
    (hfρ : Integrable (fun x ↦ exp (f x)) ρ) (h_int : Integrable (llr μ ρ) μ) :
    (klDiv μ (ρ.tilted f)).toReal =
      (klDiv μ ρ).toReal - ∫ x, f x ∂μ + log (∫ x, exp (f x) ∂ρ) := by
  have := isProbabilityMeasure_tilted hfρ
  rw [toReal_klDiv_of_measure_eq (hμρ.trans (absolutelyContinuous_tilted hfρ)) (by simp),
    toReal_klDiv_of_measure_eq hμρ (by simp)]
  exact integral_llr_tilted_right hμρ hfμ hfρ h_int

/-- The tilted measure `ρ.tilted f`, of density `exp f / ∫ exp f dρ`, attains equality in the
Donsker-Varadhan inequality. -/
theorem integral_sub_toReal_klDiv_tilted (hfρ : Integrable (fun x ↦ exp (f x)) ρ)
    (hf : Integrable (fun x ↦ exp (f x) * f x) ρ) :
    ∫ x, f x ∂(ρ.tilted f) - (klDiv (ρ.tilted f) ρ).toReal = log (∫ x, exp (f x) ∂ρ) := by
  have := isProbabilityMeasure_tilted hfρ
  have hfT := (integrable_tilted_iff hfρ f).2 hf
  have hgap := toReal_klDiv_tilted_right (tilted_absolutelyContinuous ρ f) hfT hfρ
    (integrable_llr_tilted_self hfρ hfT)
  rw [klDiv_self, ENNReal.toReal_zero] at hgap
  linarith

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
  refine ⟨⟨ρ.tilted f, this, tilted_absolutelyContinuous ρ f, hfT,
    integrable_llr_tilted_self hfρ hfT, (integral_sub_toReal_klDiv_tilted hfρ hf).symm⟩, ?_⟩
  rintro r ⟨μ, hμ, hμρ, hfμ, h_int, rfl⟩
  linarith [toReal_klDiv_tilted_right hμρ hfμ hfρ h_int,
    ENNReal.toReal_nonneg (a := klDiv μ (ρ.tilted f))]

end InformationTheory
