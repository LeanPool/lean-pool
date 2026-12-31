/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.StochasticAnalysisToolkit.PoissonChangeOfIntensity
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Relative entropy between Poisson distributions

The log-likelihood ratio of `Po(a)` with respect to `Po(b)` is `n ↦ (b - a) + n log (a / b)`,
and integrating it against `Po(a)` gives `KL(Po(a) ‖ Po(b)) = a log (a / b) - a + b`.

## Main results

* `InformationTheory.llr_poissonMeasure`: the log-likelihood ratio of two Poisson distributions.
* `InformationTheory.klDiv_poissonMeasure`: `KL(Po(a) ‖ Po(b)) = a log (a / b) - a + b` for
  `a, b > 0`.
-/

@[expose] public section

open MeasureTheory Real ProbabilityTheory
open scoped ENNReal NNReal

namespace InformationTheory

private lemma integrable_natCast_poissonMeasure (r : ℝ≥0) :
    Integrable (fun n : ℕ ↦ (n : ℝ)) (poissonMeasure r) := by
  simpa only [Real.rpow_one] using
    TauCeti.Probability.integrable_natCast_rpow_poissonMeasure r 1

/-- The log-likelihood ratio of `Po(a)` with respect to `Po(b)`. -/
theorem llr_poissonMeasure {a b : ℝ≥0} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    llr (poissonMeasure a) (poissonMeasure b) n = (b - a : ℝ) + n * log ((a : ℝ) / b) := by
  have h := rnDeriv_poissonMeasure hb.ne' a
  rw [Filter.EventuallyEq, ae_iff_of_countable] at h
  simp only [llr_def]
  rw [h n (by rw [poissonMeasure_singleton]; exact (ENNReal.ofReal_pos.2 (by positivity)).ne'),
    ENNReal.toReal_ofReal (poissonLR_nonneg _ _ _), poissonLR,
    log_mul (by positivity) (by positivity), log_exp, log_pow]

/-- **Relative entropy of Poisson distributions**:
`KL(Po(a) ‖ Po(b)) = a log (a / b) - a + b` for `a, b > 0`. -/
theorem klDiv_poissonMeasure {a b : ℝ≥0} (ha : 0 < a) (hb : 0 < b) :
    klDiv (poissonMeasure a) (poissonMeasure b) =
      ENNReal.ofReal (a * log ((a : ℝ) / b) - a + b) := by
  have hllr : llr (poissonMeasure a) (poissonMeasure b) =
      fun n : ℕ ↦ (b - a : ℝ) + log ((a : ℝ) / b) * n := by
    ext n
    rw [llr_poissonMeasure ha hb, mul_comm]
  have hint : Integrable (llr (poissonMeasure a) (poissonMeasure b)) (poissonMeasure a) := by
    rw [hllr]
    exact (integrable_const _).add ((integrable_natCast_poissonMeasure a).const_mul _)
  rw [klDiv_of_ac_of_integrable ((poissonMeasure_eq_withDensity hb.ne' a).symm ▸
    withDensity_absolutelyContinuous _ _) hint]
  congr 1
  rw [hllr, integral_add (integrable_const _)
    ((integrable_natCast_poissonMeasure a).const_mul _), integral_const_mul,
    TauCeti.Probability.integral_natCast_poissonMeasure]
  simp
  ring

end InformationTheory
