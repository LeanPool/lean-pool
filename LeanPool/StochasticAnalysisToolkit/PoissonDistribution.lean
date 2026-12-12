/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import TauCeti.Probability.Distributions.Poisson.SizeBias

/-!
# The Mecke identity for the Poisson distribution

The scalar Mecke identity for `N ~ Po(r)` has a Bochner-integral version for arbitrary real tests
`f` on `ℕ`. The integrals use Mathlib's convention that a nonintegrable function has integral
zero. Integrating the measure identity `TauCeti.Probability.withDensity_natCast_poissonMeasure`
gives this version, including rate zero.

## Main results

* `ProbabilityTheory.integral_mul_poissonMeasure`: the scalar Mecke identity for signed Bochner
  integrals.

## References

* J. Mecke, *Stationäre zufällige Maße auf lokalkompakten Abelschen Gruppen*,
  Z. Wahrscheinlichkeitstheorie verw. Gebiete 9 (1967) 36–58, §3, doi:10.1007/BF00535466.
* G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press (2017),
  Proposition 1.1 for nonnegative tests, doi:10.1017/9781316104477.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-- The scalar Mecke identity for Poisson laws using Bochner integrals, which take value zero
for nonintegrable functions. -/
theorem integral_mul_poissonMeasure (r : ℝ≥0) (f : ℕ → ℝ) :
    ∫ n, (n : ℝ) * f n ∂Po(r) = r * ∫ n, f (n + 1) ∂Po(r) := by
  calc
    ∫ n, (n : ℝ) * f n ∂Po(r) =
        ∫ n, f n ∂(Po(r)).withDensity (fun n : ℕ ↦ (n : ℝ≥0∞)) := by
      rw [integral_withDensity_eq_integral_toReal_smul (measurable_of_countable _)
        (Filter.Eventually.of_forall fun _ ↦ by simp)]
      simp only [ENNReal.toReal_natCast, smul_eq_mul]
    _ = r * ∫ n, f (n + 1) ∂Po(r) := by
      rw [TauCeti.Probability.withDensity_natCast_poissonMeasure, integral_smul_measure,
        integral_map_of_stronglyMeasurable (measurable_of_countable Nat.succ)
          (measurable_of_countable f).stronglyMeasurable]
      simp only [ENNReal.coe_toReal, smul_eq_mul, Nat.succ_eq_add_one]

end ProbabilityTheory
