/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Probability.Distributions.Poisson.Basic

/-!
# The Mecke identity for the Poisson distribution

For `N ~ Po(r)` and every real function `f` on `ℕ`, `E[N f(N)] = r E[f(N + 1)]` (the
Mecke, or Chen–Stein, identity). Both sides are Bochner integrals with respect to the discrete
measure `Po(r)`, and the identity holds with no integrability assumption, since the two series
are summable at the same time. The measure-level form, `n · Po(r) = r · (Po(r) ∘ succ⁻¹)`, is
Tau Ceti's `TauCeti.Probability.withDensity_natCast_poissonMeasure`.

## Main results

* `ProbabilityTheory.integral_mul_poissonMeasure`: `E[N f(N)] = r E[f(N + 1)]`.

## References

* J. Mecke, *Stationäre zufällige Maße auf lokalkompakten Abelschen Gruppen*,
  Z. Wahrscheinlichkeitstheorie verw. Gebiete 9 (1967) 36–58, doi:10.1007/BF00535466.
* G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press (2017),
  doi:10.1017/9781316104477.
-/

@[expose] public section

open MeasureTheory Real
open scoped NNReal Nat

namespace ProbabilityTheory

/-- On a sequence vanishing at `0`, the sum may start at `1`: no summability assumption is needed,
since the two sums are summable at the same time. -/
private lemma tsum_eq_tsum_succ_of_eq_zero {f : ℕ → ℝ} (h0 : f 0 = 0) :
    ∑' n, f n = ∑' n, f (n + 1) := by
  by_cases hf : Summable (fun n ↦ f (n + 1))
  · rw [tsum_eq_zero_add' hf, h0, zero_add]
  · rw [tsum_eq_zero_of_not_summable hf,
      tsum_eq_zero_of_not_summable (by rwa [← summable_nat_add_iff 1])]

/-- The **Mecke identity** (or Chen–Stein identity) for a Poisson variable:
`E[N f(N)] = r E[f(N + 1)]`. Both sides are defined as sums, and no integrability assumption is
needed. -/
theorem integral_mul_poissonMeasure (r : ℝ≥0) (f : ℕ → ℝ) :
    ∫ n, (n : ℝ) * f n ∂Po(r) = r * ∫ n, f (n + 1) ∂Po(r) := by
  rw [integral_poissonMeasure, integral_poissonMeasure, ← tsum_mul_left,
    tsum_eq_tsum_succ_of_eq_zero (by simp)]
  congr with n
  push_cast [smul_eq_mul, Nat.factorial_succ, pow_succ]
  field_simp

end ProbabilityTheory
