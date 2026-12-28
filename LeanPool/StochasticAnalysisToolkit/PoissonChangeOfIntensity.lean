/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.Probability.Distributions.Poisson.Basic

/-!
# Change of intensity for Poisson distributions

The Poisson distribution `Po(m)` has density `n ↦ exp (l - m) (m / l) ^ n` with respect to
`Po(l)` when `l ≠ 0`: this is the one-dimensional Girsanov theorem for Poisson measures. The
same holds coordinatewise for finite products of Poisson distributions, which describe the
counts of a Poisson point process on the cells of a finite partition.

## Main results

* `ProbabilityTheory.poissonLR`: the likelihood ratio `exp (l - m) (m / l) ^ n`, and
  `poissonLR_eq_exp`, its exponential form `exp (n log ρ - (ρ - 1) l)` with `ρ = m / l`.
* `ProbabilityTheory.poissonMeasure_eq_withDensity`, `rnDeriv_poissonMeasure`,
  `integral_mul_poissonLR`: `Po(m) = poissonLR l m · Po(l)`, as measures, as a Radon–Nikodym
  derivative and for expectations (the latter with no integrability assumption).
* `ProbabilityTheory.pi_poissonMeasure_eq_withDensity`, `integral_pi_poissonMeasure_eq`: the
  same for finite products of Poisson distributions.
* `ProbabilityTheory.map_pi_poissonMeasure_piCongrLeft`: relabelling the coordinates of a product
  of Poisson distributions.

## References

* G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press (2017),
  doi:10.1017/9781316104477.
-/

@[expose] public section

open MeasureTheory Real Finset
open scoped NNReal Nat ENNReal

namespace ProbabilityTheory

/-! ### Change of intensity -/

/-- The likelihood ratio `dPo(m)/dPo(l) (n) = exp (l - m) (m / l) ^ n` between two Poisson
distributions. -/
noncomputable def poissonLR (l m : ℝ≥0) (n : ℕ) : ℝ := exp (l - m) * ((m : ℝ) / l) ^ n

lemma poissonLR_nonneg (l m : ℝ≥0) (n : ℕ) : 0 ≤ poissonLR l m n := by
  unfold poissonLR; positivity

/-- The likelihood ratio is `exp (n log ρ - (ρ - 1) l)` with `ρ = m / l`: the one-dimensional
form of the Girsanov density for Poisson measures. -/
lemma poissonLR_eq_exp {l m : ℝ≥0} (hl : 0 < l) (hm : 0 < m) (n : ℕ) :
    poissonLR l m n = exp (n * log ((m : ℝ) / l) - ((m : ℝ) / l - 1) * l) := by
  have hl' : (l : ℝ) ≠ 0 := by positivity
  rw [show ((m : ℝ) / l - 1) * l = m - l by field_simp, exp_sub, exp_natCast_mul,
    exp_log (by positivity), poissonLR, ← neg_sub, exp_neg]
  ring

/-- Pointwise form of the change of intensity. -/
lemma poissonWeight_mul_poissonLR {l : ℝ≥0} (hl : l ≠ 0) (m : ℝ≥0) (n : ℕ) :
    exp (-l) * (l : ℝ) ^ n / n ! * poissonLR l m n = exp (-m) * (m : ℝ) ^ n / n ! := by
  have hl' : (l : ℝ) ≠ 0 := by exact_mod_cast hl
  rw [poissonLR, div_pow, show exp (-(m : ℝ)) = exp (-l) * exp (l - m) by rw [← exp_add]; ring_nf]
  field_simp

/-- **Radon–Nikodym derivative between Poisson distributions** (one-dimensional Girsanov
theorem): `Po(m) = exp (l - m) (m / l) ^ n · Po(l)` when `l ≠ 0`. -/
theorem poissonMeasure_eq_withDensity {l : ℝ≥0} (hl : l ≠ 0) (m : ℝ≥0) :
    Po(m) = Po(l).withDensity (fun n ↦ ENNReal.ofReal (poissonLR l m n)) := by
  refine Measure.ext_of_singleton fun n ↦ ?_
  rw [withDensity_apply _ (measurableSet_singleton n), Measure.restrict_singleton,
    lintegral_smul_measure, lintegral_dirac, poissonMeasure_singleton, poissonMeasure_singleton,
    smul_eq_mul, ← ENNReal.ofReal_mul (by positivity), poissonWeight_mul_poissonLR hl]

/-- **Change of intensity** for expectations: `E_l[f(N) dPo(m)/dPo(l)(N)] = E_m[f(N)]`, for every
real function `f` (both sides are defined as sums; no integrability assumption is needed). -/
theorem integral_mul_poissonLR {l : ℝ≥0} (hl : l ≠ 0) (m : ℝ≥0) (f : ℕ → ℝ) :
    ∫ n, f n * poissonLR l m n ∂Po(l) = ∫ n, f n ∂Po(m) := by
  rw [integral_poissonMeasure, integral_poissonMeasure]
  congr with n
  rw [smul_eq_mul, smul_eq_mul, ← poissonWeight_mul_poissonLR hl m n]
  ring

/-- The Radon–Nikodym derivative `dPo(m)/dPo(l)` is the likelihood ratio `poissonLR l m`. -/
theorem rnDeriv_poissonMeasure {l : ℝ≥0} (hl : l ≠ 0) (m : ℝ≥0) :
    Po(m).rnDeriv Po(l) =ᵐ[Po(l)] fun n ↦ ENNReal.ofReal (poissonLR l m n) := by
  rw [poissonMeasure_eq_withDensity hl m]
  exact Measure.rnDeriv_withDensity _ (by fun_prop)

/-! ### Finite products of Poisson distributions -/

section Pi

variable {ι : Type*} [Fintype ι]

/-- **Change of intensity on a finite partition**: the product of Poisson distributions with
intensities `m i` has density `∏ i, exp (l i - m i) (m i / l i) ^ (n i)` with respect to the
product with intensities `l i ≠ 0`. -/
theorem pi_poissonMeasure_eq_withDensity {l : ι → ℝ≥0} (hl : ∀ i, l i ≠ 0) (m : ι → ℝ≥0) :
    Measure.pi (fun i ↦ Po(m i)) = (Measure.pi (fun i ↦ Po(l i))).withDensity
      (fun n ↦ ENNReal.ofReal (∏ i, poissonLR (l i) (m i) (n i))) := by
  refine Measure.ext_of_singleton fun n ↦ ?_
  rw [withDensity_apply _ (measurableSet_singleton n), Measure.restrict_singleton,
    lintegral_smul_measure, lintegral_dirac, Measure.pi_singleton, Measure.pi_singleton,
    smul_eq_mul, ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ poissonLR_nonneg _ _ _),
    ← prod_mul_distrib]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [poissonMeasure_singleton, poissonMeasure_singleton,
    ← ENNReal.ofReal_mul (by positivity), poissonWeight_mul_poissonLR (hl i)]

/-- **Change of intensity on a finite partition**, expectation form. -/
theorem integral_pi_poissonMeasure_eq {l : ι → ℝ≥0} (hl : ∀ i, l i ≠ 0) (m : ι → ℝ≥0)
    (F : (ι → ℕ) → ℝ) :
    ∫ n, F n * ∏ i, poissonLR (l i) (m i) (n i) ∂(Measure.pi fun i ↦ Po(l i)) =
      ∫ n, F n ∂(Measure.pi fun i ↦ Po(m i)) := by
  rw [pi_poissonMeasure_eq_withDensity hl m,
    integral_withDensity_eq_integral_toReal_smul .of_discrete
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  congr with n
  rw [ENNReal.toReal_ofReal (prod_nonneg fun i _ ↦ poissonLR_nonneg _ _ _), smul_eq_mul, mul_comm]

/-- Relabelling the cells of a product of Poisson distributions by a bijection `e` gives the
product of the relabelled Poisson distributions. -/
theorem map_pi_poissonMeasure_piCongrLeft (r : ι → ℝ≥0) (e : ι ≃ ι) :
    (Measure.pi fun i ↦ Po(r (e i))).map (fun n u ↦ n (e.symm u)) =
      Measure.pi fun i ↦ Po(r i) := by
  convert Measure.pi_map_piCongrLeft (β := fun _ ↦ ℕ) e (fun i ↦ Po(r i)) using 2
  ext n u
  simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]

end Pi

end ProbabilityTheory
