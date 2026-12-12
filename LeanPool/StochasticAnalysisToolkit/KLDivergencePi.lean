/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.StochasticAnalysisToolkit.KLDivergenceInvertible
public import LeanPool.StochasticAnalysisToolkit.PoissonRelativeEntropy
public import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Relative entropy of finite products, and of products of Poisson laws

For probability measures, relative entropy is additive over finite products:
`KL(⊗ᵢ μᵢ ‖ ⊗ᵢ νᵢ) = ∑ᵢ KL(μᵢ ‖ νᵢ)`. For Poisson laws this gives
`KL(⊗ᵢ Po(aᵢ) ‖ ⊗ᵢ Po(bᵢ)) = ∑ᵢ (aᵢ log (aᵢ / bᵢ) - aᵢ + bᵢ)`, the relative entropy of the
counts of two Poisson point processes on the cells of a finite partition, and the discrete form
of `KL(π_{φΛ} ‖ π_Λ) = ∫ (φ log φ - φ + 1) dΛ`
(`InformationTheory.klDiv_poissonLaw_withDensity`).

## Main results

* `InformationTheory.klDiv_map_measurableEquiv`: invariance under a measurable equivalence.
* `InformationTheory.klDiv_pi_fin`, `InformationTheory.klDiv_pi`: tensorisation over `Fin n` and
  over any finite index type, from Tau Ceti's binary `TauCeti.klDiv_prod_prod`.
* `InformationTheory.klDiv_pi_poissonMeasure`: the product Poisson formula, with the
  non-negative summands `aᵢ log (aᵢ / bᵢ) - aᵢ + bᵢ` (`poissonEntropyTerm_nonneg`).

## References

* L. Leskelä, *Information divergences and likelihood ratios of Poisson processes and point
  patterns*, IEEE Trans. Inform. Theory (2024), doi:10.1109/TIT.2024.3472448.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Real
open scoped ENNReal NNReal

namespace InformationTheory

/-- A measurable equivalence preserves the relative entropy. -/
theorem klDiv_map_measurableEquiv {α β : Type*} {mα : MeasurableSpace α}
    {mβ : MeasurableSpace β} (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (e : α ≃ᵐ β) : klDiv (μ.map e) (ν.map e) = klDiv μ ν :=
  klDiv_map_eq_of_ae_leftInverse e.measurable e.symm.measurable
    (.of_forall e.symm_apply_apply) (.of_forall e.symm_apply_apply)

/-- **Tensorisation of relative entropy** over `Fin n`. -/
theorem klDiv_pi_fin : ∀ {n : ℕ} {α : Fin n → Type*} [∀ i, MeasurableSpace (α i)]
    (μ ν : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (ν i)],
    klDiv (Measure.pi μ) (Measure.pi ν) = ∑ i, klDiv (μ i) (ν i)
  | 0, α, _, μ, ν, _, _ => by
    have x : ∀ i, α i := fun i => i.elim0
    rw [Measure.pi_of_empty μ x, Measure.pi_of_empty ν x, klDiv_self]
    simp
  | n + 1, α, _, μ, ν, _, _ => by
    have hμ := measurePreserving_piFinSuccAbove μ 0
    have hν := measurePreserving_piFinSuccAbove ν 0
    rw [← klDiv_map_measurableEquiv _ _ (MeasurableEquiv.piFinSuccAbove α 0), hμ.map_eq,
      hν.map_eq, TauCeti.klDiv_prod_prod, klDiv_pi_fin, Fin.sum_univ_succ]
    rfl

/-- **Tensorisation of relative entropy** over a finite index type:
`KL(⊗ᵢ μᵢ ‖ ⊗ᵢ νᵢ) = ∑ᵢ KL(μᵢ ‖ νᵢ)` for probability measures. -/
theorem klDiv_pi {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ ν : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (ν i)] :
    klDiv (Measure.pi μ) (Measure.pi ν) = ∑ i, klDiv (μ i) (ν i) := by
  let f := (Fintype.equivFin ι).symm
  have hμ := measurePreserving_piCongrLeft μ f
  have hν := measurePreserving_piCongrLeft ν f
  rw [← hμ.map_eq, ← hν.map_eq, klDiv_map_measurableEquiv, klDiv_pi_fin]
  exact Fintype.sum_equiv f _ _ fun _ => rfl

/-- The relative entropy density of Poisson laws, `a log (a / b) - a + b`. -/
noncomputable def poissonEntropyTerm (a b : ℝ) : ℝ := a * log (a / b) - a + b

theorem poissonEntropyTerm_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ poissonEntropyTerm a b := by
  have h := log_le_sub_one_of_pos (div_pos hb ha)
  rw [log_div hb.ne' ha.ne'] at h
  rw [poissonEntropyTerm, log_div ha.ne' hb.ne']
  have : a * (log b - log a) ≤ a * (b / a - 1) := mul_le_mul_of_nonneg_left h ha.le
  rw [mul_sub_one, mul_div_cancel₀ _ ha.ne'] at this
  nlinarith

/-- **Relative entropy of products of Poisson laws**:
`KL(⊗ᵢ Po(aᵢ) ‖ ⊗ᵢ Po(bᵢ)) = ∑ᵢ (aᵢ log (aᵢ / bᵢ) - aᵢ + bᵢ)` for positive rates. -/
theorem klDiv_pi_poissonMeasure {ι : Type*} [Fintype ι] {a b : ι → ℝ≥0}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    klDiv (Measure.pi fun i => poissonMeasure (a i)) (Measure.pi fun i => poissonMeasure (b i)) =
      ENNReal.ofReal (∑ i, poissonEntropyTerm (a i) (b i)) := by
  rw [klDiv_pi, ENNReal.ofReal_sum_of_nonneg fun i _ =>
    poissonEntropyTerm_nonneg (NNReal.coe_pos.2 (ha i)) (NNReal.coe_pos.2 (hb i))]
  exact Finset.sum_congr rfl fun i _ => klDiv_poissonMeasure (ha i) (hb i)

end InformationTheory
