/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.StochasticAnalysisToolkit.PoissonRandomMeasureGirsanov
public import Mathlib.InformationTheory.KullbackLeibler.Basic

/-!
# Relative entropy of Poisson random measures

For a finite intensity `Λ` and a measurable `φ` with `0 < φ < ∞`, `∫ φ dΛ < ∞` and
`φ log φ ∈ L¹(Λ)`,

`KL(π_{φΛ} ‖ π_Λ) = ∫ (φ log φ - φ + 1) dΛ = ∫ m(φ - 1) dΛ`, with `m(x) = (1+x) log(1+x) - x`.

The finite-product formula `InformationTheory.klDiv_pi_poissonMeasure` is the case of an
intensity supported on finitely many atoms.

The proof takes the logarithm of the Girsanov density
(`MeasureTheory.Measure.poissonLaw_withDensity_eq`),
`log (dπ_{φΛ}/dπ_Λ)(ξ) = ∫ (1 - φ) dΛ + ∫ log φ dξ`, and integrates it against `π_{φΛ}` with
Campbell's formula `E ∫ f dξ = ∫ f d(φΛ)` (the mean measure of a Poisson random measure is its
intensity: Tau Ceti's `Measure.join_poissonLaw`).

## Main results

* `MeasureTheory.Measure.lintegral_lintegral_poissonLaw`,
  `MeasureTheory.Measure.integral_toReal_lintegral_poissonLaw`: Campbell's formula.
* `InformationTheory.klDiv_poissonLaw_withDensity_of_lintegral`: the formula with the positive
  and negative parts of `log φ` integrated against `φΛ`.
* `InformationTheory.klDiv_poissonLaw_withDensity`: `KL = ∫ (φ log φ - φ + 1) dΛ`.
* `InformationTheory.klDiv_poissonLaw_withDensity_Icc`: the Poisson process on `[0, T]`.

## References

* L. Leskelä, *Information divergences and likelihood ratios of Poisson processes and point
  patterns*, IEEE Trans. Inform. Theory (2024), doi:10.1109/TIT.2024.3472448.
* A. F. Karr, *Point Processes and Their Statistical Inference*, 2nd ed., Marcel Dekker (1991),
  doi:10.1201/9780203743027.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set TauCeti.Probability MeasureTheory.Measure
open scoped ENNReal NNReal

namespace MeasureTheory.Measure

variable {X : Type*} [MeasurableSpace X]

/-- **Campbell's formula**, in `ℝ≥0∞`, for σ-finite intensity. -/
theorem lintegral_lintegral_poissonLaw (Λ : Measure X) [SigmaFinite Λ]
    {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ξ, ∫⁻ x, f x ∂ξ ∂Λ.poissonLaw = ∫⁻ x, f x ∂Λ := by
  rw [← lintegral_join hf.aemeasurable, Measure.join_poissonLaw]

/-- **Campbell's formula** for the real part of an integrable count with σ-finite intensity. -/
theorem integral_toReal_lintegral_poissonLaw (Λ : Measure X) [SigmaFinite Λ]
    {f : X → ℝ≥0∞} (hf : Measurable f) (hfin : ∫⁻ x, f x ∂Λ ≠ ∞) :
    Integrable (fun ξ : Measure X => (∫⁻ x, f x ∂ξ).toReal) Λ.poissonLaw ∧
      ∫ ξ, (∫⁻ x, f x ∂ξ).toReal ∂Λ.poissonLaw = (∫⁻ x, f x ∂Λ).toReal := by
  have hm := measurable_lintegral hf
  have hI := lintegral_lintegral_poissonLaw Λ hf
  refine ⟨integrable_toReal_of_lintegral_ne_top hm.aemeasurable (by rw [hI]; exact hfin), ?_⟩
  rw [integral_toReal hm.aemeasurable (ae_lt_top hm (by rw [hI]; exact hfin)), hI]

end MeasureTheory.Measure

namespace InformationTheory

variable {X : Type*} [MeasurableSpace X]

/-- **Relative entropy of Poisson random measures**, with `log φ` split into its positive and
negative parts, integrated against the new intensity `φΛ`. -/
theorem klDiv_poissonLaw_withDensity_of_lintegral (Λ : Measure X) [IsFiniteMeasure Λ]
    {φ : X → ℝ≥0∞} (hφ : Measurable φ) [IsFiniteMeasure (Λ.withDensity φ)]
    (hφ0 : ∀ x, φ x ≠ 0) (hφt : ∀ x, φ x ≠ ∞)
    (h1 : ∫⁻ x, ENNReal.ofReal (Real.log (φ x).toReal) ∂Λ.withDensity φ ≠ ∞)
    (h2 : ∫⁻ x, ENNReal.ofReal (-Real.log (φ x).toReal) ∂Λ.withDensity φ ≠ ∞) :
    klDiv (Λ.withDensity φ).poissonLaw Λ.poissonLaw =
      ENNReal.ofReal ((Λ univ).toReal - (Λ.withDensity φ univ).toReal +
        ((∫⁻ x, ENNReal.ofReal (Real.log (φ x).toReal) ∂Λ.withDensity φ).toReal -
          (∫⁻ x, ENNReal.ofReal (-Real.log (φ x).toReal) ∂Λ.withDensity φ).toReal)) := by
  set f1 : X → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.log (φ x).toReal)
  set f2 : X → ℝ≥0∞ := fun x => ENNReal.ofReal (-Real.log (φ x).toReal)
  have hf1 : Measurable f1 := by fun_prop
  have hf2 : Measurable f2 := by fun_prop
  set c := (Λ univ).toReal - ((Λ.withDensity φ) univ).toReal
  have hac := (poissonLaw_withDensity_equiv Λ hφ hφ0 hφt).1
  have hrn : (Λ.withDensity φ).poissonLaw.rnDeriv Λ.poissonLaw =ᵐ[Λ.poissonLaw]
      poissonLawDensity Λ φ := by
    have := Measure.rnDeriv_withDensity Λ.poissonLaw (measurable_poissonLawDensity Λ hφ)
    rwa [← poissonLaw_withDensity_eq Λ hφ hφ0 hφt] at this
  have hllr : llr (Λ.withDensity φ).poissonLaw Λ.poissonLaw =ᵐ[(Λ.withDensity φ).poissonLaw]
      fun ξ => c + ((∫⁻ x, f1 x ∂ξ).toReal - (∫⁻ x, f2 x ∂ξ).toReal) := by
    filter_upwards [hac.ae_le hrn] with ξ hξ
    rw [llr_def]
    simp only [hξ, poissonLawDensity, atomProd]
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
      ENNReal.toReal_ofReal (Real.exp_pos _).le,
      Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]
  obtain ⟨hi1, he1⟩ := integral_toReal_lintegral_poissonLaw (Λ.withDensity φ) hf1 h1
  obtain ⟨hi2, he2⟩ := integral_toReal_lintegral_poissonLaw (Λ.withDensity φ) hf2 h2
  have hint : Integrable (llr (Λ.withDensity φ).poissonLaw Λ.poissonLaw)
      (Λ.withDensity φ).poissonLaw :=
    ((integrable_const c).add (hi1.sub hi2)).congr hllr.symm
  rw [klDiv_of_ac_of_integrable hac hint, integral_congr_ae hllr,
    integral_add (integrable_const c) ?_, integral_sub hi1 hi2, he1, he2]
  · simp
  · exact hi1.sub hi2

/-- **Relative entropy of Poisson random measures**:
`KL(π_{φΛ} ‖ π_Λ) = ∫ (φ log φ - φ + 1) dΛ`, for `0 < φ < ∞` with `φ ∈ L¹(Λ)` and
`φ log φ ∈ L¹(Λ)`. -/
theorem klDiv_poissonLaw_withDensity (Λ : Measure X) [IsFiniteMeasure Λ]
    {φ : X → ℝ≥0∞} (hφ : Measurable φ) [IsFiniteMeasure (Λ.withDensity φ)]
    (hφ0 : ∀ x, φ x ≠ 0) (hφt : ∀ x, φ x ≠ ∞)
    (hlog : Integrable (fun x => (φ x).toReal * Real.log (φ x).toReal) Λ) :
    klDiv (Λ.withDensity φ).poissonLaw Λ.poissonLaw =
      ENNReal.ofReal (∫ x, ((φ x).toReal * Real.log (φ x).toReal - (φ x).toReal + 1) ∂Λ) := by
  have hmul (s : ℝ) (x : X) : φ x * ENNReal.ofReal (s * Real.log (φ x).toReal) =
      ENNReal.ofReal (s * ((φ x).toReal * Real.log (φ x).toReal)) := by
    rw [mul_left_comm, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hφt x)]
  have hwd (s : ℝ) : ∫⁻ x, ENNReal.ofReal (s * Real.log (φ x).toReal) ∂Λ.withDensity φ =
      ∫⁻ x, ENNReal.ofReal (s * ((φ x).toReal * Real.log (φ x).toReal)) ∂Λ := by
    rw [lintegral_withDensity_eq_lintegral_mul _ hφ (by fun_prop)]
    exact lintegral_congr fun x => hmul s x
  have hp := hwd 1
  have hn := hwd (-1)
  simp only [one_mul, neg_one_mul] at hp hn
  have hΛφ : Λ.withDensity φ univ = ∫⁻ x, φ x ∂Λ := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hφfin : ∫⁻ x, φ x ∂Λ ≠ ∞ := by rw [← hΛφ]; exact measure_ne_top _ _
  have hφi : Integrable (fun x => (φ x).toReal) Λ :=
    integrable_toReal_of_lintegral_ne_top hφ.aemeasurable hφfin
  rw [klDiv_poissonLaw_withDensity_of_lintegral Λ hφ hφ0 hφt
    (by rw [hp]; exact hlog.lintegral_lt_top.ne) (by rw [hn]; exact hlog.neg.lintegral_lt_top.ne),
    hp, hn, ← integral_eq_lintegral_pos_part_sub_lintegral_neg_part hlog, hΛφ,
    ← integral_toReal hφ.aemeasurable (Filter.Eventually.of_forall fun x => (hφt x).lt_top),
    integral_add ?_ (integrable_const 1), integral_sub hlog hφi]
  · simp only [integral_const, smul_eq_mul, mul_one, measureReal_def]
    ring_nf
  · exact hlog.sub hφi

/-- **Relative entropy of Poisson processes on `[0, T]`**: for an intensity `φ` on `[0, T]`,
`KL(π_φ ‖ π_1) = ∫_0^T (φ log φ - φ + 1)`. -/
theorem klDiv_poissonLaw_withDensity_Icc (T : ℝ) {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ)
    (hφ0 : ∀ x, φ x ≠ 0) (hφt : ∀ x, φ x ≠ ∞) (hint : ∫⁻ x in Icc 0 T, φ x ≠ ∞)
    (hlog : IntegrableOn (fun x => (φ x).toReal * Real.log (φ x).toReal) (Icc 0 T)) :
    haveI : IsFiniteMeasure ((volume.restrict (Icc (0 : ℝ) T)).withDensity φ) :=
      isFiniteMeasure_withDensity hint
    klDiv ((volume.restrict (Icc (0 : ℝ) T)).withDensity φ).poissonLaw
        (volume.restrict (Icc (0 : ℝ) T)).poissonLaw =
      ENNReal.ofReal (∫ x in Icc 0 T,
        ((φ x).toReal * Real.log (φ x).toReal - (φ x).toReal + 1)) :=
  haveI : IsFiniteMeasure ((volume.restrict (Icc (0 : ℝ) T)).withDensity φ) :=
    isFiniteMeasure_withDensity hint
  klDiv_poissonLaw_withDensity _ hφ hφ0 hφt hlog

end InformationTheory
