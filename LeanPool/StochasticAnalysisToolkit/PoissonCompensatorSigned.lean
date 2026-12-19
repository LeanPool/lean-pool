/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.StochasticAnalysisToolkit.PoissonCompensator
public import LeanPool.StochasticAnalysisToolkit.RandomMeasureIntegral

/-!
# The compensator of a Poisson random measure: signed integrands

`PoissonCompensator.lean` proves `E ∫ H dN = E ∫ H dΛ` for a Poisson random measure `N` on
`ℝ≥0 × E` with intensity `Λ` and every predictable `H ≥ 0`. Here `f` is a real-valued
predictable integrand with `E ∫ |f| dΛ < ∞`. Then `E ∫ |f| dN = E ∫ |f| dΛ < ∞`, so `f(·, ω, ·)`
is `N(ω)`-integrable for almost every `ω`, `ω ↦ ∫ f dN(ω)` is `P`-integrable, and

`E ∫ f(s, ω, z) N(ω; ds, dz) = E ∫ f(s, ω, z) Λ(ds, dz)`

as Bochner integrals. The proof splits `f = f⁺ - f⁻` and applies the non-negative identity to
`f⁺`, `f⁻` and `|f|`; the measure-theoretic part is `integral_integral_eq_toReal_sub`, which
holds for any family of measures `M(ω)`.

## Main results

* `integral_integral_eq_toReal_sub`: for a family of measures `M(ω)` with
  `∫⁻ ω, ∫⁻ |F(ω, ·)| dM(ω) dP < ∞`, the iterated Bochner integral is
  `(E ∫ F⁺ dM).toReal - (E ∫ F⁻ dM).toReal`.
* `IsPoissonRandomMeasure.lintegral_lintegral_enorm_predictable`,
  `IsPoissonRandomMeasure.ae_integrable_predictable`,
  `IsPoissonRandomMeasure.integrable_integral_predictable`,
  `IsPoissonRandomMeasure.integral_integral_predictable`: the signed compensator identity for a
  general intensity, and the `..._prod` versions for `Λ = μ ⊗ ν`.

## References

* J. Jacod, *Multivariate point processes: predictable projection, Radon–Nikodym derivatives,
  representation of martingales*, Z. Wahrscheinlichkeitstheorie verw. Gebiete 31 (1975),
  235–253, doi:10.1007/BF00536010.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal

namespace ProbabilityTheory.MarkedPointProcess

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E]
  {P : Measure Ω}

section Compensator

variable {N : Ω → Measure (ℝ≥0 × E)} {Λ : Measure (ℝ≥0 × E)}

/-- For a Poisson random measure with σ-finite intensity, `ω ↦ ∫⁻ g(ω, ·) dN(ω)` is
a.e.-measurable for every measurable `g ≥ 0`. -/
theorem IsPoissonRandomMeasure.aemeasurable_lintegral {X : Type*} [MeasurableSpace X]
    {N : Ω → Measure X} {Λ : Measure X} [SigmaFinite Λ] (h : IsPoissonRandomMeasure P N Λ)
    {g : Ω × X → ℝ≥0∞} (hg : Measurable g) :
    AEMeasurable (fun ω => ∫⁻ x, g (ω, x) ∂N ω) P := by
  obtain ⟨κ, hκ, hae⟩ := IsPoissonRandomMeasure.exists_isSFiniteKernel_ae_eq h
  refine (hg.lintegral_kernel_prod_right' (κ := κ)).aemeasurable.congr ?_
  filter_upwards [hae] with ω hω
  rw [hω]

variable [SigmaFinite Λ]

/-- **Compensator identity for `|f|`**: for a predictable real-valued `f`,
`E ∫ |f| dN = E ∫ |f| dΛ`; in particular `E ∫ |f| dN < ∞` as soon as `E ∫ |f| dΛ < ∞`. -/
theorem IsPoissonRandomMeasure.lintegral_lintegral_enorm_predictable
    (h : IsPoissonRandomMeasure P N Λ) (h0 : Λ ({0} ×ˢ univ) = 0) {A : ℕ → Set E}
    (hAm : Monotone A) (hA : ∀ n, MeasurableSet (A n)) (hAU : ⋃ n, A n = univ)
    (hAfin : ∀ n : ℕ, Λ (Iic (n : ℝ≥0) ×ˢ A n) < ∞) {f : (ℝ≥0 × Ω) × E → ℝ}
    (hf : Measurable[(poissonFiltration N h.measurable).predictable.prod inferInstance] f) :
    ∫⁻ ω, ∫⁻ x, ‖f ((x.1, ω), x.2)‖ₑ ∂(N ω) ∂P = ∫⁻ ω, ∫⁻ x, ‖f ((x.1, ω), x.2)‖ₑ ∂Λ ∂P :=
  IsPoissonRandomMeasure.lintegral_lintegral_predictable h h0 hAm hA hAU hAfin
    (H := fun y => ‖f y‖ₑ) (measurable_eNorm.comp hf)

/-- Measurability of `(ω, (s, z)) ↦ f((s, ω), z)`. -/
private theorem measurable_uncurry {f : (ℝ≥0 × Ω) × E → ℝ} (hf : Measurable f) :
    Measurable fun p : Ω × (ℝ≥0 × E) => f ((p.2.1, p.1), p.2.2) :=
  hf.comp (by fun_prop)

variable (h : IsPoissonRandomMeasure P N Λ) (h0 : Λ ({0} ×ˢ univ) = 0) {A : ℕ → Set E}
  (hAm : Monotone A) (hA : ∀ n, MeasurableSet (A n)) (hAU : ⋃ n, A n = univ)
  (hAfin : ∀ n : ℕ, Λ (Iic (n : ℝ≥0) ×ˢ A n) < ∞) {f : (ℝ≥0 × Ω) × E → ℝ}
  (hf : Measurable[(poissonFiltration N h.measurable).predictable.prod inferInstance] f)
  (hfin : ∫⁻ ω, ∫⁻ x, ‖f ((x.1, ω), x.2)‖ₑ ∂Λ ∂P ≠ ∞)

include h h0 hAm hA hAU hAfin hf hfin

/-- The splitting lemma applied to `N`. -/
private theorem split_N :
    (∀ᵐ ω ∂P, Integrable (fun x => f ((x.1, ω), x.2)) (N ω)) ∧
      Integrable (fun ω => ∫ x, f ((x.1, ω), x.2) ∂N ω) P ∧
      ∫ ω, ∫ x, f ((x.1, ω), x.2) ∂N ω ∂P =
        (∫⁻ ω, ∫⁻ x, ENNReal.ofReal (f ((x.1, ω), x.2)) ∂N ω ∂P).toReal -
          (∫⁻ ω, ∫⁻ x, ENNReal.ofReal (-f ((x.1, ω), x.2)) ∂N ω ∂P).toReal := by
  have hfm : Measurable f := hf.mono (predictable_prod_le _) le_rfl
  refine integral_integral_eq_toReal_sub (F := fun p : Ω × (ℝ≥0 × E) => f ((p.2.1, p.1), p.2.2))
    (measurable_uncurry hfm) (fun g hg => IsPoissonRandomMeasure.aemeasurable_lintegral h hg) ?_
  exact (IsPoissonRandomMeasure.lintegral_lintegral_enorm_predictable h h0 hAm hA hAU hAfin
    hf).trans_ne hfin

/-- **Integrability, signed integrands**: for a predictable real-valued `f` with
`E ∫ |f| dΛ < ∞`, `f(·, ω, ·)` is `N(ω)`-integrable for almost every `ω`. -/
theorem IsPoissonRandomMeasure.ae_integrable_predictable :
    ∀ᵐ ω ∂P, Integrable (fun x => f ((x.1, ω), x.2)) (N ω) :=
  (split_N h h0 hAm hA hAU hAfin hf hfin).1

/-- **Integrability, signed integrands**: for a predictable real-valued `f` with
`E ∫ |f| dΛ < ∞`, `ω ↦ ∫ f(·, ω, ·) dN(ω)` is `P`-integrable. -/
theorem IsPoissonRandomMeasure.integrable_integral_predictable :
    Integrable (fun ω => ∫ x, f ((x.1, ω), x.2) ∂N ω) P :=
  (split_N h h0 hAm hA hAU hAfin hf hfin).2.1

/-- **Compensator of a Poisson random measure, signed integrands.** If `N` is a Poisson random
measure on `ℝ≥0 × E` with σ-finite intensity `Λ`, `Λ({0} × E) = 0` and `Λ([0, n] × A_n) < ∞`
for measurable `A_n ↑ E`, then for every real-valued `f` measurable for the predictable
σ-algebra of the natural filtration times the marks with `E ∫ |f| dΛ < ∞`,
`E ∫ f dN = E ∫ f dΛ` (Bochner integrals). -/
theorem IsPoissonRandomMeasure.integral_integral_predictable :
    ∫ ω, ∫ x, f ((x.1, ω), x.2) ∂N ω ∂P = ∫ ω, ∫ x, f ((x.1, ω), x.2) ∂Λ ∂P := by
  have hfm : Measurable f := hf.mono (predictable_prod_le _) le_rfl
  have hΛ := integral_integral_eq_toReal_sub
    (F := fun p : Ω × (ℝ≥0 × E) => f ((p.2.1, p.1), p.2.2)) (M := fun _ => Λ) (P := P)
    (measurable_uncurry hfm) (fun g hg => (hg.lintegral_prod_right' (ν := Λ)).aemeasurable)
    hfin
  have h1 := IsPoissonRandomMeasure.lintegral_lintegral_predictable h h0 hAm hA hAU hAfin
    (H := fun y => ENNReal.ofReal (f y)) (ENNReal.measurable_ofReal.comp hf)
  have h2 := IsPoissonRandomMeasure.lintegral_lintegral_predictable h h0 hAm hA hAU hAfin
    (H := fun y => ENNReal.ofReal (-f y)) (ENNReal.measurable_ofReal.comp hf.neg)
  rw [(split_N h h0 hAm hA hAU hAfin hf hfin).2.2, h1, h2]
  exact hΛ.2.2.symm

end Compensator

section CompensatorProd

variable {N : Ω → Measure (ℝ≥0 × E)} {μ : Measure ℝ≥0} {ν : Measure E}
  [IsFiniteMeasureOnCompacts μ] [SigmaFinite ν]
  (h : IsPoissonRandomMeasure P N (μ.prod ν)) (hμ0 : μ {0} = 0) {f : (ℝ≥0 × Ω) × E → ℝ}
  (hf : Measurable[(poissonFiltration N h.measurable).predictable.prod inferInstance] f)
  (hfin : ∫⁻ ω, ∫⁻ s, ∫⁻ z, ‖f ((s, ω), z)‖ₑ ∂ν ∂μ ∂P ≠ ∞)

include h hμ0 hf hfin

omit [IsFiniteMeasureOnCompacts μ] hμ0 in
/-- The finiteness hypothesis for `μ ⊗ ν` in product form. -/
private theorem prod_fin :
    ∫⁻ ω, ∫⁻ x, ‖f ((x.1, ω), x.2)‖ₑ ∂(μ.prod ν) ∂P ≠ ∞ := by
  have hfm : Measurable f := hf.mono (predictable_prod_le _) le_rfl
  refine ne_of_eq_of_ne (lintegral_congr fun ω => ?_) hfin
  exact lintegral_prod (fun x : ℝ≥0 × E => ‖f ((x.1, ω), x.2)‖ₑ)
    ((measurable_eNorm.comp hfm).comp (by fun_prop)).aemeasurable

/-- **Integrability, signed integrands, intensity `μ ⊗ ν`**: `f(·, ω, ·)` is
`N(ω)`-integrable for almost every `ω`. -/
theorem IsPoissonRandomMeasure.ae_integrable_predictable_prod :
    ∀ᵐ ω ∂P, Integrable (fun x => f ((x.1, ω), x.2)) (N ω) := by
  have hprod := poissonCompensator_prod_hypotheses (ν := ν) hμ0
  exact IsPoissonRandomMeasure.ae_integrable_predictable h hprod.1
    (monotone_spanningSets ν) (measurableSet_spanningSets ν) (iUnion_spanningSets ν)
    hprod.2 hf (prod_fin h hf hfin)

/-- **Integrability, signed integrands, intensity `μ ⊗ ν`**: `ω ↦ ∫ f(·, ω, ·) dN(ω)` is
`P`-integrable. -/
theorem IsPoissonRandomMeasure.integrable_integral_predictable_prod :
    Integrable (fun ω => ∫ x, f ((x.1, ω), x.2) ∂N ω) P := by
  have hprod := poissonCompensator_prod_hypotheses (ν := ν) hμ0
  exact IsPoissonRandomMeasure.integrable_integral_predictable h hprod.1
    (monotone_spanningSets ν) (measurableSet_spanningSets ν) (iUnion_spanningSets ν)
    hprod.2 hf (prod_fin h hf hfin)

/-- **Compensator of a Poisson random measure with intensity `μ ⊗ ν`, signed integrands**:
for `μ` finite on compact sets with `μ {0} = 0`, `ν` σ-finite, and a real-valued predictable
`f` with `E ∫∫ |f| dμ dν < ∞`, `E ∫ f dN = E ∫∫ f(s, z) μ(ds) ν(dz)`. -/
theorem IsPoissonRandomMeasure.integral_integral_predictable_prod :
    ∫ ω, ∫ x, f ((x.1, ω), x.2) ∂N ω ∂P = ∫ ω, ∫ s, ∫ z, f ((s, ω), z) ∂ν ∂μ ∂P := by
  have hfm : Measurable f := hf.mono (predictable_prod_le _) le_rfl
  have hprod := poissonCompensator_prod_hypotheses (ν := ν) hμ0
  rw [IsPoissonRandomMeasure.integral_integral_predictable h hprod.1
    (monotone_spanningSets ν) (measurableSet_spanningSets ν) (iUnion_spanningSets ν)
    hprod.2 hf (prod_fin h hf hfin)]
  have hΛ := integral_integral_eq_toReal_sub
    (F := fun p : Ω × (ℝ≥0 × E) => f ((p.2.1, p.1), p.2.2)) (M := fun _ => μ.prod ν) (P := P)
    (measurable_uncurry hfm)
    (fun g hg => (hg.lintegral_prod_right' (ν := μ.prod ν)).aemeasurable)
    (prod_fin h hf hfin)
  refine integral_congr_ae ?_
  filter_upwards [hΛ.1] with ω hω
  exact integral_prod (fun x : ℝ≥0 × E => f ((x.1, ω), x.2)) hω

end CompensatorProd

end ProbabilityTheory.MarkedPointProcess
