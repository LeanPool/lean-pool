/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.StochasticAnalysisToolkit.PoissonCompensator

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

variable {Ω E Y : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E] [MeasurableSpace Y]
  {P : Measure Ω}

/-- Splitting an iterated integral into positive and negative parts: if `F` is measurable,
`ω ↦ ∫⁻ g(ω, ·) dM(ω)` is a.e.-measurable for every measurable `g ≥ 0`, and
`∫⁻ ω, ∫⁻ |F(ω, ·)| dM(ω) dP < ∞`, then `F(ω, ·)` is `M(ω)`-integrable for a.e. `ω`,
`ω ↦ ∫ F(ω, ·) dM(ω)` is integrable, and its integral is
`(∫⁻ ∫⁻ F⁺).toReal - (∫⁻ ∫⁻ F⁻).toReal`. -/
theorem integral_integral_eq_toReal_sub {M : Ω → Measure Y} {F : Ω × Y → ℝ}
    (hF : Measurable F)
    (hM : ∀ g : Ω × Y → ℝ≥0∞, Measurable g → AEMeasurable (fun ω => ∫⁻ y, g (ω, y) ∂M ω) P)
    (hfin : ∫⁻ ω, ∫⁻ y, ‖F (ω, y)‖ₑ ∂M ω ∂P ≠ ∞) :
    (∀ᵐ ω ∂P, Integrable (fun y => F (ω, y)) (M ω)) ∧
      Integrable (fun ω => ∫ y, F (ω, y) ∂M ω) P ∧
      ∫ ω, ∫ y, F (ω, y) ∂M ω ∂P =
        (∫⁻ ω, ∫⁻ y, ENNReal.ofReal (F (ω, y)) ∂M ω ∂P).toReal -
          (∫⁻ ω, ∫⁻ y, ENNReal.ofReal (-F (ω, y)) ∂M ω ∂P).toReal := by
  have hpos_le : ∫⁻ ω, ∫⁻ y, ENNReal.ofReal (F (ω, y)) ∂M ω ∂P ≠ ∞ :=
    ne_top_of_le_ne_top hfin (lintegral_mono fun ω => lintegral_mono fun y =>
      Real.ofReal_le_eNorm _)
  have hneg_le : ∫⁻ ω, ∫⁻ y, ENNReal.ofReal (-F (ω, y)) ∂M ω ∂P ≠ ∞ :=
    ne_top_of_le_ne_top hfin (lintegral_mono fun ω => lintegral_mono fun y =>
      (Real.ofReal_le_eNorm _).trans_eq (eNorm_neg _))
  have hmpos : AEMeasurable (fun ω => ∫⁻ y, ENNReal.ofReal (F (ω, y)) ∂M ω) P :=
    hM (fun p => ENNReal.ofReal (F p)) (ENNReal.measurable_ofReal.comp hF)
  have hmneg : AEMeasurable (fun ω => ∫⁻ y, ENNReal.ofReal (-F (ω, y)) ∂M ω) P :=
    hM (fun p => ENNReal.ofReal (-F p)) (ENNReal.measurable_ofReal.comp hF.neg)
  have hint : ∀ᵐ ω ∂P, Integrable (fun y => F (ω, y)) (M ω) := by
    filter_upwards [ae_lt_top' (hM _ hF.eNorm) hfin] with ω hω
    exact ⟨(hF.comp measurable_prodMk_left).aestronglyMeasurable, hω⟩
  have heq : (fun ω => ∫ y, F (ω, y) ∂M ω) =ᵐ[P] fun ω =>
      (∫⁻ y, ENNReal.ofReal (F (ω, y)) ∂M ω).toReal -
        (∫⁻ y, ENNReal.ofReal (-F (ω, y)) ∂M ω).toReal := by
    filter_upwards [hint] with ω hω
    exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part hω
  have hipos := integrable_toReal_of_lintegral_ne_top hmpos hpos_le
  have hineg := integrable_toReal_of_lintegral_ne_top hmneg hneg_le
  refine ⟨hint, (hipos.sub hineg).congr heq.symm, ?_⟩
  rw [integral_congr_ae heq, integral_sub hipos hineg, integral_toReal hmpos
    (ae_lt_top' hmpos hpos_le), integral_toReal hmneg (ae_lt_top' hmneg hneg_le)]

section Compensator

variable {N : Ω → Measure (ℝ≥0 × E)} {Λ : Measure (ℝ≥0 × E)}

/-- The σ-algebra `𝓟 ⊗ 𝓔` is coarser than the product σ-algebra. -/
theorem predictable_prod_le (𝓕 : MeasureTheory.Filtration ℝ≥0 mΩ) :
    𝓕.predictable.prod (inferInstance : MeasurableSpace E) ≤
      (inferInstance : MeasurableSpace ((ℝ≥0 × Ω) × E)) := by
  rw [predictable_prod_eq_generateFrom]
  refine MeasurableSpace.generateFrom_le ?_
  rintro _ ⟨a, b, F, B, hF, hB, rfl | ⟨rfl, rfl⟩⟩
  · exact (measurableSet_Ioc.prod (𝓕.le a _ hF)).prod hB
  · exact (measurableSet_Iic.prod (𝓕.le 0 _ hF)).prod hB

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

/-- Helper for the product case: the hypotheses of the general theorem hold for `μ ⊗ ν`. -/
private theorem prod_hyps {μ : Measure ℝ≥0} {ν : Measure E} [IsFiniteMeasureOnCompacts μ]
    [SigmaFinite ν] (hμ0 : μ {0} = 0) :
    (μ.prod ν) ({0} ×ˢ univ) = 0 ∧
      ∀ n : ℕ, (μ.prod ν) (Iic (n : ℝ≥0) ×ˢ spanningSets ν n) < ∞ := by
  refine ⟨by rw [Measure.prod_prod, hμ0, zero_mul], fun n => ?_⟩
  rw [Measure.prod_prod]
  refine ENNReal.mul_lt_top ?_ (measure_spanningSets_lt_top ν n)
  rw [← Icc_bot]
  exact isCompact_Icc.measure_lt_top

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
    ∀ᵐ ω ∂P, Integrable (fun x => f ((x.1, ω), x.2)) (N ω) :=
  IsPoissonRandomMeasure.ae_integrable_predictable h (prod_hyps hμ0).1
    (monotone_spanningSets ν) (measurableSet_spanningSets ν) (iUnion_spanningSets ν)
    (prod_hyps hμ0).2 hf (prod_fin h hf hfin)

/-- **Integrability, signed integrands, intensity `μ ⊗ ν`**: `ω ↦ ∫ f(·, ω, ·) dN(ω)` is
`P`-integrable. -/
theorem IsPoissonRandomMeasure.integrable_integral_predictable_prod :
    Integrable (fun ω => ∫ x, f ((x.1, ω), x.2) ∂N ω) P :=
  IsPoissonRandomMeasure.integrable_integral_predictable h (prod_hyps hμ0).1
    (monotone_spanningSets ν) (measurableSet_spanningSets ν) (iUnion_spanningSets ν)
    (prod_hyps hμ0).2 hf (prod_fin h hf hfin)

/-- **Compensator of a Poisson random measure with intensity `μ ⊗ ν`, signed integrands**:
for `μ` finite on compact sets with `μ {0} = 0`, `ν` σ-finite, and a real-valued predictable
`f` with `E ∫∫ |f| dμ dν < ∞`, `E ∫ f dN = E ∫∫ f(s, z) μ(ds) ν(dz)`. -/
theorem IsPoissonRandomMeasure.integral_integral_predictable_prod :
    ∫ ω, ∫ x, f ((x.1, ω), x.2) ∂N ω ∂P = ∫ ω, ∫ s, ∫ z, f ((s, ω), z) ∂ν ∂μ ∂P := by
  have hfm : Measurable f := hf.mono (predictable_prod_le _) le_rfl
  rw [IsPoissonRandomMeasure.integral_integral_predictable h (prod_hyps hμ0).1
    (monotone_spanningSets ν) (measurableSet_spanningSets ν) (iUnion_spanningSets ν)
    (prod_hyps hμ0).2 hf (prod_fin h hf hfin)]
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
