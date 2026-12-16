/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.StochasticAnalysisToolkit.PoissonRandomMeasureGirsanov
public import TauCeti.Probability.PointProcess.Poisson.Construction
public import TauCeti.Probability.PointProcess.Poisson.Independence
public import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Change of intensity and mapping of Poisson random measures

Let `Λ` be a finite measure on a measurable space `X` and `φ : X → ℝ≥0∞` measurable with
`0 < φ < ∞`, and let `Λ_φ(ξ) = exp (Λ(X) - (φΛ)(X)) · ∏_{x ∈ ξ} φ(x)` be the likelihood ratio of
the Poisson law with intensity `φΛ` against the Poisson law `π` with intensity `Λ`
(`Measure.poissonLawDensity`). If a measurable map `γ : X → X` sends `φΛ` to `Λ`, then the image
`Γξ = γ_# ξ` of the configuration satisfies

`E_π[f(Γξ) Λ_φ(ξ)] = E_π[f(ξ)]`,

that is, under `Λ_φ · π` the configuration `Γξ` is again a Poisson random measure with intensity
`Λ`. The proof combines the change of intensity `(φΛ).poissonLaw = Λ_φ · Λ.poissonLaw`
(`Measure.poissonLaw_withDensity_eq`) with the mapping theorem: the image of a
Poisson random measure with σ-finite intensity `μ` under a measurable `γ` is a Poisson random
measure with intensity `γ_# μ` (Tau Ceti's `IsPoissonRandomMeasure.map`), so its law is
`(γ_# μ).poissonLaw` (Tau Ceti's `IsPoissonRandomMeasure.hasLaw_poissonLaw`).

## Main results

* `map_poissonLaw`: the mapping theorem for laws, `γ_# (Λ.poissonLaw) = (γ_# Λ).poissonLaw`.
* `isFiniteMeasure_of_map_eq`, `measure_univ_eq_of_map_eq`: a measure sent onto a finite
  measure is finite, with the same total mass.
* `map_withDensity_poissonLawDensity`: `Γ_# (Λ_φ · π) = π`.
* `lintegral_comp_map_mul_poissonLawDensity`, `integral_comp_map_mul_poissonLawDensity`:
  `E_π[f(Γξ) Λ_φ(ξ)] = E_π[f(ξ)]`, for `f ≥ 0` measurable and for real `f`
  (a.e. strongly measurable, no integrability assumption).
* `IsPoissonRandomMeasure.withDensity_poissonLawDensity`: for a Poisson random measure `N` with
  intensity `Λ` on any probability space `(Ω, P)`, `N` is a Poisson random measure with intensity
  `φΛ` under `Λ_φ(N) · P`.
* `IsPoissonRandomMeasure.map_withDensity_poissonLawDensity`: under `Λ_φ(N) · P`, `γ_# N` is a
  Poisson random measure with intensity `Λ`.
* `IsPoissonRandomMeasure.lintegral_comp_map_mul_poissonLawDensity`,
  `IsPoissonRandomMeasure.integral_comp_map_mul_poissonLawDensity`:
  `E_P[f(γ_# N) Λ_φ(N)] = E_P[f(N)]`.

σ-finite intensities, with `φ = 1` off a measurable set `B` with `Λ(B) < ∞` and
`∫_B φ dΛ < ∞` (for instance a factor equal to `1` after a finite time):

* `poissonLaw_withDensity_eq_of_eq_one`: `(φΛ).poissonLaw = Λ_φ^B · Λ.poissonLaw`, with
  `Λ_φ^B(ξ) = Λ_φ(ξ|_B)` computed for the finite intensity `Λ|_B`
  (`poissonLawDensityOn`). The proof splits `ξ = ξ|_B + ξ|_{Bᶜ}` into independent Poisson random
  measures (Tau Ceti's `IsPoissonRandomMeasure.indepFun_restrict`), changes the intensity of the
  first one, and identifies the result by its Laplace functional (Tau Ceti's
  `isPoissonRandomMeasure_of_laplaceFunctional`).
* `map_withDensity_poissonLawDensityOn`, `lintegral_comp_map_mul_poissonLawDensityOn`,
  `IsPoissonRandomMeasure.lintegral_comp_map_mul_poissonLawDensityOn`: the Girsanov theorem
  with a change of marks in that setting.

## References

* J. F. C. Kingman, *Poisson Processes*, Oxford University Press (1993), Chapter 2 (mapping,
  restriction and superposition of Poisson processes).
* G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press (2017),
  doi:10.1017/9781316104477, Chapters 3 and 5 (Poisson processes, mappings and restrictions).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set TauCeti.Probability MeasureTheory.Measure
open scoped ENNReal NNReal

namespace MeasureTheory.Measure

variable {X Y Ω : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Ω]

/-- Equal intensities give equal Poisson laws (the σ-finiteness instances may differ). -/
theorem poissonLaw_congr {Λ₁ Λ₂ : Measure X} [SigmaFinite Λ₁] [SigmaFinite Λ₂] (h : Λ₁ = Λ₂) :
    Λ₁.poissonLaw = Λ₂.poissonLaw := by
  subst h; rfl

/-- **Mapping theorem**, law form: the image of the Poisson law with σ-finite intensity `Λ`
under `ξ ↦ γ_# ξ` is the Poisson law with intensity `γ_# Λ`, provided `γ_# Λ` is σ-finite. -/
theorem map_poissonLaw (Λ : Measure X) [SigmaFinite Λ] {γ : X → Y} (hγ : Measurable γ)
    [SigmaFinite (Λ.map γ)] :
    Λ.poissonLaw.map (fun ξ => ξ.map γ) = (Λ.map γ).poissonLaw := by
  have h := (isPoissonRandomMeasure_poissonLaw Λ).map hγ
  simpa only [id_eq] using h.hasLaw_poissonLaw.map_eq

/-- A measure sent onto a finite measure has the same total mass. -/
theorem measure_univ_eq_of_map_eq {μ : Measure X} {Λ : Measure Y} {γ : X → Y}
    (hγ : Measurable γ) (h : μ.map γ = Λ) : μ univ = Λ univ := by
  rw [← h, Measure.map_apply hγ MeasurableSet.univ, preimage_univ]

/-- A measure sent onto a finite measure by a measurable map is finite. -/
theorem isFiniteMeasure_of_map_eq {μ : Measure X} {Λ : Measure Y} [IsFiniteMeasure Λ]
    {γ : X → Y} (hγ : Measurable γ) (h : μ.map γ = Λ) : IsFiniteMeasure μ :=
  ⟨by rw [measure_univ_eq_of_map_eq hγ h]; exact measure_lt_top _ _⟩

variable {Λ : Measure X} [IsFiniteMeasure Λ] {φ : X → ℝ≥0∞} {γ : X → X}

/-- **Girsanov theorem with a deterministic factor**, measure form: if `γ` sends `φΛ` to `Λ`,
the image of `Λ_φ · π` under `Γ : ξ ↦ γ_# ξ` is `π`. -/
theorem map_withDensity_poissonLawDensity (hφ : Measurable φ) (hφ0 : ∀ x, φ x ≠ 0)
    (hφt : ∀ x, φ x ≠ ∞) (hγ : Measurable γ) (hmap : (Λ.withDensity φ).map γ = Λ) :
    (Λ.poissonLaw.withDensity (poissonLawDensity Λ φ)).map (fun ξ => ξ.map γ) =
      Λ.poissonLaw := by
  have := isFiniteMeasure_of_map_eq hγ hmap
  have : SigmaFinite ((Λ.withDensity φ).map γ) := by rw [hmap]; infer_instance
  rw [← poissonLaw_withDensity_eq Λ hφ hφ0 hφt, map_poissonLaw _ hγ]
  exact poissonLaw_congr hmap

/-- **Girsanov theorem with a deterministic factor**: if `γ` sends `φΛ` to `Λ`, then
`E_π[f(Γξ) Λ_φ(ξ)] = E_π[f(ξ)]` for every measurable `f ≥ 0`. -/
theorem lintegral_comp_map_mul_poissonLawDensity (hφ : Measurable φ) (hφ0 : ∀ x, φ x ≠ 0)
    (hφt : ∀ x, φ x ≠ ∞) (hγ : Measurable γ) (hmap : (Λ.withDensity φ).map γ = Λ)
    {f : Measure X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ξ, f (ξ.map γ) * poissonLawDensity Λ φ ξ ∂Λ.poissonLaw = ∫⁻ ξ, f ξ ∂Λ.poissonLaw := by
  have hg : Measurable fun ξ : Measure X => f (ξ.map γ) := hf.comp (Measure.measurable_map γ hγ)
  conv_rhs => rw [← map_withDensity_poissonLawDensity hφ hφ0 hφt hγ hmap]
  rw [lintegral_map hf (Measure.measurable_map γ hγ),
    lintegral_withDensity_eq_lintegral_mul _ (measurable_poissonLawDensity Λ hφ) hg]
  exact lintegral_congr fun ξ => by simp only [Pi.mul_apply, mul_comm]

/-- The density `Λ_φ` is finite everywhere. -/
theorem poissonLawDensity_ne_top (Λ : Measure X) (φ : X → ℝ≥0∞) (ξ : Measure X) :
    poissonLawDensity Λ φ ξ ≠ ∞ :=
  ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

/-- The density `Λ_φ` is positive everywhere. -/
theorem poissonLawDensity_ne_zero (Λ : Measure X) (φ : X → ℝ≥0∞) (ξ : Measure X) :
    poissonLawDensity Λ φ ξ ≠ 0 :=
  mul_ne_zero (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'

/-- **Girsanov theorem with a deterministic factor**, real form: if `γ` sends `φΛ` to `Λ`, then
`E_π[f(Γξ) Λ_φ(ξ)] = E_π[f(ξ)]` for every a.e. strongly measurable `f` (both sides are `0`
together when not integrable). -/
theorem integral_comp_map_mul_poissonLawDensity (hφ : Measurable φ) (hφ0 : ∀ x, φ x ≠ 0)
    (hφt : ∀ x, φ x ≠ ∞) (hγ : Measurable γ) (hmap : (Λ.withDensity φ).map γ = Λ)
    {f : Measure X → ℝ} (hf : AEStronglyMeasurable f Λ.poissonLaw) :
    ∫ ξ, f (ξ.map γ) * (poissonLawDensity Λ φ ξ).toReal ∂Λ.poissonLaw =
      ∫ ξ, f ξ ∂Λ.poissonLaw := by
  have hm := map_withDensity_poissonLawDensity hφ hφ0 hφt hγ hmap
  conv_rhs => rw [← hm]
  rw [integral_map (Measure.measurable_map γ hγ).aemeasurable (by rwa [hm]),
    integral_withDensity_eq_integral_toReal_smul (measurable_poissonLawDensity Λ hφ)
      (Filter.Eventually.of_forall fun ξ => (poissonLawDensity_ne_top Λ φ ξ).lt_top)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ξ => by
    simp only [smul_eq_mul, mul_comm])

variable {P : Measure Ω} {N : Ω → Measure X}

/-- **Change of intensity for a Poisson random measure**: if `N` is a Poisson random measure
with finite intensity `Λ` under `P`, it is a Poisson random measure with intensity `φΛ` under
`Λ_φ(N) · P`. -/
theorem _root_.TauCeti.Probability.IsPoissonRandomMeasure.withDensity_poissonLawDensity
    (h : IsPoissonRandomMeasure P N Λ) (hφ : Measurable φ) [IsFiniteMeasure (Λ.withDensity φ)]
    (hφ0 : ∀ x, φ x ≠ 0) (hφt : ∀ x, φ x ≠ ∞) :
    IsPoissonRandomMeasure (P.withDensity fun ω => poissonLawDensity Λ φ (N ω)) N
      (Λ.withDensity φ) := by
  refine (isPoissonRandomMeasure_iff_hasLaw_poissonLaw h.measurable).2
    ⟨h.measurable.aemeasurable, ?_⟩
  rw [show (fun ω => poissonLawDensity Λ φ (N ω)) = poissonLawDensity Λ φ ∘ N from rfl,
    map_withDensity_comp h.measurable (measurable_poissonLawDensity Λ hφ),
    h.hasLaw_poissonLaw.map_eq, poissonLaw_withDensity_eq Λ hφ hφ0 hφt]

/-- **Girsanov theorem with a deterministic factor** for a Poisson random measure: if `N` is a
Poisson random measure with finite intensity `Λ` under `P` and `γ` sends `φΛ` to `Λ`, then
under `Λ_φ(N) · P` the image `γ_# N` is a Poisson random measure with intensity `Λ`. -/
theorem _root_.TauCeti.Probability.IsPoissonRandomMeasure.map_withDensity_poissonLawDensity
    (h : IsPoissonRandomMeasure P N Λ) (hφ : Measurable φ) (hφ0 : ∀ x, φ x ≠ 0)
    (hφt : ∀ x, φ x ≠ ∞) (hγ : Measurable γ) (hmap : (Λ.withDensity φ).map γ = Λ) :
    IsPoissonRandomMeasure (P.withDensity fun ω => poissonLawDensity Λ φ (N ω))
      (fun ω => (N ω).map γ) Λ := by
  have := isFiniteMeasure_of_map_eq hγ hmap
  have := (IsPoissonRandomMeasure.withDensity_poissonLawDensity h hφ hφ0 hφt).map hγ
  rwa [hmap] at this

/-- **Girsanov theorem with a deterministic factor** for a Poisson random measure:
`E_P[f(γ_# N) Λ_φ(N)] = E_P[f(N)]` for measurable `f ≥ 0`. -/
theorem _root_.TauCeti.Probability.IsPoissonRandomMeasure.lintegral_comp_map_mul_poissonLawDensity
    (h : IsPoissonRandomMeasure P N Λ) (hφ : Measurable φ) (hφ0 : ∀ x, φ x ≠ 0)
    (hφt : ∀ x, φ x ≠ ∞) (hγ : Measurable γ) (hmap : (Λ.withDensity φ).map γ = Λ)
    {f : Measure X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f ((N ω).map γ) * poissonLawDensity Λ φ (N ω) ∂P = ∫⁻ ω, f (N ω) ∂P := by
  have hl := h.hasLaw_poissonLaw.map_eq
  have hg : Measurable fun ξ : Measure X => f (ξ.map γ) * poissonLawDensity Λ φ ξ :=
    (hf.comp (Measure.measurable_map γ hγ)).mul (measurable_poissonLawDensity Λ hφ)
  rw [← lintegral_map hg h.measurable, ← lintegral_map hf h.measurable, hl]
  exact Measure.lintegral_comp_map_mul_poissonLawDensity hφ hφ0 hφt hγ hmap hf

/-- **Girsanov theorem with a deterministic factor** for a Poisson random measure, real form:
`E_P[f(γ_# N) Λ_φ(N)] = E_P[f(N)]` for every `f` a.e. strongly measurable for the Poisson law. -/
theorem _root_.TauCeti.Probability.IsPoissonRandomMeasure.integral_comp_map_mul_poissonLawDensity
    (h : IsPoissonRandomMeasure P N Λ) (hφ : Measurable φ) (hφ0 : ∀ x, φ x ≠ 0)
    (hφt : ∀ x, φ x ≠ ∞) (hγ : Measurable γ) (hmap : (Λ.withDensity φ).map γ = Λ)
    {f : Measure X → ℝ} (hf : AEStronglyMeasurable f Λ.poissonLaw) :
    ∫ ω, f ((N ω).map γ) * (poissonLawDensity Λ φ (N ω)).toReal ∂P = ∫ ω, f (N ω) ∂P := by
  have hl := h.hasLaw_poissonLaw.map_eq
  have hg : AEStronglyMeasurable
      (fun ξ : Measure X => f (ξ.map γ) * (poissonLawDensity Λ φ ξ).toReal) Λ.poissonLaw := by
    refine AEStronglyMeasurable.mul ?_
      (measurable_poissonLawDensity Λ hφ).ennreal_toReal.aestronglyMeasurable
    have hm := Measure.map_withDensity_poissonLawDensity hφ hφ0 hφt hγ hmap
    rw [← hm] at hf
    have := hf.comp_aemeasurable (Measure.measurable_map γ hγ).aemeasurable
    exact this.mono_ac (withDensity_absolutelyContinuous'
      (measurable_poissonLawDensity Λ hφ).aemeasurable
      (Filter.Eventually.of_forall fun ξ => poissonLawDensity_ne_zero Λ φ ξ))
  have e1 := integral_map (μ := P) h.measurable.aemeasurable (by rwa [hl] : AEStronglyMeasurable
    (fun ξ : Measure X => f (ξ.map γ) * (poissonLawDensity Λ φ ξ).toReal) (P.map N))
  have e2 := integral_map (μ := P) h.measurable.aemeasurable
    (by rwa [hl] : AEStronglyMeasurable f (P.map N))
  rw [hl] at e1 e2
  rw [← e1, ← e2]
  exact Measure.integral_comp_map_mul_poissonLawDensity hφ hφ0 hφt hγ hmap hf

/-! ### σ-finite intensity, factor equal to `1` off a set of finite intensity -/

section SigmaFinite

variable {Λ : Measure X} [SigmaFinite Λ] {φ : X → ℝ≥0∞} {B : Set X}

/-- The density `Λ_φ` localised to `B`: `exp (Λ(B) - (φΛ)(B)) · ∏_{x ∈ ξ ∩ B} φ x`. -/
noncomputable def poissonLawDensityOn (Λ : Measure X) (B : Set X) (φ : X → ℝ≥0∞)
    (ξ : Measure X) : ℝ≥0∞ :=
  poissonLawDensity (Λ.restrict B) φ (ξ.restrict B)

omit [SigmaFinite Λ] in
theorem measurable_poissonLawDensityOn (Λ : Measure X) (hB : MeasurableSet B)
    (hφ : Measurable φ) : Measurable (poissonLawDensityOn Λ B φ) :=
  (measurable_poissonLawDensity _ hφ).comp (Measure.measurable_restrict hB)

omit [SigmaFinite Λ] in
/-- If `φ = 1` off `B`, then `φΛ = (φΛ)|_B + Λ|_{Bᶜ}`. -/
theorem withDensity_eq_restrict_add_restrict_compl (hB : MeasurableSet B)
    (h1 : ∀ x ∉ B, φ x = 1) :
    Λ.withDensity φ = (Λ.restrict B).withDensity φ + Λ.restrict Bᶜ := by
  conv_lhs => rw [← Measure.restrict_add_restrict_compl (μ := Λ.withDensity φ) hB]
  rw [restrict_withDensity hB, restrict_withDensity hB.compl]
  congr 1
  conv_rhs => rw [← withDensity_one (μ := Λ.restrict Bᶜ)]
  refine withDensity_congr_ae ((ae_restrict_iff' hB.compl).2 (Filter.Eventually.of_forall
    fun x hx => h1 x hx))

/-- **Change of intensity for a σ-finite Poisson random measure**, when the factor `φ` equals
`1` off a measurable set `B` with `Λ(B) < ∞` and `∫_B φ dΛ < ∞`: the Poisson law with intensity
`φΛ` has density `ξ ↦ Λ_φ^B(ξ|_B)` against the Poisson law with intensity `Λ`. -/
theorem poissonLaw_withDensity_eq_of_eq_one (hφ : Measurable φ) (hφ0 : ∀ x, φ x ≠ 0)
    (hφt : ∀ x, φ x ≠ ∞) (hB : MeasurableSet B) (hΛB : Λ B ≠ ∞)
    (hφB : ∫⁻ x in B, φ x ∂Λ ≠ ∞) (h1 : ∀ x ∉ B, φ x = 1) [SigmaFinite (Λ.withDensity φ)] :
    (Λ.withDensity φ).poissonLaw = Λ.poissonLaw.withDensity (poissonLawDensityOn Λ B φ) := by
  have : IsFiniteMeasure (Λ.restrict B) := isFiniteMeasure_restrict.2 hΛB
  have : IsFiniteMeasure ((Λ.restrict B).withDensity φ) := isFiniteMeasure_withDensity hφB
  set π := Λ.poissonLaw
  set D := poissonLawDensity (Λ.restrict B) φ
  have hD : Measurable D := measurable_poissonLawDensity _ hφ
  have hπ := isPoissonRandomMeasure_poissonLaw Λ
  have hR := hπ.restrict hB
  have hRc := hπ.restrict hB.compl
  simp only [id_eq] at hR hRc
  have hind : IndepFun (fun ξ : Measure X => ξ.restrict B) (fun ξ => ξ.restrict Bᶜ) π := by
    simpa only [id_eq] using hπ.indepFun_restrict hB hB.compl disjoint_compl_right
  have hRl := hR.hasLaw_poissonLaw.map_eq
  have hRcl := hRc.hasLaw_poissonLaw.map_eq
  have hP : IsPoissonRandomMeasure (π.withDensity (poissonLawDensityOn Λ B φ)) id
      (Λ.withDensity φ) := by
    refine isPoissonRandomMeasure_of_laplaceFunctional measurable_id fun f hf => ?_
    have hm := measurable_expNeg_lintegral measurable_id hf
    have hsplit (ξ : Measure X) :
        (ENNReal.expNeg (∫⁻ x, f x ∂id ξ) : ℝ≥0∞) =
          (ENNReal.expNeg (∫⁻ x, f x ∂ξ.restrict B) : ℝ≥0∞) *
            ENNReal.expNeg (∫⁻ x, f x ∂ξ.restrict Bᶜ) := by
      conv_lhs => rw [id_eq, ← Measure.restrict_add_restrict_compl (μ := ξ) hB]
      rw [lintegral_add_measure, ENNReal.expNeg_add, ENNReal.coe_mul]
    have hg := measurable_expNeg_lintegral (N := fun ξ : Measure X => ξ) measurable_id hf
    rw [laplaceFunctional_def, lintegral_withDensity_eq_lintegral_mul _
      (measurable_poissonLawDensityOn Λ hB hφ) hm]
    simp only [Pi.mul_apply, hsplit, poissonLawDensityOn, ← mul_assoc]
    have hmul := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
      ((hD.mul hg).comp hR.measurable) (hg.comp hRc.measurable)
      (hind.comp (hD.mul hg) hg)
    simp only [Pi.mul_apply, Function.comp_apply] at hmul
    have e1 : ∫⁻ ξ, D (ξ.restrict B) * (ENNReal.expNeg (∫⁻ x, f x ∂ξ.restrict B) : ℝ≥0∞) ∂π =
        ∫⁻ η, D η * (ENNReal.expNeg (∫⁻ x, f x ∂η) : ℝ≥0∞) ∂(Λ.restrict B).poissonLaw := by
      rw [← hRl]
      exact (lintegral_map (hD.mul hg) hR.measurable).symm
    have e2 : ∫⁻ ξ, (ENNReal.expNeg (∫⁻ x, f x ∂ξ.restrict Bᶜ) : ℝ≥0∞) ∂π =
        ∫⁻ η, (ENNReal.expNeg (∫⁻ x, f x ∂η) : ℝ≥0∞) ∂(Λ.restrict Bᶜ).poissonLaw := by
      rw [← hRcl]
      exact (lintegral_map hg hRc.measurable).symm
    rw [hmul, e1, e2]
    have h2 := laplaceFunctional_poissonLaw (Λ.restrict Bᶜ) hf
    have h3 := laplaceFunctional_poissonLaw ((Λ.restrict B).withDensity φ) hf
    rw [poissonLaw_withDensity_eq _ hφ hφ0 hφt, laplaceFunctional_def,
      lintegral_withDensity_eq_lintegral_mul _ hD (measurable_expNeg_lintegral measurable_id hf)]
      at h3
    rw [laplaceFunctional_def] at h2
    simp only [id_eq] at h2 h3
    rw [show (fun ξ => D ξ * (ENNReal.expNeg (∫⁻ x, f x ∂ξ) : ℝ≥0∞)) =
      D * fun ξ => (ENNReal.expNeg (∫⁻ x, f x ∂ξ) : ℝ≥0∞) from rfl, h3, h2,
      ← ENNReal.coe_mul, ← ENNReal.expNeg_add, ← lintegral_add_measure,
      ← withDensity_eq_restrict_add_restrict_compl hB h1]
  have := hP.hasLaw_poissonLaw.map_eq
  rw [Measure.map_id] at this
  exact this.symm

/-- **Girsanov theorem with a deterministic factor**, σ-finite intensity, measure form: if `φ = 1`
off `B` (with `Λ(B) < ∞`, `∫_B φ dΛ < ∞`) and `γ` sends `φΛ` to `Λ`, the image of
`Λ_φ^B · π` under `Γ : ξ ↦ γ_# ξ` is `π`. -/
theorem map_withDensity_poissonLawDensityOn (hφ : Measurable φ) (hφ0 : ∀ x, φ x ≠ 0)
    (hφt : ∀ x, φ x ≠ ∞) (hB : MeasurableSet B) (hΛB : Λ B ≠ ∞)
    (hφB : ∫⁻ x in B, φ x ∂Λ ≠ ∞) (h1 : ∀ x ∉ B, φ x = 1) {γ : X → X} (hγ : Measurable γ)
    (hmap : (Λ.withDensity φ).map γ = Λ) :
    (Λ.poissonLaw.withDensity (poissonLawDensityOn Λ B φ)).map (fun ξ => ξ.map γ) =
      Λ.poissonLaw := by
  have : SigmaFinite (Λ.withDensity φ) := SigmaFinite.withDensity_of_ne_top' hφt
  have : SigmaFinite ((Λ.withDensity φ).map γ) := by rw [hmap]; infer_instance
  rw [← poissonLaw_withDensity_eq_of_eq_one hφ hφ0 hφt hB hΛB hφB h1, map_poissonLaw _ hγ]
  exact poissonLaw_congr hmap

/-- **Girsanov theorem with a deterministic factor**, σ-finite intensity:
`E_π[f(Γξ) Λ_φ^B(ξ)] = E_π[f(ξ)]` for every measurable `f ≥ 0`. -/
theorem lintegral_comp_map_mul_poissonLawDensityOn (hφ : Measurable φ) (hφ0 : ∀ x, φ x ≠ 0)
    (hφt : ∀ x, φ x ≠ ∞) (hB : MeasurableSet B) (hΛB : Λ B ≠ ∞)
    (hφB : ∫⁻ x in B, φ x ∂Λ ≠ ∞) (h1 : ∀ x ∉ B, φ x = 1) {γ : X → X} (hγ : Measurable γ)
    (hmap : (Λ.withDensity φ).map γ = Λ) {f : Measure X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ξ, f (ξ.map γ) * poissonLawDensityOn Λ B φ ξ ∂Λ.poissonLaw =
      ∫⁻ ξ, f ξ ∂Λ.poissonLaw := by
  have hg : Measurable fun ξ : Measure X => f (ξ.map γ) := hf.comp (Measure.measurable_map γ hγ)
  conv_rhs => rw [← map_withDensity_poissonLawDensityOn hφ hφ0 hφt hB hΛB hφB h1 hγ hmap]
  rw [lintegral_map hf (Measure.measurable_map γ hγ),
    lintegral_withDensity_eq_lintegral_mul _ (measurable_poissonLawDensityOn Λ hB hφ) hg]
  exact lintegral_congr fun ξ => by simp only [Pi.mul_apply, mul_comm]

/-- **Girsanov theorem with a deterministic factor**, σ-finite intensity, for a Poisson random
measure `N` with intensity `Λ` on any probability space: `E_P[f(γ_# N) Λ_φ^B(N)] = E_P[f(N)]`. -/
theorem _root_.TauCeti.Probability.IsPoissonRandomMeasure.lintegral_comp_map_mul_poissonLawDensityOn
    {P : Measure Ω} {N : Ω → Measure X} (h : IsPoissonRandomMeasure P N Λ) (hφ : Measurable φ)
    (hφ0 : ∀ x, φ x ≠ 0) (hφt : ∀ x, φ x ≠ ∞) (hB : MeasurableSet B) (hΛB : Λ B ≠ ∞)
    (hφB : ∫⁻ x in B, φ x ∂Λ ≠ ∞) (h1 : ∀ x ∉ B, φ x = 1) {γ : X → X} (hγ : Measurable γ)
    (hmap : (Λ.withDensity φ).map γ = Λ) {f : Measure X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f ((N ω).map γ) * poissonLawDensityOn Λ B φ (N ω) ∂P = ∫⁻ ω, f (N ω) ∂P := by
  have hl := h.hasLaw_poissonLaw.map_eq
  have hg : Measurable fun ξ : Measure X => f (ξ.map γ) * poissonLawDensityOn Λ B φ ξ :=
    (hf.comp (Measure.measurable_map γ hγ)).mul (measurable_poissonLawDensityOn Λ hB hφ)
  rw [← lintegral_map hg h.measurable, ← lintegral_map hf h.measurable, hl]
  exact Measure.lintegral_comp_map_mul_poissonLawDensityOn hφ hφ0 hφt hB hΛB hφB h1 hγ
    hmap hf

end SigmaFinite

end MeasureTheory.Measure
