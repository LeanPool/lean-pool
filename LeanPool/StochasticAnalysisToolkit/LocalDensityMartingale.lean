/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
public import Mathlib.Probability.Martingale.Convergence

/-!
# Local densities on a filtration and absolute continuity at infinity

Let `ℱ` be a filtration indexed by `ℕ` on a measurable space `(Ω, 𝓕)`, `μ` and `ρ` finite
measures, and `Λ n` nonnegative `ℱ n`-measurable functions with `ρ = Λ n · μ` on `ℱ n` for every
`n` (local densities). Then `Λ` is a `μ`-martingale, and if `ℱ` generates `𝓕`,

`ρ ≪ μ` on `𝓕` iff `Λ` is uniformly integrable,

in which case `ρ = Λ_∞ · μ` with `Λ_∞ = lim Λ n` the limit process. This is the martingale
criterion for absolute continuity used in Kakutani's theorem on infinite products.

## Main results

* `martingale_of_localDensity`: local densities form a martingale.
* `eq_withDensity_limitProcess_of_uniformIntegrable`: a uniformly integrable density martingale
  of a filtration generating the σ-algebra gives `ρ = Λ_∞ · μ`.
* `absolutelyContinuous_of_uniformIntegrable`, `uniformIntegrable_of_absolutelyContinuous`,
  `absolutelyContinuous_iff_uniformIntegrable`: `ρ ≪ μ` iff `Λ` is uniformly integrable.
* `uniformIntegrable_of_eventually_eq`: a density martingale that is constant after a time `K`
  is uniformly integrable.

## References

* S. Kakutani, *On equivalence of infinite product measures*, Ann. of Math. 49 (1948), 214–224,
  doi:10.2307/1969123.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ ρ : Measure Ω} {ℱ : Filtration ℕ mΩ}
  {Λ : ℕ → Ω → ℝ}

/-- A local density is integrable. -/
theorem integrable_of_localDensity [IsFiniteMeasure ρ]
    (hm : ∀ n, StronglyMeasurable[ℱ n] (Λ n)) (hnn : ∀ n ω, 0 ≤ Λ n ω)
    (hρ : ∀ n s, MeasurableSet[ℱ n] s → ρ s = ∫⁻ x in s, ENNReal.ofReal (Λ n x) ∂μ) (n : ℕ) :
    Integrable (Λ n) μ := by
  have h := hρ n Set.univ .univ
  rw [Measure.restrict_univ] at h
  have hi := integrable_toReal_of_lintegral_ne_top
    ((hm n).mono (ℱ.le n)).measurable.ennreal_ofReal.aemeasurable (h ▸ measure_ne_top ρ _)
  refine hi.congr (.of_forall fun x ↦ ?_)
  exact ENNReal.toReal_ofReal (hnn n x)

/-- The integral of a local density over an event of `ℱ n` is the `ρ`-measure of the event. -/
theorem setIntegral_localDensity (hm : ∀ n, StronglyMeasurable[ℱ n] (Λ n))
    (hnn : ∀ n ω, 0 ≤ Λ n ω)
    (hρ : ∀ n s, MeasurableSet[ℱ n] s → ρ s = ∫⁻ x in s, ENNReal.ofReal (Λ n x) ∂μ) {n : ℕ}
    {s : Set Ω} (hs : MeasurableSet[ℱ n] s) :
    ∫ x in s, Λ n x ∂μ = ρ.real s := by
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall (hnn n))
    ((hm n).mono (ℱ.le n)).aestronglyMeasurable, ← hρ n s hs, measureReal_def]

variable [IsFiniteMeasure μ] [IsFiniteMeasure ρ]

/-- **Local densities form a martingale.** If `ρ = Λ n · μ` on `ℱ n` for every `n`, then `Λ` is a
martingale with respect to `ℱ` under `μ`. -/
theorem martingale_of_localDensity (hm : ∀ n, StronglyMeasurable[ℱ n] (Λ n))
    (hnn : ∀ n ω, 0 ≤ Λ n ω)
    (hρ : ∀ n s, MeasurableSet[ℱ n] s → ρ s = ∫⁻ x in s, ENNReal.ofReal (Λ n x) ∂μ) :
    Martingale Λ ℱ μ := by
  refine ⟨hm, fun {i j} hij ↦ ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le i)
    (integrable_of_localDensity hm hnn hρ j)
    (fun s _ _ ↦ (integrable_of_localDensity hm hnn hρ i).integrableOn)
    (fun s hs _ ↦ ?_) (hm i).aestronglyMeasurable).symm
  rw [setIntegral_localDensity hm hnn hρ hs, setIntegral_localDensity hm hnn hρ (ℱ.mono hij s hs)]

/-- **Uniform integrability gives a density on `F_∞`.** If `ρ = Λ n · μ` on `ℱ n` for every `n`,
the filtration generates the σ-algebra and `Λ` is uniformly integrable, then `ρ` has density
`Λ_∞ = lim Λ n` (the limit process) with respect to `μ`. -/
theorem eq_withDensity_limitProcess_of_uniformIntegrable
    (hgen : ⨆ n, ℱ n = mΩ) (hm : ∀ n, StronglyMeasurable[ℱ n] (Λ n))
    (hnn : ∀ n ω, 0 ≤ Λ n ω)
    (hρ : ∀ n s, MeasurableSet[ℱ n] s → ρ s = ∫⁻ x in s, ENNReal.ofReal (Λ n x) ∂μ)
    (hUI : UniformIntegrable Λ 1 μ) :
    ρ = μ.withDensity fun x ↦ ENNReal.ofReal (ℱ.limitProcess Λ μ x) := by
  have hmart := martingale_of_localDensity hm hnn hρ
  set g := ℱ.limitProcess Λ μ
  have hgint : Integrable g μ :=
    (Filtration.memLp_limitProcess_of_eLpNorm_bdd hUI.aestronglyMeasurable
      hUI.iSup_eLpNorm_lt (by simp)).integrable le_rfl
  have hg0 : 0 ≤ᵐ[μ] g := by
    filter_upwards [hmart.submartingale.ae_tendsto_limitProcess hUI.iSup_eLpNorm_lt] with x hx
    exact ge_of_tendsto' hx fun n ↦ hnn n x
  have hset : ∀ n s, MeasurableSet[ℱ n] s → ρ s = μ.withDensity (fun x ↦ ENNReal.ofReal (g x)) s :=
    by
    intro n s hs
    rw [withDensity_apply _ (ℱ.le n s hs), ← ofReal_integral_eq_lintegral_ofReal
      hgint.integrableOn (ae_restrict_of_ae hg0), ← setIntegral_condExp (ℱ.le n) hgint hs,
      ← setIntegral_congr_ae (ℱ.le n s hs) ?_, setIntegral_localDensity hm hnn hρ hs,
      measureReal_def, ENNReal.ofReal_toReal (measure_ne_top ρ s)]
    filter_upwards [hmart.ae_eq_condExp_limitProcess hUI n] with x hx _
    exact hx
  have hpi : IsPiSystem {s | ∃ n, MeasurableSet[ℱ n] s} := by
    rw [Set.ofPred_exists]
    exact isPiSystem_iUnion_of_monotone _ (fun n ↦ (ℱ n).isPiSystem_measurableSet)
      fun _ _ ↦ ℱ.mono
  refine ext_of_generate_finite _ (hgen.symm.trans (MeasurableSpace.measurableSpace_iSup_eq _))
    hpi (fun s ⟨n, hs⟩ ↦ hset n s hs) (hset 0 _ .univ)

/-- **Uniform integrability implies absolute continuity on `F_∞`.** -/
theorem absolutelyContinuous_of_uniformIntegrable
    (hgen : ⨆ n, ℱ n = mΩ) (hm : ∀ n, StronglyMeasurable[ℱ n] (Λ n))
    (hnn : ∀ n ω, 0 ≤ Λ n ω)
    (hρ : ∀ n s, MeasurableSet[ℱ n] s → ρ s = ∫⁻ x in s, ENNReal.ofReal (Λ n x) ∂μ)
    (hUI : UniformIntegrable Λ 1 μ) : ρ ≪ μ := by
  rw [eq_withDensity_limitProcess_of_uniformIntegrable hgen hm hnn hρ hUI]
  exact withDensity_absolutelyContinuous _ _

/-- **Absolute continuity on `F_∞` implies uniform integrability**: if `ρ ≪ μ`, the local
densities are the conditional expectations `E_μ[dρ/dμ | ℱ n]`, a uniformly integrable family. -/
theorem uniformIntegrable_of_absolutelyContinuous (hm : ∀ n, StronglyMeasurable[ℱ n] (Λ n))
    (hnn : ∀ n ω, 0 ≤ Λ n ω)
    (hρ : ∀ n s, MeasurableSet[ℱ n] s → ρ s = ∫⁻ x in s, ENNReal.ofReal (Λ n x) ∂μ)
    (hac : ρ ≪ μ) : UniformIntegrable Λ 1 μ := by
  refine ((Measure.integrable_toReal_rnDeriv (μ := ρ) (ν := μ)).uniformIntegrable_condExp
    ℱ.le).ae_eq fun n ↦ ?_
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le n) Measure.integrable_toReal_rnDeriv
    (fun s _ _ ↦ (integrable_of_localDensity hm hnn hρ n).integrableOn) (fun s hs _ ↦ ?_)
    (hm n).aestronglyMeasurable).symm
  rw [setIntegral_localDensity hm hnn hρ hs, Measure.setIntegral_toReal_rnDeriv hac]

/-- **Martingale criterion for absolute continuity**: given local densities `Λ n` of `ρ` with
respect to `μ` on a filtration generating the σ-algebra, `ρ ≪ μ` iff `Λ` is uniformly
integrable. -/
theorem absolutelyContinuous_iff_uniformIntegrable
    (hgen : ⨆ n, ℱ n = mΩ) (hm : ∀ n, StronglyMeasurable[ℱ n] (Λ n))
    (hnn : ∀ n ω, 0 ≤ Λ n ω)
    (hρ : ∀ n s, MeasurableSet[ℱ n] s → ρ s = ∫⁻ x in s, ENNReal.ofReal (Λ n x) ∂μ) :
    ρ ≪ μ ↔ UniformIntegrable Λ 1 μ :=
  ⟨uniformIntegrable_of_absolutelyContinuous hm hnn hρ,
    absolutelyContinuous_of_uniformIntegrable hgen hm hnn hρ⟩

/-- A density martingale which is constant after time `K` is uniformly integrable: it is the
family of conditional expectations of `Λ K`. -/
theorem uniformIntegrable_of_eventually_eq (hm : ∀ n, StronglyMeasurable[ℱ n] (Λ n))
    (hnn : ∀ n ω, 0 ≤ Λ n ω)
    (hρ : ∀ n s, MeasurableSet[ℱ n] s → ρ s = ∫⁻ x in s, ENNReal.ofReal (Λ n x) ∂μ) {K : ℕ}
    (hK : ∀ n, K ≤ n → Λ n = Λ K) : UniformIntegrable Λ 1 μ := by
  have hmart := martingale_of_localDensity hm hnn hρ
  refine ((integrable_of_localDensity hm hnn hρ K).uniformIntegrable_condExp ℱ.le).ae_eq
    fun n ↦ ?_
  rcases le_total n K with h | h
  · exact hmart.condExp_ae_eq h
  · rw [hK n h, condExp_of_stronglyMeasurable (ℱ.le n) ((hm K).mono (ℱ.mono h))
      (integrable_of_localDensity hm hnn hρ K)]


end ProbabilityTheory
