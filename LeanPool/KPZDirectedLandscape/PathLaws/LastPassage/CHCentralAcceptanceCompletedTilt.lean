/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHCentralAcceptanceTilt

/-! # CH central acceptance completed tilt -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace PathLaws.DL

/-- Lean's completed-measure extension of `ch_central_acceptance_tilt`, the
auxiliary identity used for Corwin–Hammond Lemma 5.15. The literal section
weights agree `μ`-almost everywhere with the weights of a measurable
representative. The conditioned product marginal and its density formula
are equal as measures. Positive mass gives probability conditioning and
zero mass gives the zero-measure identity. The physical bridge law is a
separate application. -/
theorem ch_central_acceptance_completed_tilt
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure Ω) (ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {G : Set (Ω × X)} (hG : NullMeasurableSet G (μ.prod ν)) :
    let a : Ω → ℝ≥0∞ := fun ω => ν (Prod.mk ω ⁻¹' G)
    let Z : ℝ≥0∞ := (μ.prod ν) G
    AEMeasurable a μ ∧ Z = ∫⁻ ω, a ω ∂μ ∧
      (cond (μ.prod ν) G).map Prod.fst = μ.withDensity (fun ω => Z⁻¹ * a ω) := by
  classical
  let a : Ω → ℝ≥0∞ := fun ω => ν (Prod.mk ω ⁻¹' G)
  let Z : ℝ≥0∞ := (μ.prod ν) G
  change AEMeasurable a μ ∧ Z = ∫⁻ ω, a ω ∂μ ∧
    (cond (μ.prod ν) G).map Prod.fst = μ.withDensity (fun ω => Z⁻¹ * a ω)
  obtain ⟨H, hH, hGH⟩ := hG
  let b : Ω → ℝ≥0∞ := fun ω => ν (Prod.mk ω ⁻¹' H)
  let W : ℝ≥0∞ := (μ.prod ν) H
  have hborel := ch_central_acceptance_tilt μ ν hH
  change Measurable b ∧ W = ∫⁻ ω, b ω ∂μ ∧
    (cond (μ.prod ν) H).map Prod.fst = μ.withDensity (fun ω => W⁻¹ * b ω) at hborel
  rcases hborel with ⟨hb, hW, htilt⟩
  have hsections : ∀ᵐ ω ∂μ, Prod.mk ω ⁻¹' G =ᵐ[ν] Prod.mk ω ⁻¹' H :=
    Measure.ae_ae_of_ae_prod hGH
  have hab : a =ᵐ[μ] b := by
    filter_upwards [hsections] with ω hω
    change ν (Prod.mk ω ⁻¹' G) = ν (Prod.mk ω ⁻¹' H)
    exact measure_congr hω
  have hZ : Z = W := by
    exact measure_congr hGH
  have ha : AEMeasurable a μ := hb.aemeasurable.congr hab.symm
  have hint : Z = ∫⁻ ω, a ω ∂μ := by
    rw [hZ, hW]
    exact lintegral_congr_ae hab.symm
  have hcond : cond (μ.prod ν) G = cond (μ.prod ν) H := by
    rw [ProbabilityTheory.cond, ProbabilityTheory.cond,
      measure_congr hGH, Measure.restrict_congr_set hGH]
  have htilt' : (cond (μ.prod ν) G).map Prod.fst =
      μ.withDensity (fun ω => Z⁻¹ * b ω) := by
    rw [hcond, htilt, hZ]
  have hdensity : μ.withDensity (fun ω => Z⁻¹ * b ω) =
      μ.withDensity (fun ω => Z⁻¹ * a ω) := by
    apply withDensity_congr_ae
    filter_upwards [hab] with ω hω
    exact congrArg (fun q : ℝ≥0∞ => Z⁻¹ * q) hω.symm
  exact ⟨ha, hint, htilt'.trans hdensity⟩

end PathLaws.DL
