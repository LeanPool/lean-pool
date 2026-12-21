/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHConditionalGaussianMixture

/-! # CH conditional gaussian theta split -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
namespace PathLaws.DL

/-- The conditional high-event probability used to define Θ is measurable in
Corwin–Hammond Lemma 5.10, equation (44). -/
theorem ch_measurable_section_cond
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν]
    {G : Set (Ω × X)} (hG : MeasurableSet G) {T : Set X} (hT : MeasurableSet T) :
    Measurable (fun ω => cond ν ((fun x => (ω, x)) ⁻¹' G) T) := by
  have ha := measurable_measure_prodMk_left (ν := ν) hG
  have hb := measurable_measure_prodMk_left (ν := ν) (hG.inter (measurable_snd hT))
  simp only [cond_apply (measurable_prodMk_left hG)]
  -- Section masses of the graph and of its intersection with the tail.
  exact ha.inv.mul hb

/-- The set Θ in Corwin–Hammond Lemma 5.10, equation (44), is measurable. -/
theorem ch_measurableSet_theta
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν]
    {G : Set (Ω × X)} (hG : MeasurableSet G) {T : Set X} (hT : MeasurableSet T)
    (ε : ℝ≥0∞) :
    MeasurableSet {ω | cond ν ((fun x => (ω, x)) ⁻¹' G) T ≤ ε} :=
  measurableSet_le (ch_measurable_section_cond ν hG hT) measurable_const

/-- On Θ, the low and high parts give the conditional gap bound used in
Corwin–Hammond Lemma 5.10, equation (44). -/
theorem ch_section_gap_le_of_theta
    {X : Type*} [MeasurableSpace X] (ν : Measure X)
    (G E T : Set X) (ε : ℝ≥0∞)
    (hlow : cond ν G (E \ T) ≤ ε) (hhigh : cond ν G T ≤ ε) :
    cond ν G E ≤ 2 * ε := by
  calc
    cond ν G E ≤ cond ν G ((E \ T) ∪ T) :=
      measure_mono (by intro x hx; by_cases ht : x ∈ T <;> simp_all)
    _ ≤ cond ν G (E \ T) + cond ν G T := measure_union_le _ _
    _ ≤ ε + ε := add_le_add hlow hhigh
    _ = 2 * ε := (two_mul ε).symm


-- Integrating the section mass over an observation event gives its accepted mass.
private theorem ch_obs_mass
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure Ω) (ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {G : Set (Ω × X)} (hG : MeasurableSet G) {S : Set Ω} (hS : MeasurableSet S) :
    (μ.prod ν) (G ∩ Prod.fst ⁻¹' S) =
      ∫⁻ ω, S.indicator (fun ω => ν ((fun x => (ω, x)) ⁻¹' G)) ω ∂μ := by
  rw [Measure.prod_apply (hG.inter (measurable_fst hS))]
  apply lintegral_congr
  intro ω
  by_cases h : ω ∈ S <;> simp [h, preimage_inter, preimage_preimage]

-- The same calculation with a midpoint event identifies its accepted mass.
private theorem ch_obs_event_mass
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure Ω) (ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {G : Set (Ω × X)} (hG : MeasurableSet G) {S : Set Ω} (hS : MeasurableSet S)
    {E : Set X} (hE : MeasurableSet E) :
    (μ.prod ν) (G ∩ (Prod.fst ⁻¹' S ∩ Prod.snd ⁻¹' E)) =
      ∫⁻ ω, S.indicator (fun ω => ν (((fun x => (ω, x)) ⁻¹' G) ∩ E)) ω ∂μ := by
  rw [Measure.prod_apply (hG.inter ((measurable_fst hS).inter (measurable_snd hE)))]
  apply lintegral_congr
  intro ω
  by_cases h : ω ∈ S <;> simp [h, preimage_inter, preimage_preimage]

/-- The Θ-complement estimate in the Lean derivation of Corwin–Hammond
equation (44), including its page 38 bounds. `htail` is the abstract global
tail input; the paper supplies it by Lemma 5.9. -/
theorem ch_theta_compl_bound
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure Ω) (ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {G : Set (Ω × X)} (hG : MeasurableSet G)
    {T : Set X} (hT : MeasurableSet T) {ε : ℝ≥0∞} (hε0 : ε ≠ 0) (hεtop : ε ≠ ∞)
    (htail : cond (μ.prod ν) G (Prod.snd ⁻¹' T) ≤ ε * ε) :
    cond (μ.prod ν) G
      (Prod.fst ⁻¹' {ω | cond ν ((fun x => (ω, x)) ⁻¹' G) T ≤ ε}ᶜ) ≤ ε := by
  let S : Set Ω := {ω | cond ν ((fun x => (ω, x)) ⁻¹' G) T ≤ ε}ᶜ
  have hS : MeasurableSet S := (ch_measurableSet_theta ν hG hT ε).compl
  -- On the complement, multiply the section tail bound by acceptance mass.
  have hsection : ∀ ω, ε * S.indicator (fun ω => ν ((fun x => (ω, x)) ⁻¹' G)) ω ≤
      ν (((fun x => (ω, x)) ⁻¹' G) ∩ T) := by
    intro ω
    by_cases hω : ω ∈ S
    · have hs := measurable_prodMk_left (x := ω) hG
      have hcond : ε ≤ cond ν ((fun x => (ω, x)) ⁻¹' G) T := le_of_lt (by simpa [S] using hω)
      by_cases hz : ν ((fun x => (ω, x)) ⁻¹' G) = 0
      · simp [hω, hz, measure_inter_null_of_null_left _ hz]
      · rw [indicator_of_mem hω, ← cond_mul_eq_inter hs T ν]
        exact mul_le_mul_left hcond _
    · simp [hω]
  -- Integrate against the observation law and identify both product masses.
  have hmass : ε * (μ.prod ν) (G ∩ Prod.fst ⁻¹' S) ≤
      (μ.prod ν) (G ∩ Prod.snd ⁻¹' T) := by
    rw [ch_obs_mass μ ν hG hS, Measure.prod_apply (hG.inter (measurable_snd hT)),
      ← lintegral_const_mul' ε _ hεtop]
    apply lintegral_mono
    intro ω
    simpa only [preimage_inter, preimage_preimage, Function.comp_def, preimage_id'] using hsection ω
  -- Apply the common conditional-law normalizer to the mass inequality.
  have hweighted : ε * cond (μ.prod ν) G (Prod.fst ⁻¹' S) ≤ ε * ε := by
    calc
      ε * cond (μ.prod ν) G (Prod.fst ⁻¹' S) =
          ((μ.prod ν) G)⁻¹ * (ε * (μ.prod ν) (G ∩ Prod.fst ⁻¹' S)) := by
            rw [cond_apply hG]; ac_rfl
      _ ≤ ((μ.prod ν) G)⁻¹ * (μ.prod ν) (G ∩ Prod.snd ⁻¹' T) := mul_le_mul_right hmass _
      _ = cond (μ.prod ν) G (Prod.snd ⁻¹' T) := (cond_apply hG _ _).symm
      _ ≤ ε * ε := htail
  -- The positive finite threshold can be cancelled.
  have hc := mul_le_mul_right hweighted ε⁻¹
  simpa only [← mul_assoc, ENNReal.inv_mul_cancel hε0 hεtop, one_mul, S] using hc


/-- The Θ-part estimate in the Lean derivation of Corwin–Hammond equation (44),
including its page 38 bounds. `hlow` is the abstract section low-part bound
for the chosen `E`; for a fixed pair, the paper supplies it by Lemma 5.12. -/
theorem ch_theta_gap_bound
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure Ω) (ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {G : Set (Ω × X)} (hG : MeasurableSet G)
    {E T : Set X} (hE : MeasurableSet E) (hT : MeasurableSet T)
    {ε : ℝ≥0∞} (hεtop : ε ≠ ∞)
    (hlow : ∀ᵐ ω ∂μ, cond ν ((fun x => (ω, x)) ⁻¹' G) (E \ T) ≤ ε) :
    cond (μ.prod ν) G
      (Prod.fst ⁻¹' {ω | cond ν ((fun x => (ω, x)) ⁻¹' G) T ≤ ε} ∩
        Prod.snd ⁻¹' E) ≤ 2 * ε := by
  let S : Set Ω := {ω | cond ν ((fun x => (ω, x)) ⁻¹' G) T ≤ ε}
  have hS : MeasurableSet S := ch_measurableSet_theta ν hG hT ε
  have hfinite : 2 * ε ≠ ∞ := ENNReal.mul_ne_top (by simp) hεtop
  -- Bound each section on Θ, retaining its acceptance mass.
  have hsection : ∀ᵐ ω ∂μ,
      S.indicator (fun ω => ν (((fun x => (ω, x)) ⁻¹' G) ∩ E)) ω ≤
        (2 * ε) * ν ((fun x => (ω, x)) ⁻¹' G) := by
    filter_upwards [hlow] with ω hω
    by_cases hm : ω ∈ S
    · have hs := measurable_prodMk_left (x := ω) hG
      have hc := ch_section_gap_le_of_theta ν ((fun x => (ω, x)) ⁻¹' G) E T ε hω hm
      by_cases hz : ν ((fun x => (ω, x)) ⁻¹' G) = 0
      · simp [hm, hz, measure_inter_null_of_null_left _ hz]
      · rw [indicator_of_mem hm, ← cond_mul_eq_inter hs E ν]
        exact mul_le_mul_left hc _
    · simp [hm]
  -- Product integration turns the section estimate into an accepted mass bound.
  have hmass : (μ.prod ν) (G ∩ (Prod.fst ⁻¹' S ∩ Prod.snd ⁻¹' E)) ≤
      (2 * ε) * (μ.prod ν) G := by
    rw [ch_obs_event_mass μ ν hG hS hE, Measure.prod_apply hG,
      ← lintegral_const_mul' (2 * ε) _ hfinite]
    exact lintegral_mono_ae hsection
  -- Normalize by the graph mass, treating the null case separately.
  change cond (μ.prod ν) G (Prod.fst ⁻¹' S ∩ Prod.snd ⁻¹' E) ≤ 2 * ε
  by_cases hz : (μ.prod ν) G = 0
  · rw [cond_apply hG, hz]
    have hi : (μ.prod ν) (G ∩ (Prod.fst ⁻¹' S ∩ Prod.snd ⁻¹' E)) = 0 :=
      measure_inter_null_of_null_left _ hz
    simp only [hi, mul_zero, zero_le]
  · rw [cond_apply hG]
    calc
      _ ≤ ((μ.prod ν) G)⁻¹ * ((2 * ε) * (μ.prod ν) G) := mul_le_mul_right hmass _
      _ = 2 * ε := by
        rw [← mul_assoc, mul_comm ((μ.prod ν) G)⁻¹ (2 * ε), mul_assoc,
          ENNReal.inv_mul_cancel hz (measure_ne_top _ _), mul_one]


/-- The aggregate conditional gap estimate for the chosen `E`, from the Lean
derivation of Corwin–Hammond equation (44) and its page 38 bounds. The paper's
pairwise union and application to physical cut heights are separate steps. -/
theorem ch_cond_gap_bound
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure Ω) (ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {G : Set (Ω × X)} (hG : MeasurableSet G)
    {E T : Set X} (hE : MeasurableSet E) (hT : MeasurableSet T)
    {ε : ℝ≥0∞} (hε0 : ε ≠ 0) (hεtop : ε ≠ ∞)
    (hlow : ∀ᵐ ω ∂μ, cond ν ((fun x => (ω, x)) ⁻¹' G) (E \ T) ≤ ε)
    (htail : cond (μ.prod ν) G (Prod.snd ⁻¹' T) ≤ ε * ε) :
    cond (μ.prod ν) G (Prod.snd ⁻¹' E) ≤ 3 * ε := by
  let S : Set Ω := {ω | cond ν ((fun x => (ω, x)) ⁻¹' G) T ≤ ε}
  have hA1 : cond (μ.prod ν) G (Prod.fst ⁻¹' S ∩ Prod.snd ⁻¹' E) ≤ 2 * ε :=
    ch_theta_gap_bound μ ν hG hE hT hεtop hlow
  have hA2 : cond (μ.prod ν) G (Prod.fst ⁻¹' Sᶜ) ≤ ε :=
    ch_theta_compl_bound μ ν hG hT hε0 hεtop htail
  -- Split the gap according to Θ and its complement.
  calc
    cond (μ.prod ν) G (Prod.snd ⁻¹' E) ≤
        cond (μ.prod ν) G ((Prod.fst ⁻¹' S ∩ Prod.snd ⁻¹' E) ∪ Prod.fst ⁻¹' Sᶜ) :=
      measure_mono (by intro p hp; by_cases hpS : p.1 ∈ S <;> simp [hp, hpS])
    _ ≤ cond (μ.prod ν) G (Prod.fst ⁻¹' S ∩ Prod.snd ⁻¹' E) +
        cond (μ.prod ν) G (Prod.fst ⁻¹' Sᶜ) := measure_union_le _ _
    _ ≤ 2 * ε + ε := add_le_add hA1 hA2
    _ = (2 + 1) * ε := by rw [add_mul, one_mul]
    _ = 3 * ε := by norm_num

end PathLaws.DL
