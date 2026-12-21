/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.ScalarLaws.IsCompactC1Test
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.ScalarLaws.SatisfiesGammaSteinIdentity
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.ScalarLaws.WeightedLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.ScalarLaws.CoordinateDomain
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.ScalarLaws.ProductTest
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.ScalarLaws.CoordinateComplement
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.WithDensityFinite
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.HasLaw

/-! # Scalar laws aux -/

@[expose] public section

/-! Gamma-density integrability for H `lem:int_Gamma`, `XYconv`, and smooth
cutoffs for the compact product-test argument in Z `rem:Stein-operators`. -/

open Set MeasureTheory ProbabilityTheory
open BigOperators ENNReal NNReal

namespace PathLaws

/-- The positive shape/rate Gamma density is integrable. This is the
normalization step used in H `lem:int_Gamma` and the moments in H `XYconv`. -/
theorem integrable_gammaPDFReal (a r : ℝ) (ha : 0 < a) (hr : 0 < r) :
    Integrable (gammaPDFReal a r) := by
  -- The normalized nonnegative density has finite integral.
  have ht := integrable_toReal_of_lintegral_ne_top
    ((measurable_gammaPDFReal a r).ennreal_ofReal.aemeasurable (μ := volume))
    ((lintegral_gammaPDF_eq_one ha hr).trans_ne ENNReal.one_ne_top)
  simpa only [gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha hr _)] using ht

example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Set E) (f : E → ℝ) :
    is_compact_c1_test U f ↔
      ContDiff ℝ 1 f ∧ HasCompactSupport f ∧ tsupport f ⊆ U := Iff.rfl

example (ν : Measure ℝ) (a r : ℝ) :
    satisfies_gamma_stein_identity ν a r ↔
      ∀ f : ℝ → ℝ, is_compact_c1_test (Ioi 0) f →
        Integrable (fun g => g * deriv f g + (a - r * g) * f g) ν ∧
          (∫ g, g * deriv f g + (a - r * g) * f g ∂ν) = 0 := Iff.rfl

example {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) (X : Ω → S) (w : Ω → ℝ≥0)
    (hX : AEMeasurable X P) (hw : AEMeasurable w P) :
    weightedLaw P X w hX hw =
      (P.withDensity (fun ω => (w ω : ℝ≥0∞))).map X := rfl

example {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) (X : Ω → S) (w : Ω → ℝ≥0)
    (hX : AEMeasurable X P) :
    AEMeasurable X (P.withDensity (fun ω => (w ω : ℝ≥0∞))) :=
  hX.mono_ac (withDensity_absolutelyContinuous P _)

example {ι : Type*} (U : ι → Set ℝ) (x : ι → ℝ) :
    x ∈ coordinateDomain U ↔ ∀ i, x i ∈ U i := Iff.rfl

example {ι : Type*} [Fintype ι] (f : ι → ℝ → ℝ) (x : ι → ℝ) :
    productTest f x = ∏ i, f i (x i) := rfl

example {E : Type*} {n : ℕ} (j : Fin n) (z : E × (Fin n → ℝ)) :
    coordinateComplement j z =
      (z.1, fun i : {i : Fin n // i ≠ j} => z.2 i.1) := rfl


/-- Smooth compact cutoffs between compact and open sets, used in the
approximation step of Z `rem:Stein-operators`. -/
theorem exists_compact_c1_cutoff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K U : Set E} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ f : E → ℝ, ContDiff ℝ 1 f ∧ HasCompactSupport f ∧ tsupport f ⊆ U ∧
      (∀ x, f x ∈ Icc 0 1) ∧ ∀ x ∈ K, f x = 1 := by
  -- Insert a relatively compact open neighborhood before choosing the cutoff.
  obtain ⟨V, hV, hKV, hVU, hVc⟩ :=
    exists_open_between_and_isCompact_closure hK hU hKU
  obtain ⟨f, hfd, hfr, hfs, hfK⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := 1) hV hK.isClosed hKV
  refine ⟨f, hfd, ?_, ?_, fun x => hfr (mem_range_self x), fun x hx => (hfK x).mp hx⟩
  · change IsCompact (closure (Function.support f))
    rw [hfs]
    exact hVc
  · change closure (Function.support f) ⊆ U
    rw [hfs]
    exact hVU

/-- Nonnegative compact smooth tests determine finite measures concentrated on an
open domain, the single-block approximation in Z `rem:Stein-operators`. -/
theorem measure_eq_of_nonneg_compact_c1_integrals
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (U : Set E) (hU : IsOpen U)
    (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ᵐ x ∂μ, x ∈ U) (hν : ∀ᵐ x ∂ν, x ∈ U)
    (ht : ∀ f : E → ℝ, ContDiff ℝ 1 f → HasCompactSupport f → tsupport f ⊆ U →
      (∀ x, 0 ≤ f x) → Integrable f μ ∧ Integrable f ν ∧
        (∫ x, f x ∂μ) = ∫ x, f x ∂ν) : μ = ν := by
  -- Inner regularity and compact smooth cutoffs compare open sets.
  have hle : ∀ (ρ σ : Measure E) [IsFiniteMeasure ρ] [IsFiniteMeasure σ],
      (∀ f : E → ℝ, ContDiff ℝ 1 f → HasCompactSupport f → tsupport f ⊆ U →
        (∀ x, 0 ≤ f x) → Integrable f ρ ∧ Integrable f σ ∧
          (∫ x, f x ∂ρ) = ∫ x, f x ∂σ) →
      ∀ O : Set E, IsOpen O → O ⊆ U → ρ O ≤ σ O := by
    intro ρ σ _ _ ht O hO hOU
    rw [hO.measure_eq_iSup_isCompact ρ]
    refine iSup_le fun K => iSup_le fun hKO => iSup_le fun hK => ?_
    obtain ⟨f, hfd, hfc, hfs, hfr, hfK⟩ := exists_compact_c1_cutoff hK hO hKO
    have hfn : ∀ x, 0 ≤ f x := fun x => (hfr x).1
    obtain ⟨hiρ, hiσ, heq⟩ := ht f hfd hfc (hfs.trans hOU) hfn
    calc
      ρ K = ∫⁻ x, K.indicator 1 x ∂ρ := (lintegral_indicator_one hK.measurableSet).symm
      _ ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂ρ := by
        apply lintegral_mono
        intro x
        by_cases hx : x ∈ K
        · simp only [indicator_of_mem hx, Pi.one_apply, hfK x hx, ENNReal.ofReal_one, le_refl]
        · simp only [indicator_of_notMem hx, zero_le]
      _ = ∫⁻ x, ENNReal.ofReal (f x) ∂σ := by
        rw [← ofReal_integral_eq_lintegral_ofReal hiρ (.of_forall hfn),
          ← ofReal_integral_eq_lintegral_ofReal hiσ (.of_forall hfn), heq]
      _ ≤ ∫⁻ x, O.indicator 1 x ∂σ := by
        apply lintegral_mono
        intro x
        by_cases hx : x ∈ O
        · simpa only [indicator_of_mem hx, Pi.one_apply, ENNReal.ofReal_le_one] using (hfr x).2
        · have hf0 : f x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hfs h))
          simp only [indicator_of_notMem hx, hf0, ENNReal.ofReal_zero, le_refl]
      _ = σ O := lintegral_indicator_one hO.measurableSet
  have hopen : ∀ O : Set E, IsOpen O → μ O = ν O := by
    intro O hO
    have hr : ∀ (ρ : Measure E), (∀ᵐ x ∂ρ, x ∈ U) → ρ O = ρ (O ∩ U) := by
      intro ρ hρ
      apply measure_congr
      filter_upwards [hρ] with x hx
      exact propext ⟨fun ho => ⟨ho, hx⟩, fun ho => ho.1⟩
    rw [hr μ hμ, hr ν hν]
    refine le_antisymm (hle μ ν ht _ (hO.inter hU) inter_subset_right) ?_
    refine hle ν μ (fun f hd hc hs hn => ?_) _ (hO.inter hU) inter_subset_right
    obtain ⟨hμf, hνf, heq⟩ := ht f hd hc hs hn
    exact ⟨hνf, hμf, heq.symm⟩
  exact ext_of_generate_finite {s : Set E | IsOpen s}
    BorelSpace.measurable_eq isPiSystem_isOpen hopen (hopen univ isOpen_univ)


/-- Weighted coordinate laws commute with measurable changes of variables,
used for the coordinate complements in Z `rem:Stein-operators`. -/
theorem weightedLaw_map_comp {Ω S T : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace T]
    (μ : Measure Ω) (F : Ω → S) (X : S → T) (w : S → ℝ≥0)
    (hF : Measurable F) (hX : Measurable X) (hw : Measurable w) :
    weightedLaw (μ.map F) X w hX.aemeasurable hw.aemeasurable =
      weightedLaw μ (X ∘ F) (w ∘ F) (hX.comp hF).aemeasurable
        (hw.comp hF).aemeasurable := by
  ext B hB
  unfold weightedLaw
  rw [Measure.map_apply hX hB, Measure.map_apply (hX.comp hF) hB,
    withDensity_apply _ (hX hB), withDensity_apply _ ((hX.comp hF) hB),
    setLIntegral_map (hX hB) hw.coe_nnreal_ennreal hF]
  rfl

/-! ## Weighted finite measures: Z `rem:Stein-operators` -/

/-- An integrable nonnegative weight gives a finite measure, including mass
zero. Z's nonnegative compact tests are bounded, hence integrable. -/
theorem isFiniteMeasure_weightedLaw_provider
    {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) (X : Ω → S) (w : Ω → ℝ≥0)
    (hX : AEMeasurable X P)
    (hw : Integrable (fun ω => (w ω : ℝ)) P) :
    IsFiniteMeasure
      (weightedLaw P X w hX (aemeasurable_coe_nnreal_real_iff.mp hw.aemeasurable)) := by
  -- Integrability makes the density measure finite; pushforward preserves finiteness.
  have hmass := lintegral_coe_eq_integral w hw
  let : IsFiniteMeasure (P.withDensity (fun ω => (w ω : ℝ≥0∞))) :=
    isFiniteMeasure_withDensity (by rw [hmass]; exact ENNReal.ofReal_ne_top)
  unfold weightedLaw
  infer_instance

/-- The weighted mass is the expectation of the weight. Measurability of
the coordinate follows from Z's finite-dimensional random variables. -/
theorem weightedLaw_univ_provider
    {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) (X : Ω → S) (w : Ω → ℝ≥0)
    (hX : AEMeasurable X P) (hw : Integrable (fun ω => (w ω : ℝ)) P) :
    weightedLaw P X w hX (aemeasurable_coe_nnreal_real_iff.mp hw.aemeasurable) univ =
      ENNReal.ofReal (∫ ω, (w ω : ℝ) ∂P) := by
  -- Pushforward retains total mass, and the density mass is the weight integral.
  unfold weightedLaw
  rw [Measure.map_apply_of_aemeasurable
    (hX.mono_ac (withDensity_absolutelyContinuous P _)) MeasurableSet.univ]
  rw [preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact lintegral_coe_eq_integral w hw

/-- A zero-mass weighted coordinate law is zero, so Z's factorization never
requires dividing by a possibly zero expectation. -/
theorem weightedLaw_eq_zero_of_integral_eq_zero_provider
    {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) (X : Ω → S) (w : Ω → ℝ≥0)
    (hX : AEMeasurable X P)
    (hw : Integrable (fun ω => (w ω : ℝ)) P)
    (hzero : (∫ ω, (w ω : ℝ) ∂P) = 0) :
    weightedLaw P X w hX (aemeasurable_coe_nnreal_real_iff.mp hw.aemeasurable) = 0 := by
  -- Zero total weighted mass identifies the zero measure without normalization.
  apply Measure.measure_univ_eq_zero.mp
  rw [weightedLaw_univ_provider P X w hX hw, hzero, ENNReal.ofReal_zero]

/-- Integrability transfers between weighted laws and weighted expectations.
This is the integral-domain adapter in Z `rem:Stein-operators`. -/
theorem integrable_weightedLaw_iff_provider
    {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) (X : Ω → S) (w : Ω → ℝ≥0)
    (hX : AEMeasurable X P) (hw : AEMeasurable w P) (f : S → ℝ)
    (hf : AEStronglyMeasurable f (weightedLaw P X w hX hw)) :
    Integrable f (weightedLaw P X w hX hw) ↔
      Integrable (fun ω => (w ω : ℝ) * f (X ω)) P := by
  -- First pull back along the coordinate, then absorb the nonnegative density.
  have hXw := hX.mono_ac (withDensity_absolutelyContinuous P (fun ω => (w ω : ℝ≥0∞)))
  rw [weightedLaw, integrable_map_measure hf hXw]
  simpa only [NNReal.smul_def, smul_eq_mul, Function.comp_def] using
    (integrable_withDensity_iff_integrable_smul₀ hw (g := fun ω => f (X ω)))

/-- The guarded expectation identity for a weighted coordinate law, used
to apply the scalar Stein characterization in Z `rem:Stein-operators`. -/
theorem integral_weightedLaw_provider
    {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) (X : Ω → S) (w : Ω → ℝ≥0)
    (hX : AEMeasurable X P) (hw : AEMeasurable w P) (f : S → ℝ)
    (hf : Integrable f (weightedLaw P X w hX hw)) :
    Integrable (fun ω => (w ω : ℝ) * f (X ω)) P ∧
      (∫ x, f x ∂weightedLaw P X w hX hw) = ∫ ω, (w ω : ℝ) * f (X ω) ∂P := by
  -- The domain and value identities use the same density and pushforward.
  have hint := (integrable_weightedLaw_iff_provider P X w hX hw f hf.aestronglyMeasurable).mp hf
  refine ⟨hint, ?_⟩
  unfold weightedLaw at hf ⊢
  rw [integral_map (hX.mono_ac (withDensity_absolutelyContinuous P _)) hf.aestronglyMeasurable]
  simpa only [NNReal.smul_def, smul_eq_mul] using
    (integral_withDensity_eq_integral_smul₀ hw (fun ω => f (X ω)))

/-- Compact tests of a complement identify a product law from weighted scalar
laws. In Z, `E` is the finite collection of other real/positive coordinates;
its domain is open, and the weighted scalar characterization supplies the
displayed equality even when the weight has mass zero. -/
theorem eq_prod_of_compact_weighted_laws_aux
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (U : Set E) (V : Set ℝ) (hU : IsOpen U) (hV : IsOpen V)
    (μ : Measure (E × ℝ)) [IsFiniteMeasure μ]
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ z ∂μ, z.1 ∈ U ∧ z.2 ∈ V) (hν : ∀ᵐ x ∂ν, x ∈ V)
    (hweighted : ∀ (h : E → ℝ) (hh : is_compact_c1_test U h),
      (∀ x, 0 ≤ h x) →
      Integrable (fun z => h z.1) μ ∧
        weightedLaw μ Prod.snd (fun z => Real.toNNReal (h z.1))
          measurable_snd.aemeasurable
          (hh.1.continuous.comp continuous_fst).measurable.aemeasurable.real_toNNReal =
          ENNReal.ofReal (∫ z, h z.1 ∂μ) • ν) :
    μ = (μ.map Prod.fst).prod ν := by
  -- Identify the upper marginal on each measurable lower-coordinate slice.
  have hslices : ∀ B : Set ℝ, MeasurableSet B →
      (μ.restrict (Prod.snd ⁻¹' B)).map Prod.fst = (ν B) • μ.map Prod.fst := by
    intro B hB
    have hνB : ν B = ν (B ∩ V) := by
      rw [← Measure.restrict_apply' hV.measurableSet, Measure.restrict_eq_self_of_ae_mem hν]
    let : IsFiniteMeasure ((ν B) • μ.map Prod.fst) := ⟨by
      simp only [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top (hνB.symm ▸ measure_lt_top ν (B ∩ V)) (measure_lt_top _ _)⟩
    have hpre : MeasurableSet (Prod.snd ⁻¹' B : Set (E × ℝ)) :=
      measurable_snd hB
    have hu : ∀ᵐ x ∂μ.map Prod.fst, x ∈ U :=
      (ae_map_iff measurable_fst.aemeasurable hU.measurableSet).mpr
        (hμ.mono (fun _ hz => hz.1))
    apply measure_eq_of_nonneg_compact_c1_integrals U hU
    · exact (ae_map_iff measurable_fst.aemeasurable hU.measurableSet).mpr
        (ae_restrict_of_ae (hμ.mono (fun _ hz => hz.1)))
    · exact (Measure.smul_absolutelyContinuous : (ν B) • μ.map Prod.fst ≪ μ.map Prod.fst).ae_le hu
    · intro h hd hc hs hn
      have hh : is_compact_c1_test U h := ⟨hd, hc, hs⟩
      obtain ⟨hhi, hweq⟩ := hweighted h hh hn
      have hhm : Integrable h (μ.map Prod.fst) :=
        (integrable_map_measure hd.continuous.aestronglyMeasurable
          measurable_fst.aemeasurable).mpr hhi
      have hhr : Integrable h ((μ.restrict (Prod.snd ⁻¹' B)).map Prod.fst) :=
        (integrable_map_measure hd.continuous.aestronglyMeasurable
          measurable_fst.aemeasurable).mpr hhi.integrableOn
      refine ⟨hhr, hhm.smul_measure (measure_ne_top ν B), ?_⟩
      have hwreal : Integrable (fun z => (Real.toNNReal (h z.1) : ℝ)) μ := by
        simpa only [Real.coe_toNNReal _ (hn _)] using hhi
      let : IsFiniteMeasure (weightedLaw μ Prod.snd (fun z => Real.toNNReal (h z.1))
          measurable_snd.aemeasurable
          (hd.continuous.comp continuous_fst).measurable.aemeasurable.real_toNNReal) :=
        isFiniteMeasure_weightedLaw_provider μ Prod.snd _ measurable_snd.aemeasurable hwreal
      have htest := (integral_weightedLaw_provider μ Prod.snd
        (fun z => Real.toNNReal (h z.1)) measurable_snd.aemeasurable
        (hd.continuous.comp continuous_fst).measurable.aemeasurable.real_toNNReal
        (B.indicator (1 : ℝ → ℝ)) ((integrable_const 1).indicator hB)).2
      have hid : (fun z : E × ℝ =>
          (Real.toNNReal (h z.1) : ℝ) * B.indicator (1 : ℝ → ℝ) z.2) =
          (Prod.snd ⁻¹' B).indicator (fun z => h z.1) := by
        funext z
        by_cases hz : z.2 ∈ B
        · simp only [indicator_of_mem hz, indicator_of_mem (show z ∈ Prod.snd ⁻¹' B from hz),
          Pi.one_apply, mul_one,
            Real.coe_toNNReal _ (hn _)]
        · simp only [indicator_of_notMem hz, indicator_of_notMem (show z ∉ Prod.snd ⁻¹' B from hz),
          mul_zero]
      rw [hid, integral_indicator hpre] at htest
      rw [hweq, integral_smul_measure, integral_indicator_one hB,
        ENNReal.toReal_ofReal (integral_nonneg (μ := μ) (fun z : E × ℝ => hn z.1))] at htest
      rw [integral_map measurable_fst.aemeasurable hhr.aestronglyMeasurable,
        integral_smul_measure, integral_map measurable_fst.aemeasurable hhm.aestronglyMeasurable]
      exact htest.symm.trans (by simp only [smul_eq_mul, measureReal_def]; exact mul_comm _ _)
  -- Equality on measurable rectangles gives the full product law.
  apply Measure.ext_prod
  intro A B hA hB
  have heq := congrArg (fun ρ : Measure E => ρ A) (hslices B hB)
  rw [Measure.map_apply measurable_fst hA, Measure.restrict_apply (measurable_fst hA),
    smul_apply, smul_eq_mul] at heq
  rw [Measure.prod_prod, ← mul_comm (ν B)]
  exact heq





/-- Compact Gamma Stein tests are integrable for every finite measure,
without a moment assumption, as required in Z `rem:Stein-operators`. -/
theorem integrable_gamma_stein_test (ν : Measure ℝ) [IsFiniteMeasure ν]
    (a r : ℝ) (f : ℝ → ℝ) (hf : is_compact_c1_test (Ioi 0) f) :
    Integrable (fun g => g * deriv f g + (a - r * g) * f g) ν := by
  have hc : Continuous (fun g => g * deriv f g + (a - r * g) * f g) :=
    (continuous_id.mul (hf.1.continuous_deriv le_rfl)).add
      ((continuous_const.sub (continuous_const.mul continuous_id)).mul hf.1.continuous)
  have hs : HasCompactSupport (fun g => g * deriv f g + (a - r * g) * f g) :=
    (hf.2.1.deriv.mul_left).add hf.2.1.mul_left
  exact hc.integrable_of_hasCompactSupport hs


/-- A continuous compact test of zero integral on the positive half-line has
a compact continuously differentiable primitive there. This is the primitive
construction for the Gamma Stein equation in Z `rem:Stein-operators`. -/
theorem exists_compact_positive_primitive (g : ℝ → ℝ) (hg : Continuous g)
    (hgc : HasCompactSupport g) (hgp : tsupport g ⊆ Ioi 0)
    (_hgi : Integrable g volume) (hgz : (∫ x, g x) = 0) :
    ∃ F : ℝ → ℝ, is_compact_c1_test (Ioi 0) F ∧ ∀ x, deriv F x = g x := by
  classical
  by_cases hn : (tsupport g).Nonempty
  · -- Compact support inside the positive half-line provides positive bounds.
    obtain ⟨l, hl, hmin⟩ := hgc.exists_isMinOn hn continuous_id.continuousOn
    obtain ⟨b, hb, hmax⟩ := hgc.exists_isMaxOn hn continuous_id.continuousOn
    have hlpos : 0 < l := hgp hl
    -- The fundamental theorem of calculus supplies the primitive and its derivative.
    let F := fun x : ℝ => ∫ t in (0 : ℝ)..x, g t
    have hd : ∀ x, HasDerivAt F (g x) x := fun x =>
      intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 x)
        hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
    have hdval : deriv F = g := funext (fun x => (hd x).deriv)
    have hFc : ContDiff ℝ 1 F := contDiff_one_iff_deriv.mpr
      ⟨fun x => (hd x).differentiableAt, hdval.symm ▸ hg⟩
    -- Below the support the primitive vanishes; above it the total integral is zero.
    have hzleft : ∀ x, x < l / 2 → F x = 0 := by
      intro x hx
      apply (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_).trans
        intervalIntegral.integral_zero
      intro t ht
      apply image_eq_zero_of_notMem_tsupport
      intro htg
      have htl : l ≤ t := hmin htg
      have htu : t ≤ max 0 x := ht.2
      have hxl : max 0 x < l := max_lt (hlpos) (hx.trans (half_lt_self hlpos))
      exact (not_lt_of_ge htl) (htu.trans_lt hxl)
    have hzright : ∀ x, b < x → F x = 0 := by
      intro x hx
      change (∫ t in (0 : ℝ)..x, g t) = 0
      rw [intervalIntegral.integral_eq_integral_of_support_subset, hgz]
      intro t ht
      have hts : t ∈ tsupport g := subset_tsupport g ht
      exact ⟨hgp hts, (hmax hts).trans hx.le⟩
    have hsub : tsupport F ⊆ Icc (l / 2) b := by
      apply closure_minimal
      · intro x hx
        constructor
        · by_contra h
          exact hx (hzleft x (lt_of_not_ge h))
        · by_contra h
          exact hx (hzright x (lt_of_not_ge h))
      · exact isClosed_Icc
    exact ⟨F, ⟨hFc, isCompact_Icc.of_isClosed_subset (isClosed_tsupport F) hsub,
      fun x hx => (half_pos hlpos).trans_le (hsub hx).1⟩, fun x => (hd x).deriv⟩
  · have hgzero : g = 0 := by
      funext x
      exact image_eq_zero_of_notMem_tsupport (fun hx => hn ⟨x, hx⟩)
    refine ⟨0, ⟨contDiff_const, ?_, ?_⟩, ?_⟩
    · exact HasCompactSupport.zero
    · simp only [tsupport_zero, empty_subset]
    · intro x
      rw [deriv_zero, hgzero]


/-- A centered compact test admits a compact Gamma Stein solution on the
positive half-line, the scalar characterization in Z `rem:Stein-operators`. -/
theorem exists_compact_gamma_stein_solution (a r : ℝ) (ha : 0 < a) (hr : 0 < r)
    (h : ℝ → ℝ) (hh : is_compact_c1_test (Ioi 0) h)
    (_hhi : Integrable h (gammaMeasure a r)) (hhz : (∫ x, h x ∂gammaMeasure a r) = 0) :
    ∃ f : ℝ → ℝ, is_compact_c1_test (Ioi 0) f ∧
      ∀ x : ℝ, 0 < x → x * deriv f x + (a - r * x) * f x = h x := by
  -- Multiply the centered test by the unnormalized Gamma density.
  let g := fun x : ℝ => x ^ (a - 1) * Real.exp (-(r * x)) * h x
  have hhzero : ∀ x : ℝ, ¬ 0 < x → h =ᶠ[nhds x] 0 := by
    intro x hx
    exact notMem_tsupport_iff_eventuallyEq.mp (fun hs => hx (hh.2.2 hs))
  have hgc : ContDiff ℝ 1 g := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : 0 < x
    · exact ((Real.contDiffAt_rpow_const_of_ne hx.ne').mul
        ((contDiffAt_const.mul contDiffAt_id).neg.exp)).mul hh.1.contDiffAt
    · have hz : g =ᶠ[nhds x] 0 := (hhzero x hx).mono
          (fun y hy => by simp only [g, hy, mul_zero, Pi.zero_apply])
      exact contDiffAt_const.congr_of_eventuallyEq hz
  have hgs : tsupport g ⊆ tsupport h := tsupport_mul_subset_right
  have hgcompact : HasCompactSupport g := hh.2.1.mul_left
  have hgi : Integrable g volume := hgc.continuous.integrable_of_hasCompactSupport hgcompact
  -- The nonzero Gamma normalizer transfers centering to Lebesgue integration.
  have hgz : (∫ x, g x) = 0 := by
    have hid : (fun x => gammaPDFReal a r x * h x) = fun x => (r ^ a / Real.Gamma a) * g x := by
      funext x
      by_cases hx : 0 ≤ x
      · simp only [gammaPDFReal, ite_eq_left hx, g]; ring
      · have h0 : h x = 0 := (hhzero x (not_lt.mpr (le_of_not_ge hx))).eq_of_nhds
        simp only [h0, mul_zero, g]
    rw [gammaMeasure, integral_withDensity_eq_integral_toReal_smul
      (show Measurable (gammaPDF a r) from (measurable_gammaPDFReal a r).ennreal_ofReal)
      (.of_forall (fun _ => ENNReal.ofReal_lt_top))] at hhz
    simp_rw [gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha hr _), smul_eq_mul] at hhz
    rw [hid, integral_const_mul] at hhz
    exact (mul_eq_zero.mp hhz).resolve_left
      (div_ne_zero (Real.rpow_pos_of_pos hr a).ne' (Real.Gamma_pos_of_pos ha).ne')
  -- Divide the compact primitive by the positive integrating factor.
  obtain ⟨F, hF, hFd⟩ := exists_compact_positive_primitive g hgc.continuous hgcompact
    (hgs.trans hh.2.2) hgi hgz
  let v := fun x : ℝ => x ^ a * Real.exp (-(r * x))
  let f := fun x : ℝ => F x / v x
  have hvpos : ∀ x : ℝ, 0 < x → 0 < v x := fun x hx =>
    mul_pos (Real.rpow_pos_of_pos hx a) (Real.exp_pos _)
  have hfc : ContDiff ℝ 1 f := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : 0 < x
    · exact hF.1.contDiffAt.div
        ((Real.contDiffAt_rpow_const_of_ne hx.ne').mul
          ((contDiffAt_const.mul contDiffAt_id).neg.exp)) (hvpos x hx).ne'
    · have hFzero : F =ᶠ[nhds x] 0 :=
        notMem_tsupport_iff_eventuallyEq.mp (fun hs => hx (hF.2.2 hs))
      have hz : f =ᶠ[nhds x] 0 := hFzero.mono (fun y hy => by simp only [f, hy, zero_div,
        Pi.zero_apply])
      exact contDiffAt_const.congr_of_eventuallyEq hz
  have hfs : tsupport f ⊆ tsupport F := by
    apply closure_mono
    intro x hx h0
    exact hx (by simp only [f, h0, zero_div])
  refine ⟨f, ⟨hfc, hF.2.1.of_isClosed_subset (isClosed_tsupport f) hfs,
    hfs.trans hF.2.2⟩, ?_⟩
  intro x hx
  -- The quotient rule recovers the Gamma Stein operator.
  have hvd := ((hasDerivAt_id x).rpow_const (p := a) (Or.inl hx.ne')).mul
    (((hasDerivAt_id x).const_mul r).neg.exp)
  have hfd := (((hF.1.differentiable one_ne_zero) x).hasDerivAt).div hvd (hvpos x hx).ne'
  change HasDerivAt f _ x at hfd
  rw [hfd.deriv, hFd]
  dsimp only [f, v, g, id_eq, Pi.mul_apply, Pi.neg_apply]
  rw [Real.rpow_sub_one hx.ne']
  field_simp
  ring


/-- A nonzero finite measure concentrated on an open domain is detected by a
nonnegative compact smooth test, for Z `rem:Stein-operators`. -/
theorem exists_nonneg_compact_c1_integral_ne_zero
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0)
    (U : Set ℝ) (hU : IsOpen U) (hpos : ∀ᵐ x ∂μ, x ∈ U) :
    ∃ f : ℝ → ℝ, is_compact_c1_test U f ∧ (∀ x, 0 ≤ f x) ∧
      Integrable f μ ∧ (∫ x, f x ∂μ) ≠ 0 := by
  by_contra hn
  apply hμ
  apply measure_eq_of_nonneg_compact_c1_integrals U hU μ 0 hpos (by simp)
  intro f hd hc hs hp
  have hfi : Integrable f μ := hd.continuous.integrable_of_hasCompactSupport hc
  refine ⟨hfi, integrable_zero_measure, ?_⟩
  rw [integral_zero_measure]
  by_contra hz
  exact hn ⟨f, ⟨hd, hc, hs⟩, hp, hfi, hz⟩

end PathLaws
