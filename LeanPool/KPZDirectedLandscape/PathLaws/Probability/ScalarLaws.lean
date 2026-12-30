/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.WithDensityFinite
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.HasLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.Probability.ScalarLawsAux

/-! # Scalar laws -/

@[expose] public section

/-!
# Scalar characterizations and product tests

General mathematics for Z `rem:Stein-operators`, `eq:global-Gamma-Stein`,
`eq:one-corner-product-law`, `cor:Burke`, and the scaling in H `lem:int_Gamma`.
Gamma parameters are Mathlib's shape and rate. Characterization applies to
finite measures concentrated on `(0,∞)`, including the zero measure, with no
assumed density or moments. Compact tests have support inside their open
domain, so zero extension across its boundary is legitimate.
BI A9's Gaussian characterization is reused in the consuming paper assembly;
this file needs no GaussianAnalysis object or import.
No erratum applies. There are no open statement questions.
The providers prove the scalar characterizations, scaling and compact product factorization.
-/

open MeasureTheory ProbabilityTheory Set
open BigOperators ENNReal NNReal

namespace PathLaws

/-- Mathlib's positive shape/rate Gamma measure is concentrated on `(0,∞)`.
This supplies the support premise when Z's Gamma marginal is used later. -/
theorem gammaMeasure_ae_pos_provider (a r : ℝ) (ha : 0 < a) (hr : 0 < r) :
    ∀ᵐ g ∂gammaMeasure a r, 0 < g := by
  -- The density vanishes on the negative half-line; the endpoint is Lebesgue-null.
  have hnonneg : ∀ x, 0 ≤ gammaPDFReal a r x := gammaPDFReal_nonneg ha hr
  unfold gammaMeasure
  apply (ae_withDensity_iff (measurable_gammaPDFReal a r).ennreal_ofReal).mpr
  filter_upwards [show ∀ᵐ g : ℝ ∂volume, g ≠ 0 from by
    simp only [ae_iff, not_not, Set.ofPred_eq_eq_singleton, measure_singleton]] with g hg hpdf
  have hpdfpos : 0 < gammaPDFReal a r g :=
    lt_of_le_of_ne (hnonneg g) (Ne.symm (by
      intro hz
      exact hpdf (by simp only [hz, ENNReal.ofReal_zero])))
  have hge : 0 ≤ g := by
    by_contra h
    have hz : gammaPDFReal a r g = 0 := by
      simp only [gammaPDFReal, ite_eq_right h]
    rw [hz] at hpdfpos
    exact (lt_irrefl 0) hpdfpos
  exact lt_of_le_of_ne hge (Ne.symm hg)


/-- A product law gives Z `eq:one-corner-product-law` for bounded Borel
tests, including no newly created coordinates. The preceding compact-test
identification supplies `hLaw`; no conditional-probability construction is
needed. All expectation terms carry their integrability guards. -/
theorem integral_productTest_of_prod_pi_provider
    {d n : ℕ} (μ : Measure ((Fin d → ℝ) × (Fin n → ℝ))) [IsProbabilityMeasure μ]
    (ν : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (hLaw : μ = (μ.map Prod.fst).prod (Measure.pi ν))
    (h : (Fin d → ℝ) → ℝ) (f : Fin n → ℝ → ℝ)
    (hh : Measurable h) (hhb : ∃ C : ℝ, ∀ x, |h x| ≤ C)
    (hf : ∀ i, Measurable (f i)) (hfb : ∀ i, ∃ C : ℝ, ∀ x, |f i x| ≤ C) :
    Integrable h (μ.map Prod.fst) ∧
      (∀ i, Integrable (f i) (ν i)) ∧
      Integrable (fun z => h z.1 * productTest f z.2) μ ∧
      (∫ z, h z.1 * productTest f z.2 ∂μ) =
        (∫ x, h x ∂μ.map Prod.fst) * ∏ i, ∫ x, f i x ∂ν i := by
  -- Bounded Borel tests are integrable under the probability marginals.
  have hhi : Integrable h (μ.map Prod.fst) := by
    obtain ⟨C, hC⟩ := hhb
    exact ⟨hh.aestronglyMeasurable, .of_bounded (.of_forall (fun x => by
      simpa only [Real.norm_eq_abs] using hC x))⟩
  have hfi : ∀ i, Integrable (f i) (ν i) := by
    intro i
    obtain ⟨C, hC⟩ := hfb i
    exact ⟨(hf i).aestronglyMeasurable, .of_bounded (.of_forall (fun x => by
      simpa only [Real.norm_eq_abs] using hC x))⟩
  -- Fubini gives both the product's domain and its factorized integral.
  have hpi : Integrable (productTest f) (Measure.pi ν) := Integrable.fintype_prod_dep hfi
  refine ⟨hhi, hfi, ?_, ?_⟩
  · rw [hLaw]
    exact hhi.mul_prod hpi
  · conv_lhs => rw [hLaw, integral_prod_mul]
    congr 1
    exact integral_fintype_prod_eq_prod f



/-- Positive scaling preserves shape and divides the rate by the multiplier.
H `lem:int_Gamma` uses the positive time-change multiplier to transport
Z's unit-gap Gamma law to an arbitrary positive drift gap. -/
theorem map_gammaMeasure_mul_provider (a r c : ℝ)
    (ha : 0 < a) (hr : 0 < r) (hc : 0 < c) :
    (gammaMeasure a r).map (fun g => c * g) = gammaMeasure a (r / c) := by
  -- Positive dilation changes the Gamma density by its reciprocal Jacobian.
  have hdensity : ∀ x : ℝ, |c⁻¹| * gammaPDFReal a r (c⁻¹ * x) =
      gammaPDFReal a (r / c) x := by
    intro x
    rw [abs_of_pos (inv_pos.mpr hc)]
    by_cases hx : 0 ≤ x
    · have hcx : 0 ≤ c⁻¹ * x := mul_nonneg (inv_nonneg.mpr hc.le) hx
      simp only [gammaPDFReal, ite_eq_left hx, ite_eq_left hcx]
      rw [Real.mul_rpow (inv_nonneg.mpr hc.le) hx,
        Real.inv_rpow hc.le, Real.rpow_sub_one hc.ne', Real.div_rpow hr.le hc.le]
      have hexp : r * (c⁻¹ * x) = r / c * x := by ring
      rw [hexp]
      field_simp
    · have hcx : ¬ 0 ≤ c⁻¹ * x := by
        exact not_le.mpr (mul_neg_of_pos_of_neg (inv_pos.mpr hc) (lt_of_not_ge hx))
      simp only [gammaPDFReal, ite_eq_right hx, ite_eq_right hcx, mul_zero]
  -- The Gamma normalization supplies integrability before change of variables.
  have hint : Integrable (gammaPDFReal a r) := integrable_gammaPDFReal a r ha hr
  let e : ℝ ≃ᵐ ℝ := (Homeomorph.mulLeft₀ c hc.ne').symm.toMeasurableEquiv
  have he : ∀ x, HasDerivAt e (c⁻¹) x := fun x => by
    simpa [e] using (hasDerivAt_id x).const_mul c⁻¹
  change (gammaMeasure a r).map e.symm = gammaMeasure a (r / c)
  ext s hs
  change (volume.withDensity (fun x => ENNReal.ofReal (gammaPDFReal a r x))).map e.symm s = _
  rw [e.withDensity_ofReal_map_symm_apply_eq_integral_abs_deriv_mul' hs he
      (.of_forall (gammaPDFReal_nonneg ha hr)) hint]
  change ENNReal.ofReal (∫ x in s, |c⁻¹| * gammaPDFReal a r (c⁻¹ * x)) = _
  simp_rw [hdensity]
  rw [gammaMeasure, withDensity_apply _ hs]
  exact (ofReal_integral_eq_lintegral_ofReal
    ((integrable_gammaPDFReal a (r / c) ha (div_pos hr hc)).integrableOn (s := s))
    (.of_forall (gammaPDFReal_nonneg ha (div_pos hr hc))))

/-- Random-variable adapter for positive Gamma scaling, with Mathlib's rate
convention. H A.2 supplies the positive multiplier and Z's Gamma law. -/
theorem hasLaw_gammaMeasure_mul_provider
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (G : Ω → ℝ) (a r c : ℝ) (ha : 0 < a) (hr : 0 < r) (hc : 0 < c)
    (hG : HasLaw G (gammaMeasure a r) P) :
    HasLaw (fun ω => c * G ω) (gammaMeasure a (r / c)) P := by
  -- Compose the given law with the positive dilation law.
  have hscale : HasLaw (fun g : ℝ => c * g) (gammaMeasure a (r / c))
      (gammaMeasure a r) :=
    ⟨(measurable_const.mul measurable_id).aemeasurable,
      map_gammaMeasure_mul_provider a r c ha hr hc⟩
  exact hscale.fun_comp hG


/-- Nonnegative compact `C¹` product tests determine a finite measure on an
open product domain. Z uses real coordinates and positive Gamma coordinates;
finite-dimensional laws supply concentration. The empty family is included. -/
theorem measure_eq_of_compact_product_tests_provider
    {n : ℕ} (U : Fin n → Set ℝ) (hU : ∀ i, IsOpen (U i))
    (μ ν : Measure (Fin n → ℝ)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ᵐ x ∂μ, x ∈ coordinateDomain U)
    (hν : ∀ᵐ x ∂ν, x ∈ coordinateDomain U)
    (htest : ∀ f : Fin n → ℝ → ℝ,
      (∀ i, isCompactC1Test (U i) (f i)) →
      (∀ i x, 0 ≤ f i x) →
      Integrable (productTest f) μ ∧ Integrable (productTest f) ν ∧
        (∫ x, productTest f x ∂μ) = ∫ x, productTest f x ∂ν) :
    μ = ν := by
  classical
  -- Cutoffs compare the measures on every open rectangle inside the domain.
  have hle : ∀ (ρ σ : Measure (Fin n → ℝ)) [IsFiniteMeasure ρ] [IsFiniteMeasure σ],
      (∀ f : Fin n → ℝ → ℝ, (∀ i, isCompactC1Test (U i) (f i)) →
        (∀ i x, 0 ≤ f i x) → Integrable (productTest f) ρ ∧
          Integrable (productTest f) σ ∧
          (∫ x, productTest f x ∂ρ) = ∫ x, productTest f x ∂σ) →
      ∀ O : Fin n → Set ℝ, (∀ i, IsOpen (O i)) → (∀ i, O i ⊆ U i) →
        ρ (Set.pi univ O) ≤ σ (Set.pi univ O) := by
    intro ρ σ _ _ ht O hO hOU
    rw [(isOpen_set_pi (finite_univ) (fun i _ => hO i)).measure_eq_iSup_isCompact ρ]
    refine iSup_le fun K => iSup_le fun hKO => iSup_le fun hK => ?_
    have hcut : ∀ i : Fin n, ∃ f : ℝ → ℝ,
        isCompactC1Test (U i) f ∧ tsupport f ⊆ O i ∧ (∀ x, f x ∈ Icc 0 1) ∧
          ∀ x ∈ K, f (x i) = 1 := by
      intro i
      obtain ⟨f, hfd, hfc, hfs, hfr, hfK⟩ := exists_compact_c1_cutoff
        (hK.image (continuous_apply i)) (hO i)
        (by rintro _ ⟨x, hx, rfl⟩; exact hKO hx i (mem_univ i))
      exact ⟨f, ⟨hfd, hfc, hfs.trans (hOU i)⟩, hfs, hfr,
        fun x hx => hfK (x i) (mem_image_of_mem _ hx)⟩
    choose f hft hfO hfr hfK using hcut
    have hfn : ∀ i x, 0 ≤ f i x := fun i x => (hfr i x).1
    obtain ⟨hiρ, hiσ, heq⟩ := ht f hft hfn
    have hpn : ∀ x, 0 ≤ productTest f x := fun x => Finset.prod_nonneg (fun i _ => hfn i (x i))
    have hp1 : ∀ x, productTest f x ≤ 1 := fun x =>
      (Finset.prod_le_prod₀ (fun i _ => hfn i (x i)) (fun i _ => (hfr i (x i)).2)).trans_eq
        (Finset.prod_const_one)
    have hpK : ∀ x ∈ K, productTest f x = 1 := by
      intro x hx
      exact Finset.prod_eq_one (fun i _ => hfK i x hx)
    have hpO : ∀ x ∉ Set.pi univ O, productTest f x = 0 := by
      intro x hx
      obtain ⟨i, hi⟩ : ∃ i, x i ∉ O i := by simpa only [mem_pi, mem_univ, true_implies, not_forall]
        using hx
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      apply image_eq_zero_of_notMem_tsupport
      intro hx'
      exact hi (hfO i hx')
    calc
      ρ K = ∫⁻ x, K.indicator 1 x ∂ρ := (lintegral_indicator_one hK.measurableSet).symm
      _ ≤ ∫⁻ x, ENNReal.ofReal (productTest f x) ∂ρ := by
        apply lintegral_mono
        intro x
        by_cases hx : x ∈ K
        · simp only [indicator_of_mem hx, Pi.one_apply, hpK x hx, ENNReal.ofReal_one, le_refl]
        · simp only [indicator_of_notMem hx, zero_le]
      _ = ∫⁻ x, ENNReal.ofReal (productTest f x) ∂σ := by
        rw [← ofReal_integral_eq_lintegral_ofReal hiρ (.of_forall hpn),
          ← ofReal_integral_eq_lintegral_ofReal hiσ (.of_forall hpn), heq]
      _ ≤ ∫⁻ x, (Set.pi univ O).indicator 1 x ∂σ := by
        apply lintegral_mono
        intro x
        by_cases hx : x ∈ Set.pi univ O
        · simpa only [indicator_of_mem hx, Pi.one_apply, ENNReal.ofReal_le_one] using hp1 x
        · simp only [indicator_of_notMem hx, hpO x hx, ENNReal.ofReal_zero, le_refl]
      _ = σ (Set.pi univ O) := lintegral_indicator_one (MeasurableSet.pi (countable_univ) (fun i _
        => (hO i).measurableSet))
  -- Concentration reduces arbitrary open rectangles to those inside the domain.
  have hrect : ∀ O : Fin n → Set ℝ, (∀ i, IsOpen (O i)) →
      μ (Set.pi univ O) = ν (Set.pi univ O) := by
    intro O hO
    have hrestrict : ∀ (ρ : Measure (Fin n → ℝ)),
        (∀ᵐ x ∂ρ, x ∈ coordinateDomain U) →
        ρ (Set.pi univ O) = ρ (Set.pi univ (fun i => O i ∩ U i)) := by
      intro ρ hρ
      apply measure_congr
      filter_upwards [hρ] with x hx
      exact ⟨fun ho i hi => ⟨ho i hi, hx i⟩, fun ho i hi => (ho i hi).1⟩
    rw [hrestrict μ hμ, hrestrict ν hν]
    apply le_antisymm
    · exact hle μ ν htest _ (fun i => (hO i).inter (hU i)) (fun i => inter_subset_right)
    · exact hle ν μ (fun f hf hn => let h := htest f hf hn; ⟨h.2.1, h.1, h.2.2.symm⟩)
        _ (fun i => (hO i).inter (hU i)) (fun i => inter_subset_right)
  -- Open rectangles form a generating pi-system, including the whole space.
  apply ext_of_generate_finite (Set.pi univ '' Set.pi univ (fun _ : Fin n => {s : Set ℝ | IsOpen
    s}))
  · exact (generateFrom_eq_pi (C := fun _ : Fin n => {s : Set ℝ | IsOpen s}) (fun _ => rfl)
      (fun _ => ⟨fun _ => univ, fun _ => (isOpen_univ : IsOpen (univ : Set ℝ)),
        by simp only [iUnion_const]⟩)).symm
  · exact IsPiSystem.pi (fun _ => isPiSystem_isOpen)
  · rintro _ ⟨O, hO, rfl⟩
    exact hrect O (fun i => hO i (mem_univ i))
  · simpa only [Set.pi_univ] using hrect (fun _ => univ) (fun _ => isOpen_univ)



/-- Compact tests of a complement identify a product law from weighted scalar
laws. In Z, `E` is the finite collection of other real/positive coordinates;
its domain is open, and the weighted scalar characterization supplies the
displayed equality even when the weight has mass zero. -/
theorem eq_prod_of_compact_weighted_laws_provider
    {d : ℕ} (U : Set (Fin d → ℝ)) (V : Set ℝ) (hU : IsOpen U) (hV : IsOpen V)
    (μ : Measure ((Fin d → ℝ) × ℝ)) [IsFiniteMeasure μ]
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ z ∂μ, z.1 ∈ U ∧ z.2 ∈ V) (hν : ∀ᵐ x ∂ν, x ∈ V)
    (hweighted : ∀ (h : (Fin d → ℝ) → ℝ) (hh : isCompactC1Test U h),
      (∀ x, 0 ≤ h x) →
      Integrable (fun z => h z.1) μ ∧
        weightedLaw μ Prod.snd (fun z => Real.toNNReal (h z.1))
          measurable_snd.aemeasurable
          (hh.1.continuous.comp continuous_fst).measurable.aemeasurable.real_toNNReal =
          ENNReal.ofReal (∫ z, h z.1 ∂μ) • ν) :
    μ = (μ.map Prod.fst).prod ν := by
  exact eq_prod_of_compact_weighted_laws_aux U V hU hV μ ν hμ hν hweighted

/-- Simultaneous weighted scalar identifications give mutual independence
and independence from an arbitrary upper vector. Z supplies a finite measure
on `E × ℝᵐ × (0,∞)`, compact weights of each coordinate complement, and the
scalar Gaussian/Gamma characterizations. Flatten `E` into its real vector
with an open positivity domain. No independence inside `E` is assumed. -/
theorem eq_prod_pi_of_compact_weighted_coordinate_laws_provider
    {d n : ℕ} (U : Set (Fin d → ℝ)) (V : Fin n → Set ℝ)
    (hU : IsOpen U) (hV : ∀ i, IsOpen (V i))
    (μ : Measure ((Fin d → ℝ) × (Fin n → ℝ))) [IsFiniteMeasure μ]
    (ν : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (hμ : ∀ᵐ z ∂μ, z.1 ∈ U ∧ z.2 ∈ coordinateDomain V)
    (hν : ∀ i, ∀ᵐ x ∂ν i, x ∈ V i)
    (hweighted : ∀ (j : Fin n)
      (h : ((Fin d → ℝ) × ({i : Fin n // i ≠ j} → ℝ)) → ℝ)
      (hh : isCompactC1Test
        (U ×ˢ coordinateDomain (fun i : {i : Fin n // i ≠ j} => V i.val)) h),
      (∀ z, 0 ≤ h z) →
      Integrable (fun z => h (coordinateComplement j z)) μ ∧
        weightedLaw μ (fun z => z.2 j)
          (fun z => Real.toNNReal (h (coordinateComplement j z)))
          ((measurable_pi_apply j).comp measurable_snd).aemeasurable
          (by
            have hh_cont : Continuous h := hh.1.continuous
            apply Measurable.aemeasurable
            apply Continuous.measurable
            unfold coordinateComplement
            fun_prop) =
          ENNReal.ofReal (∫ z, h (coordinateComplement j z) ∂μ) • ν j) :
    μ = (μ.map Prod.fst).prod (Measure.pi ν) := by
  classical
  -- Split each coordinate from its complement and apply the two-block result.
  have hsplit : ∀ j : Fin n,
      μ.map (fun z => (coordinateComplement j z, z.2 j)) =
        (μ.map (coordinateComplement j)).prod (ν j) := by
    intro j
    let C := U ×ˢ coordinateDomain (fun i : {i : Fin n // i ≠ j} => V i.val)
    let F := fun z : (Fin d → ℝ) × (Fin n → ℝ) => (coordinateComplement j z, z.2 j)
    have hC : IsOpen C := hU.prod (by
      have hset : coordinateDomain (fun i : {i : Fin n // i ≠ j} => V i.val) =
          Set.pi univ (fun i : {i : Fin n // i ≠ j} => V i.val) := by
        ext x; simp only [coordinateDomain, mem_ofPred_eq, mem_pi, mem_univ, true_implies]
      rw [hset]
      exact isOpen_set_pi finite_univ (fun i _ => hV i.val))
    have hF : Measurable F := by unfold F coordinateComplement; fun_prop
    have hcomp : Measurable (coordinateComplement (E := Fin d → ℝ) j) := by
      unfold coordinateComplement; fun_prop
    have hdom : ∀ᵐ z ∂μ.map F, z.1 ∈ C ∧ z.2 ∈ V j := by
      apply (ae_map_iff hF.aemeasurable (hC.measurableSet.prod (hV j).measurableSet)).mpr
      filter_upwards [hμ] with z hz
      exact ⟨⟨hz.1, fun i => hz.2 i.val⟩, hz.2 j⟩
    have heq := eq_prod_of_compact_weighted_laws_aux C (V j) hC (hV j)
      (μ.map F) (ν j) hdom (hν j) (by
        intro h hh hn
        obtain ⟨hi, he⟩ := hweighted j h hh hn
        have hm : Measurable (fun z : ((Fin d → ℝ) × ({i : Fin n // i ≠ j} → ℝ)) × ℝ
          => Real.toNNReal (h z.1)) :=
          (hh.1.continuous.comp continuous_fst).measurable.real_toNNReal
        have him : Integrable (fun z => h z.1) (μ.map F) :=
          (integrable_map_measure (hh.1.continuous.comp continuous_fst).aestronglyMeasurable
            hF.aemeasurable).mpr hi
        refine ⟨him, ?_⟩
        rw [weightedLaw_map_comp μ F Prod.snd _ hF measurable_snd hm]
        change weightedLaw μ (fun z => z.2 j)
          (fun z => Real.toNNReal (h (coordinateComplement j z))) _ _ = _
        rw [he, integral_map hF.aemeasurable him.aestronglyMeasurable])
    rw [Measure.map_map measurable_fst hF] at heq
    exact heq
  -- On rectangles, remove one constrained coordinate at a time.
  apply Measure.ext_prod
  intro A B hA hB
  have hs : (μ.restrict (Prod.fst ⁻¹' A)).map Prod.snd =
      ((μ.map Prod.fst) A) • Measure.pi ν := by
    apply ext_of_generate_finite
      (Set.pi univ '' Set.pi univ (fun _ : Fin n => {s : Set ℝ | MeasurableSet s}))
      generateFrom_pi.symm isPiSystem_pi
      (μ := (μ.restrict (Prod.fst ⁻¹' A)).map Prod.snd)
      (ν := ((μ.map Prod.fst) A) • Measure.pi ν)
    · rintro _ ⟨D, hD, rfl⟩
      have hDm : ∀ i, MeasurableSet (D i) := fun i => hD i (mem_univ i)
      have hind : ∀ S : Finset (Fin n),
          μ {z | z.1 ∈ A ∧ ∀ i ∈ S, z.2 i ∈ D i} =
            (μ.map Prod.fst) A * ∏ i ∈ S, ν i (D i) := by
        intro S
        induction S using Finset.induction_on with
        | empty =>
            simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true,
              Finset.prod_empty, mul_one]
            exact (Measure.map_apply measurable_fst hA).symm
        | @insert j S hj ih =>
            let Q : Set ((Fin d → ℝ) × ({i : Fin n // i ≠ j} → ℝ)) :=
              {z | z.1 ∈ A ∧ ∀ i : {i : Fin n // i ≠ j}, i.val ∈ S → z.2 i ∈ D i.val}
            have hQ : MeasurableSet Q := by
              have he : {z : (Fin d → ℝ) × ({i : Fin n // i ≠ j} → ℝ) |
                  ∀ i : {i : Fin n // i ≠ j}, i.val ∈ S → z.2 i ∈ D i.val} =
                  ⋂ i : {i : Fin n // i ≠ j}, ⋂ (_ : i.val ∈ S),
                    ((fun z : (Fin d → ℝ) × ({i : Fin n // i ≠ j} → ℝ) => z.2 i) ⁻¹' D i.val) := by
                ext z
                simp only [mem_ofPred_eq, mem_iInter, mem_preimage]
              change MeasurableSet ((Prod.fst ⁻¹' A) ∩ {z : (Fin d → ℝ) × ({i : Fin n // i ≠ j}
                → ℝ) | ∀ i : {i : Fin n // i ≠ j}, i.val ∈ S → z.2 i ∈ D i.val})
              rw [he]
              exact (measurable_fst hA).inter (MeasurableSet.iInter fun i =>
                MeasurableSet.iInter fun _ => ((measurable_pi_apply i).comp measurable_snd) (hDm
                  i.val))
            have hcomp : Measurable (coordinateComplement (E := Fin d → ℝ) j) := by
              unfold coordinateComplement; fun_prop
            have hF : Measurable (fun z : (Fin d → ℝ) × (Fin n → ℝ) =>
                (coordinateComplement j z, z.2 j)) := by unfold coordinateComplement; fun_prop
            have he := congrArg (fun ρ => ρ (Q ×ˢ D j)) (hsplit j)
            rw [Measure.map_apply hF (hQ.prod (hDm j)), Measure.prod_prod,
              Measure.map_apply hcomp hQ] at he
            have hQS : coordinateComplement j ⁻¹' Q =
                {z | z.1 ∈ A ∧ ∀ i ∈ S, z.2 i ∈ D i} := by
              ext z
              change (z.1 ∈ A ∧ ∀ i : {i : Fin n // i ≠ j}, i.val ∈ S → z.2 i.val ∈ D i.val) ↔ _
              constructor
              · rintro ⟨hz, h⟩
                refine ⟨hz, fun i hi => h ⟨i, ?_⟩ hi⟩
                intro hij
                exact hj (hij ▸ hi)
              · rintro ⟨hz, h⟩
                exact ⟨hz, fun i hi => h i.val hi⟩
            have hleft : (fun z : (Fin d → ℝ) × (Fin n → ℝ) =>
                (coordinateComplement j z, z.2 j)) ⁻¹' (Q ×ˢ D j) =
                {z | z.1 ∈ A ∧ ∀ i ∈ insert j S, z.2 i ∈ D i} := by
              ext z
              change (coordinateComplement j z ∈ Q ∧ z.2 j ∈ D j) ↔ _
              rw [show coordinateComplement j z ∈ Q ↔ z.1 ∈ A ∧ ∀ i ∈ S, z.2 i ∈ D i from
                Iff.of_eq (congrArg (fun R => z ∈ R) hQS)]
              simp only [Finset.mem_insert, forall_eq_or_imp, mem_ofPred_eq]
              tauto
            rw [hleft, hQS, ih] at he
            rw [he, Finset.prod_insert hj]
            ring
      rw [Measure.map_apply measurable_snd (MeasurableSet.pi countable_univ (fun i _ => hDm i)),
        Measure.restrict_apply (measurable_snd (MeasurableSet.pi countable_univ (fun i _ => hDm
          i))),
        smul_apply, smul_eq_mul, Measure.pi_pi]
      convert hind Finset.univ using 1
      congr 1
      ext z
      simp only [mem_inter_iff, mem_preimage, mem_pi, mem_univ, true_implies, Finset.mem_univ,
        mem_ofPred_eq]
      tauto
    · rw [Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ,
        Measure.restrict_apply_univ, smul_apply, measure_univ, smul_eq_mul, mul_one,
        Measure.map_apply measurable_fst hA]
  have he := congrArg (fun ρ => ρ B) hs
  rw [Measure.map_apply measurable_snd hB,
    Measure.restrict_apply (measurable_snd hB), smul_apply, smul_eq_mul] at he
  rw [Measure.prod_prod]
  convert he using 1
  congr 1
  ext z
  exact and_comm


/-- Integration by parts for the Gamma density on compact tests away from zero,
the forward characterization in Z `rem:Stein-operators`. -/
theorem satisfies_gamma_stein_identity_gammaMeasure (a r : ℝ) (ha : 0 < a) (hr : 0 < r) :
    satisfiesGammaSteinIdentity (gammaMeasure a r) a r := by
  let : IsProbabilityMeasure (gammaMeasure a r) := isProbabilityMeasure_gammaMeasure ha hr
  intro f hf
  refine ⟨integrable_gamma_stein_test _ a r f hf, ?_⟩
  let u := fun x : ℝ => x ^ a * Real.exp (-(r * x)) * f x
  have hfzero : ∀ x : ℝ, ¬ 0 < x → f =ᶠ[nhds x] 0 := by
    intro x hx
    exact notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hf.2.2 h))
  have hu : ContDiff ℝ 1 u := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : 0 < x
    · exact ((Real.contDiffAt_rpow_const_of_ne hx.ne').mul
        ((contDiffAt_const.mul contDiffAt_id).neg.exp)).mul hf.1.contDiffAt
    · have hz : u =ᶠ[nhds x] 0 := (hfzero x hx).mono (fun y hy => by simp only [u, hy, mul_zero,
      Pi.zero_apply])
      exact contDiffAt_const.congr_of_eventuallyEq hz
  have hus : HasCompactSupport u := hf.2.1.mul_left
  have hder : ∀ x : ℝ, 0 < x → deriv u x =
      (x * deriv f x + (a - r * x) * f x) * x ^ (a - 1) * Real.exp (-(r * x)) := by
    intro x hx
    have hd := (((hasDerivAt_id x).rpow_const (p := a) (Or.inl hx.ne')).mul
      (((hasDerivAt_id x).const_mul r).neg.exp)).mul
        ((hf.1.differentiable one_ne_zero) x).hasDerivAt
    change HasDerivAt u _ x at hd
    rw [hd.deriv]
    dsimp only [id_eq, Pi.mul_apply, Pi.neg_apply]
    rw [Real.rpow_sub_one hx.ne']
    field_simp
    ring
  have hzero : u 0 = 0 := by
    have hf0 : f 0 = 0 := image_eq_zero_of_notMem_tsupport (fun h => (lt_irrefl 0) (hf.2.2 h))
    simp only [u, hf0, mul_zero]
  have hint : (∫ x in Ioi (0 : ℝ), deriv u x) = 0 := by
    rw [hus.integral_Ioi_deriv_eq hu 0, hzero, neg_zero]
  have hid : (fun x => gammaPDFReal a r x *
      (x * deriv f x + (a - r * x) * f x)) =
      fun x => (r ^ a / Real.Gamma a) * (Ioi 0).indicator (deriv u) x := by
    funext x
    by_cases hx : 0 < x
    · rw [indicator_of_mem (show x ∈ Ioi (0 : ℝ) from hx), hder x hx]
      simp only [gammaPDFReal, ite_eq_left hx.le]
      ring
    · have hf0 : f x = 0 := (hfzero x hx).eq_of_nhds
      have hdf0 : deriv f x = 0 := by
        rw [(hfzero x hx).deriv_eq]
        exact deriv_const x (0 : ℝ)
      simp only [hf0, hdf0, mul_zero, add_zero, indicator_of_notMem (show x ∉ Ioi (0 : ℝ) from hx)]
  unfold gammaMeasure
  rw [integral_withDensity_eq_integral_toReal_smul
    (show Measurable (gammaPDF a r) from (measurable_gammaPDFReal a r).ennreal_ofReal)
    (.of_forall (fun x => ENNReal.ofReal_lt_top))]
  simp_rw [gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha hr _), smul_eq_mul]
  rw [hid, integral_const_mul, integral_indicator measurableSet_Ioi, hint, mul_zero]


/-- Finite nonnegative multiples retain the Gamma Stein identity, including
zero mass, as used in Z `rem:Stein-operators`. -/
theorem satisfies_gamma_stein_identity_smul_gammaMeasure (a r : ℝ)
    (ha : 0 < a) (hr : 0 < r) (c : ℝ≥0∞) (hc : c ≠ ∞) :
    satisfiesGammaSteinIdentity (c • gammaMeasure a r) a r := by
  let : IsProbabilityMeasure (gammaMeasure a r) := isProbabilityMeasure_gammaMeasure ha hr
  let : IsFiniteMeasure (c • gammaMeasure a r) :=
    ⟨by rw [smul_apply, measure_univ, smul_eq_mul, mul_one]; exact hc.lt_top⟩
  intro f hf
  refine ⟨integrable_gamma_stein_test _ a r f hf, ?_⟩
  rw [integral_smul_measure,
    (satisfies_gamma_stein_identity_gammaMeasure a r ha hr f hf).2, smul_zero]

/-- The Gamma Stein characterization for arbitrary finite measures on
`(0,∞)`, including zero mass, with no density or moment hypothesis.
Z uses `a = β⁻¹`, `r = β⁻²`, both positive; compact nonnegative weights
give finite measures and positivity of `G` gives the support premise. -/
theorem eq_smul_gammaMeasure_iff_stein_provider
    (ν : Measure ℝ) [IsFiniteMeasure ν] (a r : ℝ)
    (ha : 0 < a) (hr : 0 < r) (hpos : ∀ᵐ g ∂ν, 0 < g) :
    ν = ν univ • gammaMeasure a r ↔ satisfiesGammaSteinIdentity ν a r := by
  let : IsProbabilityMeasure (gammaMeasure a r) := isProbabilityMeasure_gammaMeasure ha hr
  constructor
  · intro heq
    rw [heq]
    exact satisfies_gamma_stein_identity_smul_gammaMeasure a r ha hr (ν univ) (measure_ne_top ν
      univ)
  · intro hstein
    -- A fixed nonnegative compact test determines the proportionality constant.
    obtain ⟨χ, hχ, hχpos, hχi, hχnz⟩ := exists_nonneg_compact_c1_integral_ne_zero
      (gammaMeasure a r) (by
        intro hz
        have hm := congrArg (fun μ : Measure ℝ => μ univ) hz
        simp at hm)
      (Ioi 0) isOpen_Ioi (gammaMeasure_ae_pos_provider a r ha hr)
    have hχν : Integrable χ ν := hχ.1.continuous.integrable_of_hasCompactSupport hχ.2.1
    let c := (∫ x, χ x ∂ν) / (∫ x, χ x ∂gammaMeasure a r)
    have hc : 0 ≤ c := div_nonneg (integral_nonneg hχpos) (integral_nonneg hχpos)
    let : IsFiniteMeasure (ENNReal.ofReal c • gammaMeasure a r) :=
      ⟨by rw [smul_apply, measure_univ, smul_eq_mul, mul_one]; exact ENNReal.ofReal_lt_top⟩
    have heq : ν = ENNReal.ofReal c • gammaMeasure a r := by
      apply measure_eq_of_nonneg_compact_c1_integrals (Ioi 0) isOpen_Ioi ν _ hpos
        (Measure.smul_absolutelyContinuous.ae_le (gammaMeasure_ae_pos_provider a r ha hr))
      intro h hd hs hp _
      have hh : isCompactC1Test (Ioi 0) h := ⟨hd, hs, hp⟩
      have hiν : Integrable h ν := hd.continuous.integrable_of_hasCompactSupport hs
      have hiγ : Integrable h (gammaMeasure a r) := hd.continuous.integrable_of_hasCompactSupport hs
      let d := (∫ x, h x ∂gammaMeasure a r) / (∫ x, χ x ∂gammaMeasure a r)
      let k := fun x => h x - d * χ x
      have hk : isCompactC1Test (Ioi 0) k :=
        ⟨hd.sub (contDiff_const.mul hχ.1), hs.sub hχ.2.1.mul_left,
          (tsupport_sub h (fun x => d * χ x)).trans
            (union_subset hp (tsupport_mul_subset_right.trans hχ.2.2))⟩
      have hki : Integrable k (gammaMeasure a r) := hiγ.sub (hχi.const_mul d)
      have hkz : (∫ x, k x ∂gammaMeasure a r) = 0 := by
        rw [integral_sub hiγ (hχi.const_mul d), integral_const_mul]
        exact sub_eq_zero.mpr (div_mul_cancel₀ _ hχnz).symm
      -- Centering makes the primitive compact, so the given Stein identity applies.
      obtain ⟨f, hf, hsolve⟩ := exists_compact_gamma_stein_solution a r ha hr k hk hki hkz
      have hkν : (∫ x, k x ∂ν) = 0 := by
        rw [← (hstein f hf).2]
        apply integral_congr_ae
        filter_upwards [hpos] with x hx using (hsolve x hx).symm
      rw [integral_sub hiν (hχν.const_mul d), integral_const_mul] at hkν
      refine ⟨hiν, hiγ.smul_measure ENNReal.ofReal_ne_top, ?_⟩
      rw [integral_smul_measure, ENNReal.toReal_ofReal hc, smul_eq_mul]
      calc
        (∫ x, h x ∂ν) = d * ∫ x, χ x ∂ν := sub_eq_zero.mp hkν
        _ = c * ∫ x, h x ∂gammaMeasure a r := by dsimp only [c, d]; ring
    have hmass : ν univ = ENNReal.ofReal c := by
      rw [heq, smul_apply, measure_univ, smul_eq_mul, mul_one]
    simpa only [hmass] using heq

/-- Probability-law form of the same characterization. Z `cor:Burke`'s
vertical ratio is measurable and strictly positive, with no prior moment
bound, and its one-corner identity supplies the compact Stein tests. -/
theorem hasLaw_gammaMeasure_iff_stein_provider
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (G : Ω → ℝ) (hG : AEMeasurable G P) (hpos : ∀ᵐ ω ∂P, 0 < G ω)
    (a r : ℝ) (ha : 0 < a) (hr : 0 < r) :
    HasLaw G (gammaMeasure a r) P ↔
      satisfiesGammaSteinIdentity (P.map G) a r := by
  let : IsProbabilityMeasure (P.map G) := (Measure.isProbabilityMeasure_map_iff hG).mpr
    inferInstance
  have hp : ∀ᵐ x ∂P.map G, 0 < x := (ae_map_iff hG measurableSet_Ioi).mpr hpos
  have hchar := eq_smul_gammaMeasure_iff_stein_provider (P.map G) a r ha hr hp
  rw [measure_univ, one_smul] at hchar
  exact ⟨fun h => hchar.mp h.map_eq, fun h => ⟨hG, hchar.mpr h⟩⟩


end PathLaws
