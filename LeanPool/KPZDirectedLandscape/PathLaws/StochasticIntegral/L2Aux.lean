/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.StochasticIntegral.Simple
public import Mathlib.Analysis.Normed.Operator.Extend

/-! # Elementary classes for Brownian L² completion

The representation-independent elementary map used in [BI-3.4a] and [BI-4.5].
-/

@[expose] public section

namespace PathLaws
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
variable {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}

/-- The submodule of actual elementary L² classes, before closure;
used for the completion in [BI-3.4a]. -/
noncomputable def elementaryClasses (ℱ : Filtration ℝ≥0 mΩ) (T : ℝ≥0)
    (P : Measure Ω) : Submodule ℝ (Lp ℝ 2 (timeProbabilityMeasure T P)) where
  carrier := {f | ∃ H : PredictableElementary ℱ T P,
    ∀ᵐ z ∂timeProbabilityMeasure T P, f z = H.process z.1 z.2}
  zero_mem' := by
    refine ⟨elementaryZero, ?_⟩
    filter_upwards [Lp.coeFn_zero (E := ℝ) (p := 2) (μ := timeProbabilityMeasure T P)] with z hz
    change (0 : Lp ℝ 2 (timeProbabilityMeasure T P)) z = (∑ k : Fin 0, _)
    rw [Fin.sum_univ_zero]
    exact hz
  add_mem' := by
    rintro f g ⟨H, hH⟩ ⟨K, hK⟩
    refine ⟨elementaryAdd H K, ?_⟩
    filter_upwards [hH, hK, Lp.coeFn_add f g] with z hz h'z hadd
    simpa only [Pi.add_apply, process_add, hz, h'z] using hadd
  smul_mem' := by
    rintro c f ⟨H, hH⟩
    refine ⟨elementarySmul c H, ?_⟩
    filter_upwards [hH, Lp.coeFn_smul c f] with z hz hsmul
    simpa only [Pi.smul_apply, smul_eq_mul, process_smul, hz] using hsmul

/-- An elementary class belongs to the closed domain; [BI-3.4a]. -/
theorem elementaryClasses_le_domain :
    elementaryClasses ℱ T P ≤ elementaryIntegralDomain ℱ T P := by
  intro f hf
  exact Submodule.le_topologicalClosure _ (Submodule.subset_span hf)

/-- The shorter time-probability measure is dominated by the full one;
this permits deterministic endpoint restriction in [BI-4.5]. -/
theorem timeProbabilityMeasure_mono [SFinite P] {s t : ℝ≥0} (hst : s ≤ t) :
    timeProbabilityMeasure s P ≤ timeProbabilityMeasure t P := by
  apply Measure.prod_mono _ le_rfl
  apply Measure.map_mono _ (by fun_prop)
  apply Measure.restrict_mono _ le_rfl
  intro x hx
  exact ⟨hx.1, hx.2.trans (NNReal.coe_le_coe.mpr hst)⟩

/-- The square integral of a real L² representative is its squared norm;
used in the completion step [BI-3.4a]. -/
theorem integral_sq_eq_norm_sq {A : Type*} {mA : MeasurableSpace A}
    {μ : Measure A} (f : Lp ℝ 2 μ) :
    Integrable (fun x => (f x) ^ 2) μ ∧
      (∫ x, (f x) ^ 2 ∂μ) = ‖f‖ ^ 2 := by
  refine ⟨(Lp.memLp f).integrable_sq, ?_⟩
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [RCLike.inner_apply, conj_trivial, sq]

variable [Fintype ι] [DecidableEq ι]
variable {a : Matrix ι ι ℝ} {B : Set.Iic T → Ω → EuclideanSpace ℝ ι}

/-- A chosen elementary representation of an actual elementary class;
representation independence is proved before extension in [BI-3.4a]. -/
noncomputable def elementaryRepresentation (f : elementaryClasses ℱ T P) :
    PredictableElementary ℱ T P := Classical.choose f.property

/-- The chosen representation agrees with the input class; [BI-3.4a]. -/
theorem elementaryRepresentation_ae (f : elementaryClasses ℱ T P) :
    ∀ᵐ z ∂timeProbabilityMeasure T P,
      f.val z = (elementaryRepresentation f).process z.1 z.2 :=
  Classical.choose_spec f.property

/-- The elementary integral as an L² class, before completion; [BI-3.4a]. -/
noncomputable def elementaryIntegralClass
    (hB : IsBrownianVectorOn ℱ a T B P) (i : ι) (u : Set.Iic T)
    (f : elementaryClasses ℱ T P) : Lp ℝ 2 P :=
  ((elementaryRepresentation f).memLp_brownianSum_provider hB i u).toLp
    ((elementaryRepresentation f).brownianSum B i u)

/-- The elementary integral agrees with every representation of its input;
this is the representation-independence step of [BI-3.4a]. -/
theorem elementaryIntegralClass_ae
    (hB : IsBrownianVectorOn ℱ a T B P) (i : ι) (u : Set.Iic T)
    (f : elementaryClasses ℱ T P) (H : PredictableElementary ℱ T P)
    (hf : ∀ᵐ z ∂timeProbabilityMeasure T P, f.val z = H.process z.1 z.2) :
    (elementaryIntegralClass hB i u f : Ω → ℝ) =ᵐ[P] H.brownianSum B i u := by
  have hrel : ∀ᵐ z ∂timeProbabilityMeasure T P,
      (elementaryRepresentation f).process z.1 z.2 =
        1 * H.process z.1 z.2 + 0 * H.process z.1 z.2 := by
    filter_upwards [elementaryRepresentation_ae f, hf] with z hz h'z
    rw [← hz, ← h'z, one_mul, zero_mul, add_zero]
  have hsum := H.brownianSum_linear_provider H (elementaryRepresentation f) hB 1 0 hrel i u
  exact (MemLp.coeFn_toLp _).trans (by simpa only [one_mul, zero_mul, add_zero] using hsum)

/-- Linearity of the elementary L² map, before completion; [BI-3.4a]. -/
noncomputable def elementaryIntegralLinear
    (hB : IsBrownianVectorOn ℱ a T B P) (i : ι) (u : Set.Iic T) :
    elementaryClasses ℱ T P →ₗ[ℝ] Lp ℝ 2 P where
  toFun := elementaryIntegralClass hB i u
  map_add' := by
    intro f g
    have hrel : ∀ᵐ z ∂timeProbabilityMeasure T P,
        (elementaryRepresentation (f + g)).process z.1 z.2 =
          1 * (elementaryRepresentation f).process z.1 z.2 +
          1 * (elementaryRepresentation g).process z.1 z.2 := by
      filter_upwards [elementaryRepresentation_ae (f + g), elementaryRepresentation_ae f,
        elementaryRepresentation_ae g, Lp.coeFn_add f.val g.val] with z hfg hf hg hadd
      change (f.val + g.val) z = _ at hfg
      simpa only [one_mul, ← hf, ← hg, ← hfg, Pi.add_apply] using hadd
    have hs := (elementaryRepresentation f).brownianSum_linear_provider
      (elementaryRepresentation g) (elementaryRepresentation (f + g)) hB 1 1 hrel i u
    apply Lp.ext
    filter_upwards [hs, MemLp.coeFn_toLp ((elementaryRepresentation (f +
      g)).memLp_brownianSum_provider hB i u),
      MemLp.coeFn_toLp ((elementaryRepresentation f).memLp_brownianSum_provider hB i u),
      MemLp.coeFn_toLp ((elementaryRepresentation g).memLp_brownianSum_provider hB i u),
      Lp.coeFn_add (elementaryIntegralClass hB i u f) (elementaryIntegralClass hB i u g)]
      with ω hsω hfg hf hg hadd
    change elementaryIntegralClass hB i u (f + g) ω = _
    change elementaryIntegralClass hB i u (f + g) ω = _ at hfg
    change elementaryIntegralClass hB i u f ω = _ at hf
    change elementaryIntegralClass hB i u g ω = _ at hg
    simpa only [hfg, hadd, Pi.add_apply, hf, hg, one_mul] using hsω
  map_smul' := by
    intro c f
    have hrel : ∀ᵐ z ∂timeProbabilityMeasure T P,
        (elementaryRepresentation (c • f)).process z.1 z.2 =
          c * (elementaryRepresentation f).process z.1 z.2 +
          0 * (elementaryRepresentation f).process z.1 z.2 := by
      filter_upwards [elementaryRepresentation_ae (c • f), elementaryRepresentation_ae f,
        Lp.coeFn_smul c f.val] with z hcf hf hsmul
      change (c • f.val) z = _ at hcf
      simpa only [zero_mul, add_zero, ← hf, ← hcf, Pi.smul_apply, smul_eq_mul] using hsmul
    have hs := (elementaryRepresentation f).brownianSum_linear_provider
      (elementaryRepresentation f) (elementaryRepresentation (c • f)) hB c 0 hrel i u
    apply Lp.ext
    filter_upwards [hs, MemLp.coeFn_toLp ((elementaryRepresentation (c •
      f)).memLp_brownianSum_provider hB i u),
      MemLp.coeFn_toLp ((elementaryRepresentation f).memLp_brownianSum_provider hB i u),
      Lp.coeFn_smul c (elementaryIntegralClass hB i u f)] with ω hsω hcf hf hsmul
    change elementaryIntegralClass hB i u (c • f) ω = _
    change elementaryIntegralClass hB i u (c • f) ω = _ at hcf
    change elementaryIntegralClass hB i u f ω = _ at hf
    simpa only [RingHom.id_apply, hcf, hsmul, Pi.smul_apply, smul_eq_mul, hf, zero_mul, add_zero]
      using hsω


/-- The elementary integral has the endpoint-uniform L² bound;
this is the bound that permits completion in [BI-3.4a]. -/
theorem norm_elementaryIntegralLinear_le
    (hB : IsBrownianVectorOn ℱ a T B P) (i : ι) (u : Set.Iic T)
    (f : elementaryClasses ℱ T P) :
    ‖elementaryIntegralLinear hB i u f‖ ≤ Real.sqrt (a i i) * ‖f‖ := by
  have : IsProbabilityMeasure P := hB.probability
  let H := elementaryRepresentation f
  have hμ := timeProbabilityMeasure_mono (P := P) u.property
  have hf := elementaryRepresentation_ae f
  have hfu := (ae_mono hμ) hf
  have hI := elementaryIntegralClass_ae hB i u f H hf
  obtain ⟨_, _, hcov⟩ := H.integral_brownianSum_mul_provider H hB i i u
  have heq : ‖elementaryIntegralLinear hB i u f‖ ^ 2 =
      a i i * ∫ z, (f.val z) ^ 2 ∂timeProbabilityMeasure u.val P := by
    rw [← (integral_sq_eq_norm_sq _).2]
    calc
      _ = ∫ ω, H.brownianSum B i u ω * H.brownianSum B i u ω ∂P := by
        apply integral_congr_ae
        filter_upwards [hI] with ω hω
        simp only [elementaryIntegralLinear, LinearMap.coe_mk, AddHom.coe_mk, hω, sq]
      _ = a i i * ∫ z, H.process z.1 z.2 * H.process z.1 z.2
          ∂timeProbabilityMeasure u.val P := hcov
      _ = _ := by
        congr 1
        apply integral_congr_ae
        filter_upwards [hfu] with z hz
        rw [hz, sq]
  have hshort := (Lp.memLp f.val).mono_measure hμ
  let g := hshort.toLp f.val
  have hgnorm : ‖g‖ ≤ ‖f‖ := by
    change ‖hshort.toLp f.val‖ ≤ ‖f.val‖
    rw [Lp.norm_toLp, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.memLp f.val).eLpNorm_ne_top (eLpNorm_mono_measure _ hμ)
  have hgint : (∫ z, (f.val z) ^ 2 ∂timeProbabilityMeasure u.val P) = ‖g‖ ^ 2 := by
    rw [← (integral_sq_eq_norm_sq _).2]
    apply integral_congr_ae
    filter_upwards [hshort.coeFn_toLp] with z hz
    rw [hz]
  rw [hgint] at heq
  have hsq : (Real.sqrt (a i i) * ‖f‖) ^ 2 = a i i * ‖f‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hB.posSemidef.diag_nonneg]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [heq, hsq]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hgnorm 2)
    hB.posSemidef.diag_nonneg

/-- Inclusion of elementary classes into their closed domain; [BI-3.4a]. -/
noncomputable def elementaryDomainInclusion :
    elementaryClasses ℱ T P →ₗ[ℝ] elementaryIntegralDomain ℱ T P :=
  Submodule.inclusion elementaryClasses_le_domain

/-- Elementary classes are dense in the closed domain, by P11's sequential
approximation theorem; this is the density step in [BI-3.4a]. -/
theorem denseRange_elementaryDomainInclusion :
    DenseRange (elementaryDomainInclusion (ℱ := ℱ) (T := T) (P := P)) := by
  intro f
  obtain ⟨H, g, hg, hlim⟩ := (mem_elementaryIntegralDomain_iff_provider f.val).mp f.property
  let v : ℕ → elementaryClasses ℱ T P := fun n => ⟨g n, H n, hg n⟩
  have hv : Tendsto (fun n => elementaryDomainInclusion (v n)) atTop (𝓝 f) :=
    tendsto_subtype_rng.mpr hlim
  exact mem_closure_of_tendsto hv (Eventually.of_forall (fun n => ⟨v n, rfl⟩))

/-- The continuous extension of the elementary map to the closed domain;
its agreement and uniqueness are proved below, as required in [BI-3.4a]. -/
noncomputable def brownianIntegralExtension
    (hB : IsBrownianVectorOn ℱ a T B P) (i : ι) (u : Set.Iic T) :
    elementaryIntegralDomain ℱ T P →L[ℝ] Lp ℝ 2 P :=
  (elementaryIntegralLinear hB i u).extendOfNorm elementaryDomainInclusion

/-- The extension agrees with every elementary representation;
this is the completion construction in [BI-3.4a] and [BI-4.5]. -/
theorem brownianIntegralExtension_elementary
    (hB : IsBrownianVectorOn ℱ a T B P) (i : ι) (u : Set.Iic T)
    (H : PredictableElementary ℱ T P) (f : elementaryIntegralDomain ℱ T P)
    (hf : ∀ᵐ z ∂timeProbabilityMeasure T P, f.val z = H.process z.1 z.2) :
    (brownianIntegralExtension hB i u f : Ω → ℝ) =ᵐ[P] H.brownianSum B i u := by
  have : IsProbabilityMeasure P := hB.probability
  let v : elementaryClasses ℱ T P := ⟨f.val, H, hf⟩
  have heq := LinearMap.extendOfNorm_eq
    (f := elementaryIntegralLinear hB i u) (e := elementaryDomainInclusion)
    denseRange_elementaryDomainInclusion
    ⟨Real.sqrt (a i i), norm_elementaryIntegralLinear_le hB i u⟩ v
  change brownianIntegralExtension hB i u f = elementaryIntegralClass hB i u v at heq
  rw [heq]
  exact elementaryIntegralClass_ae hB i u v H hf

/-- The elementary characterization uniquely determines a continuous
operator on the closed domain; [BI-3.4a]. -/
theorem brownianIntegralExtension_unique
    (hB : IsBrownianVectorOn ℱ a T B P) (i : ι) (u : Set.Iic T)
    (I : elementaryIntegralDomain ℱ T P →L[ℝ] Lp ℝ 2 P)
    (hI : ∀ (H : PredictableElementary ℱ T P) (f : elementaryIntegralDomain ℱ T P),
      (∀ᵐ z ∂timeProbabilityMeasure T P, f.val z = H.process z.1 z.2) →
      (I f : Ω → ℝ) =ᵐ[P] H.brownianSum B i u) :
    I = brownianIntegralExtension hB i u := by
  have : IsProbabilityMeasure P := hB.probability
  apply DFunLike.coe_injective
  apply denseRange_elementaryDomainInclusion.equalizer I.continuous
    (brownianIntegralExtension hB i u).continuous
  funext f
  apply Lp.ext
  exact (hI (elementaryRepresentation f) (elementaryDomainInclusion f)
    (elementaryRepresentation_ae f)).trans
    (brownianIntegralExtension_elementary hB i u (elementaryRepresentation f)
      (elementaryDomainInclusion f) (elementaryRepresentation_ae f)).symm


private theorem integral_brownianSum_mul_ordered
    (hB : IsBrownianVectorOn ℱ a T B P) (i j : ι)
    (H K : PredictableElementary ℱ T P) (s t : Set.Iic T) (hst : s ≤ t) :
    Integrable (fun ω => H.brownianSum B i s ω * K.brownianSum B j t ω) P ∧
      Integrable (fun z => H.process z.1 z.2 * K.process z.1 z.2)
        (timeProbabilityMeasure s.val P) ∧
    (∫ ω, H.brownianSum B i s ω * K.brownianSum B j t ω ∂P) =
      a i j * ∫ z, H.process z.1 z.2 * K.process z.1 z.2
        ∂timeProbabilityMeasure s.val P := by
  have : IsProbabilityMeasure P := hB.probability
  have hH := H.memLp_brownianSum_provider hB i s
  have hKt := K.memLp_brownianSum_provider hB j t
  have hpull := condExp_mul_of_stronglyMeasurable_left
    (H.measurable_brownianSum_provider hB i s).stronglyMeasurable
    (hH.integrable_mul hKt) (hKt.integrable one_le_two)
  simp only [Pi.mul_def] at hpull
  have hcond := (K.condExp_brownianSum_provider hB j s t hst).2
  refine ⟨hH.integrable_mul hKt,
    (H.integral_brownianSum_mul_provider K hB i j s).2.1, ?_⟩
  calc
    _ = ∫ ω, P[(fun ω => H.brownianSum B i s ω * K.brownianSum B j t ω) | ℱ s.val] ω ∂P :=
      (integral_condExp (ℱ.le s.val)).symm
    _ = ∫ ω, H.brownianSum B i s ω * K.brownianSum B j s ω ∂P := by
      apply integral_congr_ae
      filter_upwards [hpull, hcond] with ω hp hc
      simpa only [Pi.mul_apply, hc] using hp
    _ = _ := (H.integral_brownianSum_mul_provider K hB i j s).2.2

/-- Elementary covariance at two possibly different endpoints, obtained by
conditioning at the earlier endpoint; [BI-4.5]. -/
theorem integral_brownianSum_mul_endpoints
    (hB : IsBrownianVectorOn ℱ a T B P) (i j : ι)
    (H K : PredictableElementary ℱ T P) (s t : Set.Iic T) :
    Integrable (fun ω => H.brownianSum B i s ω * K.brownianSum B j t ω) P ∧
      Integrable (fun z => H.process z.1 z.2 * K.process z.1 z.2)
        (timeProbabilityMeasure (min s t).val P) ∧
    (∫ ω, H.brownianSum B i s ω * K.brownianSum B j t ω ∂P) =
      a i j * ∫ z, H.process z.1 z.2 * K.process z.1 z.2
        ∂timeProbabilityMeasure (min s t).val P := by
  have : IsProbabilityMeasure P := hB.probability
  refine ⟨(H.memLp_brownianSum_provider hB i s).integrable_mul
    (K.memLp_brownianSum_provider hB j t),
    (H.integral_brownianSum_mul_provider K hB i j (min s t)).2.1, ?_⟩
  obtain hst | hts := le_total s t
  · simpa only [min_eq_left hst] using (integral_brownianSum_mul_ordered hB i j H K s t hst).2.2
  · have hsym : a j i = a i j := hB.posSemidef.isHermitian.apply i j
    calc
      _ = ∫ ω, K.brownianSum B j t ω * H.brownianSum B i s ω ∂P := by
        congr 1; ext ω; exact mul_comm _ _
      _ = a j i * ∫ z, K.process z.1 z.2 * H.process z.1 z.2
          ∂timeProbabilityMeasure t.val P :=
              (integral_brownianSum_mul_ordered hB j i K H t s hts).2.2
      _ = _ := by simp only [hsym, min_eq_right hts, mul_comm (K.process _ _) (H.process _ _)]

/-- Restrict a closed-domain L² class to a smaller endpoint measure;
this continuous map passes elementary covariance to limits in [BI-4.5]. -/
noncomputable def restrictElementaryDomain [SFinite P] (u : Set.Iic T) :
    elementaryIntegralDomain ℱ T P →L[ℝ] Lp ℝ 2 (timeProbabilityMeasure u.val P) :=
  (Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp)
    (by simpa only [one_smul] using timeProbabilityMeasure_mono (P := P) u.property)).comp
      (elementaryIntegralDomain ℱ T P).subtypeL

/-- Restriction preserves the original representative almost everywhere
under the smaller measure, as required in [BI-4.5]. -/
theorem restrictElementaryDomain_ae [SFinite P] (u : Set.Iic T)
    (f : elementaryIntegralDomain ℱ T P) :
    (restrictElementaryDomain u f : ℝ≥0 × Ω → ℝ) =ᵐ[timeProbabilityMeasure u.val P] f.val :=
  Lp.coeFn_LpToLpOfMeasureLeSMul _ _ _

/-- Real L² inner products are integrals of products; [BI-4.5]. -/
theorem real_L2_inner_eq_integral_mul {A : Type*} {mA : MeasurableSpace A}
    {μ : Measure A} (f g : Lp ℝ 2 μ) :
    Integrable (fun x => f x * g x) μ ∧
      inner ℝ f g = ∫ x, f x * g x ∂μ := by
  refine ⟨(Lp.memLp f).integrable_mul (Lp.memLp g), ?_⟩
  rw [L2.inner_def]
  simp only [RCLike.inner_apply, conj_trivial]
  congr 1; ext x; exact mul_comm _ _

end PathLaws
end
