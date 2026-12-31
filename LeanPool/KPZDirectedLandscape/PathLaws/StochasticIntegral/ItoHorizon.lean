/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.StochasticIntegral.ItoLocal
public import LeanPool.KPZDirectedLandscape.PathLaws.StochasticIntegral.Ito.TimeIntegrals

/-! # Horizon restriction of Brownian integrals

Elementary inputs, their L² completions and continuous versions restrict
consistently to every deterministic endpoint in [BI-3.4a].
-/

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

/-- Restriction of an elementary integrand clips its cells and discards
coefficients whose original left endpoint lies after the new horizon;
this is the deterministic restriction used in [BI-3.4a]. -/
noncomputable def PredictableElementary.restrictHorizon
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {T : ℝ≥0} {P : Measure Ω} (H : PredictableElementary ℱ T P) (u : Set.Iic T) :
    PredictableElementary ℱ u.val P where
  count := H.count
  left := fun k => ⟨min (H.left k).val u.val, min_le_right _ _⟩
  right := fun k => ⟨min (H.right k).val u.val, min_le_right _ _⟩
  left_le_right := fun k => min_le_min_right u.val (H.left_le_right k)
  coeff := fun k => if (H.left k).val ≤ u.val then H.coeff k else 0
  measurable_coeff := by
    intro k
    change Measurable[ℱ (min (H.left k).val u.val)]
      (if (H.left k).val ≤ u.val then H.coeff k else 0)
    by_cases hk : (H.left k).val ≤ u.val
    · rw [ite_eq_left hk, min_eq_left hk]
      exact H.measurable_coeff k
    · simp only [ite_eq_right hk]
      exact measurable_const
  memLp_coeff := by
    intro k
    by_cases hk : (H.left k).val ≤ u.val
    · simpa only [ite_eq_left hk] using H.memLp_coeff k
    · simpa only [ite_eq_right hk] using (MemLp.zero : MemLp (0 : Ω → ℝ) 2 P)

/-- On the shorter time interval restriction preserves the literal
elementary process, including repeated or empty cells; [BI-3.4a]. -/
theorem PredictableElementary.restrictHorizon_process
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {T : ℝ≥0} {P : Measure Ω} (H : PredictableElementary ℱ T P) (u : Set.Iic T)
    (v : ℝ≥0) (hv : v ≤ u.val) (ω : Ω) :
    (H.restrictHorizon u).process v ω = H.process v ω := by
  classical
  dsimp only [PredictableElementary.process, PredictableElementary.restrictHorizon]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : (H.left k).val ≤ u.val
  · simp only [ite_eq_left hk, min_eq_left hk, le_min_iff, hv, and_true]
  · have hl : ¬ (H.left k).val < v := not_lt.mpr (hv.trans (not_le.mp hk).le)
    have hu : ¬ min (H.left k).val u.val < v := by
      rw [min_eq_right (not_le.mp hk).le]
      exact not_lt.mpr hv
    simp only [ite_eq_right hk, hu, hl, false_and, ite_false]

/-- Elementary Brownian sums commute with deterministic horizon
restriction, at every endpoint of that horizon; [BI-3.4a]. -/
theorem PredictableElementary.restrictHorizon_brownianSum
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    (H : PredictableElementary ℱ T P) (u : Set.Iic T)
    (B : Set.Iic T → Ω → EuclideanSpace ℝ ι) (i : ι) (v : Set.Iic u.val) :
    (H.restrictHorizon u).brownianSum (fun t ω => B ⟨t.val, t.property.trans u.property⟩ ω) i v =
      H.brownianSum B i ⟨v.val, v.property.trans u.property⟩ := by
  classical
  funext ω
  dsimp only [PredictableElementary.brownianSum, PredictableElementary.restrictHorizon]
  apply Finset.sum_congr rfl
  intro k _
  have hclip (t : Set.Iic T) :
      (⟨min (min t.val u.val) v.val,
          (min_le_right _ _).trans (v.property.trans u.property)⟩ : Set.Iic T) =
        min t ⟨v.val, v.property.trans u.property⟩ := by
    apply Subtype.ext
    change min (min t.val u.val) v.val = min t.val v.val
    rw [min_assoc, min_eq_right (α := ℝ≥0) v.property]
  change (if (H.left k).val ≤ u.val then H.coeff k else 0) ω *
    (B ⟨min (min (H.right k).val u.val) v.val,
        (min_le_right _ _).trans (v.property.trans u.property)⟩ ω i -
      B ⟨min (min (H.left k).val u.val) v.val,
          (min_le_right _ _).trans (v.property.trans u.property)⟩ ω i) = _
  simp only [hclip]
  by_cases hk : (H.left k).val ≤ u.val
  · rw [ite_eq_left hk]
  · rw [ite_eq_right hk, Pi.zero_apply, zero_mul]
    have hl : (⟨v.val, v.property.trans u.property⟩ : Set.Iic T) ≤ H.left k :=
      v.property.trans (not_le.mp hk).le
    rw [min_eq_right hl, min_eq_right (hl.trans (H.left_le_right k)), sub_self, mul_zero]

/-- Deterministic restriction of an L2 input remains in the closed
elementary domain. This follows by restricting its elementary approximants;
no predictable-domain characterization is added as a premise; [BI-3.4a]. -/
theorem restrictElementaryDomain_mem
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {T : ℝ≥0} {P : Measure Ω} [IsProbabilityMeasure P]
    (u : Set.Iic T) (f : elementaryIntegralDomain ℱ T P) :
    restrictElementaryDomain u f ∈ elementaryIntegralDomain ℱ u.val P := by
  obtain ⟨H, g, hg, hlim⟩ := (mem_elementaryIntegralDomain_iff_provider f.val).mp f.property
  let gn : ℕ → elementaryIntegralDomain ℱ T P := fun n =>
    elementaryDomainInclusion ⟨g n, H n, hg n⟩
  have hgn : Tendsto gn atTop (𝓝 f) := tendsto_subtype_rng.mpr hlim
  apply (mem_elementaryIntegralDomain_iff_provider _).mpr
  refine ⟨fun n => (H n).restrictHorizon u, fun n => restrictElementaryDomain u (gn n),
    ?_, (restrictElementaryDomain u).continuous.tendsto f |>.comp hgn⟩
  intro n
  have hsmall : timeProbabilityMeasure u.val P ≤ timeProbabilityMeasure T P :=
    timeProbabilityMeasure_mono u.property
  filter_upwards [restrictElementaryDomain_ae u (gn n),
    ae_mono hsmall (hg n), ae_timeProbabilityMeasure_mem_Ioc u.val P] with z hz hgω hzt
  exact hz.trans (hgω.trans ((H n).restrictHorizon_process u z.1 hzt.2 z.2).symm)

/-- The closed-domain restriction is a continuous linear map with the
original representative on the shorter interval; [BI-3.4a]. -/
noncomputable def restrictClosedElementaryDomain
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {T : ℝ≥0} {P : Measure Ω} [IsProbabilityMeasure P] (u : Set.Iic T) :
    elementaryIntegralDomain ℱ T P →L[ℝ] elementaryIntegralDomain ℱ u.val P :=
  (restrictElementaryDomain u).codRestrict _ (restrictElementaryDomain_mem u)

/-- The L2 Brownian integral commutes with deterministic horizon
restriction. Equality of elementary sums passes to the completed domains
by continuity; this identifies the same integral at shorter endpoints
in [BI-3.4a]. -/
theorem brownianIntegralL2_restrictHorizon
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Matrix ι ι ℝ} {B : Set.Iic T → Ω → EuclideanSpace ℝ ι}
    (hB : IsBrownianVectorOn ℱ a T B P) (i : ι) (u : Set.Iic T) (v : Set.Iic u.val)
    (f : elementaryIntegralDomain ℱ T P) :
    brownianIntegralL2 (hB.restrict_provider u.property) i v (restrictClosedElementaryDomain u f) =
      brownianIntegralL2 hB i ⟨v.val, v.property.trans u.property⟩ f := by
  have : IsProbabilityMeasure P := hB.probability
  refine denseRange_elementaryDomainInclusion.induction_on (p := fun g =>
    brownianIntegralL2 (hB.restrict_provider u.property) i v (restrictClosedElementaryDomain u g) =
      brownianIntegralL2 hB i ⟨v.val, v.property.trans u.property⟩ g) f ?_ ?_
  · exact isClosed_eq ((brownianIntegralL2 (hB.restrict_provider u.property) i v).continuous.comp
      (restrictClosedElementaryDomain u).continuous) (brownianIntegralL2 hB i _).continuous
  intro g
  let H := elementaryRepresentation g
  let g' := elementaryDomainInclusion g
  have hg : ∀ᵐ z ∂timeProbabilityMeasure T P, g'.val z = H.process z.1 z.2 :=
    elementaryRepresentation_ae g
  have hgsmall : ∀ᵐ z ∂timeProbabilityMeasure u.val P,
      (restrictClosedElementaryDomain u g').val z = (H.restrictHorizon u).process z.1 z.2 := by
    filter_upwards [restrictElementaryDomain_ae u g',
      ae_mono (timeProbabilityMeasure_mono (P := P) u.property) hg,
      ae_timeProbabilityMeasure_mem_Ioc u.val P] with z hz hgω hzt
    exact hz.trans (hgω.trans (H.restrictHorizon_process u z.1 hzt.2 z.2).symm)
  apply Lp.ext
  exact (brownianIntegralL2_elementary_provider (hB.restrict_provider u.property) i v
    (H.restrictHorizon u) (restrictClosedElementaryDomain u g') hgsmall).trans
      ((Filter.EventuallyEq.of_eq (H.restrictHorizon_brownianSum u B i v)).trans
        (brownianIntegralL2_elementary_provider hB i _ H g' hg).symm)

/-- A continuous integral restricts to the same continuous integral on
every shorter deterministic horizon; [BI-3.4a]. -/
theorem IsContinuousBrownianIntegral.restrictHorizon
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {a : Matrix ι ι ℝ} {B : Set.Iic T → Ω → EuclideanSpace ℝ ι}
    {hB : IsBrownianVectorOn ℱ a T B P} {i : ι}
    {f : elementaryIntegralDomain ℱ T P} {I : Set.Iic T → Ω → ℝ}
    (hI : IsContinuousBrownianIntegral hB i f I) (u : Set.Iic T) :
    letI : IsProbabilityMeasure P := hB.probability
    IsContinuousBrownianIntegral (hB.restrict_provider u.property) i
        (restrictClosedElementaryDomain u f)
      (fun v ω => I ⟨v.val, v.property.trans u.property⟩ ω) := by
  have : IsProbabilityMeasure P := hB.probability
  refine ⟨fun v => hI.1 ⟨v.val, v.property.trans u.property⟩, ?_, ?_⟩
  · filter_upwards [hI.2.1] with ω hc
    exact hc.comp (continuous_subtypeVal.subtype_mk _)
  · intro v
    rw [brownianIntegralL2_restrictHorizon hB i u v f]
    exact hI.2.2 ⟨v.val, v.property.trans u.property⟩

/-- Restrict a closed-horizon C12 function to a shorter time interval;
the one-sided endpoint derivative follows by restriction of its original
within derivative; [BI-3.4a]. -/
def C12Function.restrictHorizon
    {ι : Type*} [Fintype ι] {T : ℝ≥0} (F : C12Function ι T) (u : Set.Iic T) :
    C12Function ι u.val where
  toFun := F.toFun
  timeDeriv := F.timeDeriv
  spatialC2 := ⟨fun v => F.spatialC2.1 ⟨v.val, v.property.trans u.property⟩,
    F.spatialC2.2.comp
      (((continuous_fst.subtypeVal).subtype_mk (fun z => z.1.property.trans u.property)).prodMk
          continuous_snd)⟩
  continuous := F.continuous.comp
    (((continuous_fst.subtypeVal).subtype_mk (fun z => z.1.property.trans u.property)).prodMk
        continuous_snd)
  continuous_gradient := F.continuous_gradient.comp
    (((continuous_fst.subtypeVal).subtype_mk (fun z => z.1.property.trans u.property)).prodMk
        continuous_snd)
  continuous_timeDeriv := F.continuous_timeDeriv.comp
    (((continuous_fst.subtypeVal).subtype_mk (fun z => z.1.property.trans u.property)).prodMk
        continuous_snd)
  hasDerivWithinAt := by
    intro v x
    exact (F.hasDerivWithinAt ⟨v.val, v.property.trans u.property⟩ x).mono
      (fun t ht => ⟨ht.1, ht.2.trans (NNReal.coe_le_coe.mpr u.property)⟩)


end PathLaws

end
