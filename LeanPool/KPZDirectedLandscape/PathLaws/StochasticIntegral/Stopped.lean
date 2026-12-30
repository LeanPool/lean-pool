/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P14StoppedIntegral.StoppedIntervalIntegrand
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P14StoppedIntegral.IsContinuousAdaptedOn

public import LeanPool.KPZDirectedLandscape.PathLaws.StochasticIntegral.StoppedAux
public import LeanPool.KPZDirectedLandscape.PathLaws.Markov.ClosedSetHit

/-! # Stopped -/

@[expose] public section

/-! # Stopped Brownian integrands

Stopping-interval masks used in [BI-3.4a], [BI-4.1] and [BI-4.5].
-/

namespace PathLaws

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

/-! ### The literal stopped integrand -/

private theorem measurableSet_predictable_after_stop
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0}
    (σ : Ω → Set.Iic T)
    (hσ : IsStoppingTime ℱ (fun ω => ((σ ω).val : WithTop ℝ≥0))) :
    MeasurableSet[ℱ.predictable] {z : ℝ≥0 × Ω | (σ z.2).val < z.1} := by
  -- The strict stochastic upper interval is a countable union of generators.
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  have heq : {z : ℝ≥0 × Ω | (σ z.2).val < z.1} =
      ⋃ q ∈ D, Set.Ioi q ×ˢ {ω | (σ ω).val ≤ q} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod, Set.mem_Ioi]
    constructor
    · intro hz
      obtain ⟨q, hqD, hq⟩ := hDd.exists_between hz
      exact ⟨q, hqD, hq.2, hq.1.le⟩
    · rintro ⟨q, _, hq, hσq⟩
      exact hσq.trans_lt hq
  rw [heq]
  apply MeasurableSet.biUnion hDc
  intro q _
  apply measurableSet_predictable_Ioi_prod
  simpa only [WithTop.coe_le_coe] using hσ.measurableSet_le q

/-- Multiplication by the bounded stopping-interval mask preserves
predictability in the same filtration. The mask is adapted and
left-continuous on positive times. This is the predictable-integrand step
in [BI-3.4a] and [BI-4.5]. -/
theorem isStronglyPredictable_stoppedIntervalIntegrand_provider
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0}
    {H : ℝ≥0 → Ω → ℝ} (hH : IsStronglyPredictable ℱ H)
    (σ τ : Ω → Set.Iic T)
    (hσ : IsStoppingTime ℱ (fun ω => ((σ ω).val : WithTop ℝ≥0)))
    (hτ : IsStoppingTime ℱ (fun ω => ((τ ω).val : WithTop ℝ≥0))) :
    IsStronglyPredictable ℱ (stoppedIntervalIntegrand H σ τ) := by
  -- Intersect the lower strict interval with the complement of the upper one.
  have hmask : MeasurableSet[ℱ.predictable]
      {z : ℝ≥0 × Ω | (σ z.2).val < z.1 ∧ z.1 ≤ (τ z.2).val} := by
    have heq : {z : ℝ≥0 × Ω | (σ z.2).val < z.1 ∧ z.1 ≤ (τ z.2).val} =
        {z : ℝ≥0 × Ω | (σ z.2).val < z.1} ∩
          {z : ℝ≥0 × Ω | (τ z.2).val < z.1}ᶜ := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]
    rw [heq]
    exact (measurableSet_predictable_after_stop σ hσ).inter
      (measurableSet_predictable_after_stop τ hτ).compl
  -- Restrict the predictable input to this predictable set.
  have heq : Function.uncurry (stoppedIntervalIntegrand H σ τ) =
      {z : ℝ≥0 × Ω | (σ z.2).val < z.1 ∧ z.1 ≤ (τ z.2).val}.indicator
        (Function.uncurry H) := by
    funext z
    simp only [Function.uncurry, stoppedIntervalIntegrand, Set.indicator_apply,
      Set.mem_ofPred_eq]
  change StronglyMeasurable[ℱ.predictable] _
  rw [heq]
  exact hH.indicator hmask

/-- Every predictable time-probability square-integrable integrand
belongs to the closed elementary domain. Membership is a conclusion,
rather than an extra stochastic-calculus hypothesis. This supplies the
general predictable inputs in the stopping statement of [BI-3.4a]; its
local inputs satisfy the L² premise after stopping their accumulated
squared time integral. It also applies to the masked inputs of [BI-4.5]. -/
theorem mem_elementaryIntegralDomain_of_predictable_provider
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    [IsProbabilityMeasure P] (H : ℝ≥0 → Ω → ℝ)
    (hHpredictable : IsStronglyPredictable ℱ H)
    (hH : MemLp (fun z : ℝ≥0 × Ω => H z.1 z.2) 2
      (timeProbabilityMeasure T P)) :
    hH.toLp (fun z : ℝ≥0 × Ω => H z.1 z.2) ∈
      elementaryIntegralDomain ℱ T P := by
  -- Predictable generators give elementary classes; simple-function density closes the domain.
  have hclosed : IsClosed (elementaryIntegralDomain ℱ T P : Set
      (Lp ℝ 2 (timeProbabilityMeasure T P))) := Submodule.isClosed_topologicalClosure _
  have : IsFiniteMeasure (timeProbabilityMeasure T P) := by
    unfold timeProbabilityMeasure
    infer_instance
  exact mem_closedSubmodule_of_stronglyMeasurable (predictable_le_product ℱ)
    (elementaryIntegralDomain ℱ T P) hclosed
    (fun s hs => predictable_indicator_mem_domain ℱ T P s hs)
    (fun z => H z.1 z.2) hHpredictable hH


private theorem domain_aestronglyMeasurable
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    (f : elementaryIntegralDomain ℱ T P) :
    AEStronglyMeasurable[ℱ.predictable] f.val (timeProbabilityMeasure T P) := by
  -- Predictably measurable L² classes form a closed subspace.
  let D := lpMeas ℝ ℝ ℱ.predictable 2 (timeProbabilityMeasure T P)
  have hgen : Submodule.span ℝ
      {g : Lp ℝ 2 (timeProbabilityMeasure T P) | ∃ K : PredictableElementary ℱ T P,
        ∀ᵐ z ∂timeProbabilityMeasure T P, g z = K.process z.1 z.2} ≤ D := by
    apply Submodule.span_le.mpr
    rintro g ⟨K, hK⟩
    exact K.isStronglyPredictable_provider.aestronglyMeasurable.congr (Filter.EventuallyEq.symm hK)
  have hclosed : IsClosed (D : Set (Lp ℝ 2 (timeProbabilityMeasure T P))) :=
    isClosed_aestronglyMeasurable (predictable_le_product ℱ)
  exact (Submodule.topologicalClosure_minimal _ hgen hclosed) f.property

private theorem memLp_stopped_predictable
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    (H : ℝ≥0 → Ω → ℝ) (hHp : IsStronglyPredictable ℱ H)
    (hH : MemLp (fun z : ℝ≥0 × Ω => H z.1 z.2) 2 (timeProbabilityMeasure T P))
    (σ τ : Ω → Set.Iic T)
    (hσ : IsStoppingTime ℱ (fun ω => ((σ ω).val : WithTop ℝ≥0)))
    (hτ : IsStoppingTime ℱ (fun ω => ((τ ω).val : WithTop ℝ≥0))) :
    MemLp (fun z => stoppedIntervalIntegrand H σ τ z.1 z.2) 2
      (timeProbabilityMeasure T P) := by
  have hp := isStronglyPredictable_stoppedIntervalIntegrand_provider hHp σ τ hσ hτ
  apply hH.of_le ((hp.mono (predictable_le_product ℱ)).aestronglyMeasurable)
  exact Eventually.of_forall (fun z => by
    change ‖stoppedIntervalIntegrand H σ τ z.1 z.2‖ ≤ ‖H z.1 z.2‖
    dsimp only [stoppedIntervalIntegrand]
    split <;> simp)

/-- A continuous adapted, time-probability square-integrable process,
masked between bounded stopping times, is square integrable and belongs
to the closed elementary domain. Actual predictable elementary processes
approximate its class in L². Only almost sure path continuity is required;
no completeness or right-continuity of the filtration is assumed.
This supplies membership for the continuous integrands in [BI-3.4a],
the pre-entry integrand in [BI-4.1], and the bounded integrands in [BI-4.5]. -/
theorem stoppedIntervalIntegrand_mem_and_approx_of_continuous_adapted_provider
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    [IsProbabilityMeasure P] (H : ℝ≥0 → Ω → ℝ)
    (hHregular : IsContinuousAdaptedOn ℱ T P H)
    (hH : MemLp (fun z : ℝ≥0 × Ω => H z.1 z.2) 2
      (timeProbabilityMeasure T P))
    (σ τ : Ω → Set.Iic T)
    (hσ : IsStoppingTime ℱ (fun ω => ((σ ω).val : WithTop ℝ≥0)))
    (hτ : IsStoppingTime ℱ (fun ω => ((τ ω).val : WithTop ℝ≥0))) :
    MemLp (fun z => stoppedIntervalIntegrand H σ τ z.1 z.2) 2
        (timeProbabilityMeasure T P) ∧
      ∃ f : elementaryIntegralDomain ℱ T P,
        (∀ᵐ z ∂timeProbabilityMeasure T P,
          f.val z = stoppedIntervalIntegrand H σ τ z.1 z.2) ∧
        ∃ (K : ℕ → PredictableElementary ℱ T P)
          (g : ℕ → Lp ℝ 2 (timeProbabilityMeasure T P)),
          (∀ n, ∀ᵐ z ∂timeProbabilityMeasure T P,
            g n z = (K n).process z.1 z.2) ∧
          Tendsto g atTop (𝓝 f.val) := by
  -- Left-endpoint approximations supply a predictable representative on the same filtration.
  have hf := aestronglyMeasurable_predictable_of_continuous_adapted hHregular
  let H' := fun v ω => hf.mk (fun z : ℝ≥0 × Ω => H z.1 z.2) (v, ω)
  have hHp : IsStronglyPredictable ℱ H' := hf.stronglyMeasurable_mk
  have hH' : MemLp (fun z : ℝ≥0 × Ω => H' z.1 z.2) 2 (timeProbabilityMeasure T P) :=
    hH.ae_eq hf.ae_eq_mk
  have hM := memLp_stopped_predictable H' hHp hH' σ τ hσ hτ
  have hMp := isStronglyPredictable_stoppedIntervalIntegrand_provider hHp σ τ hσ hτ
  have hdom := mem_elementaryIntegralDomain_of_predictable_provider _ hMp hM
  have he : (fun z : ℝ≥0 × Ω => stoppedIntervalIntegrand H' σ τ z.1 z.2) =ᵐ[timeProbabilityMeasure T
    P]
      (fun z => stoppedIntervalIntegrand H σ τ z.1 z.2) := by
    filter_upwards [hf.ae_eq_mk] with z hz
    dsimp only [stoppedIntervalIntegrand, H']
    rw [hz]
  refine ⟨hM.ae_eq he, ⟨hM.toLp _, hdom⟩, hM.coeFn_toLp.trans he, ?_⟩
  exact (mem_elementaryIntegralDomain_iff_provider _).mp hdom


/-- The closed elementary domain is stable under stopping-interval
multiplication, even when its L² representative is not pointwise
continuous. The output represents the literal mask almost everywhere;
no representative is selected. This is the general square-integrable
stopping step in [BI-3.4a], also used in [BI-4.1] and [BI-4.5]. -/
theorem exists_stoppedIntervalInput_provider
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    [IsProbabilityMeasure P] (f : elementaryIntegralDomain ℱ T P)
    (σ τ : Ω → Set.Iic T)
    (hσ : IsStoppingTime ℱ (fun ω => ((σ ω).val : WithTop ℝ≥0)))
    (hτ : IsStoppingTime ℱ (fun ω => ((τ ω).val : WithTop ℝ≥0))) :
    ∃ g : elementaryIntegralDomain ℱ T P,
      ∀ᵐ z ∂timeProbabilityMeasure T P,
        g.val z = stoppedIntervalIntegrand (fun v ω => f.val (v, ω))
          σ τ z.1 z.2 := by
  -- Use a predictable representative of the input class, without changing the literal target.
  have hf := domain_aestronglyMeasurable f
  let H := fun v ω => hf.mk f.val (v, ω)
  have hHp : IsStronglyPredictable ℱ H := hf.stronglyMeasurable_mk
  have hH : MemLp (fun z : ℝ≥0 × Ω => H z.1 z.2) 2 (timeProbabilityMeasure T P) :=
    (Lp.memLp f.val).ae_eq hf.ae_eq_mk
  have hM := memLp_stopped_predictable H hHp hH σ τ hσ hτ
  have hMp := isStronglyPredictable_stoppedIntervalIntegrand_provider hHp σ τ hσ hτ
  have hdom := mem_elementaryIntegralDomain_of_predictable_provider _ hMp hM
  refine ⟨⟨hM.toLp _, hdom⟩, ?_⟩
  -- The mask respects almost-everywhere equality of representatives.
  filter_upwards [hM.coeFn_toLp, hf.ae_eq_mk] with z hz hzf
  rw [hz]
  dsimp only [stoppedIntervalIntegrand, H]
  rw [hzf]


private theorem exists_prefix_input
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω} [IsProbabilityMeasure P]
    (f : elementaryIntegralDomain ℱ T P) (τ : Ω → Set.Iic T)
    (hτ : IsStoppingTime ℱ (fun ω => ((τ ω).val : WithTop ℝ≥0))) :
    ∃ g : elementaryIntegralDomain ℱ T P, ∀ᵐ z ∂timeProbabilityMeasure T P,
      g.val z = if z.1 ≤ (τ z.2).val then f.val z else 0 := by
  obtain ⟨g, hg⟩ := exists_stoppedIntervalInput_provider f (fun _ => ⟨0, T.val_nonneg⟩) τ
    (isStoppingTime_const ℱ 0) hτ
  refine ⟨g, ?_⟩
  filter_upwards [hg, ae_timeProbabilityMeasure_mem_Ioc T P] with z hz ht
  simpa only [stoppedIntervalIntegrand, ht.1, true_and] using hz

/-- Stopping a continuous Brownian integral gives a continuous integral
version of the interval-multiplied input. On one event, for every endpoint
`u`, it equals `I_(u ∧ τ) - I_(u ∧ σ)`. In particular, at the horizon it
is `I_τ - I_σ`. Equal stops and stops at zero or the cap are included.
This is the square-integrable stopped identity of [BI-3.4a], used before
support entry in [BI-4.1] and under the Gibbs law in [BI-4.5]. -/
theorem IsContinuousBrownianIntegral.stopped_interval_provider
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {a : Matrix ι ι ℝ} {B : Set.Iic T → Ω → EuclideanSpace ℝ ι}
    {hB : IsBrownianVectorOn ℱ a T B P} {i : ι}
    {f : elementaryIntegralDomain ℱ T P} {I : Set.Iic T → Ω → ℝ}
    (hI : IsContinuousBrownianIntegral hB i f I)
    (σ τ : Ω → Set.Iic T)
    (hσ : IsStoppingTime ℱ (fun ω => ((σ ω).val : WithTop ℝ≥0)))
    (hτ : IsStoppingTime ℱ (fun ω => ((τ ω).val : WithTop ℝ≥0)))
    (hστ : ∀ ω, σ ω ≤ τ ω) :
    ∃ (g : elementaryIntegralDomain ℱ T P) (J : Set.Iic T → Ω → ℝ),
      (∀ᵐ z ∂timeProbabilityMeasure T P,
        g.val z = stoppedIntervalIntegrand (fun v ω => f.val (v, ω))
          σ τ z.1 z.2) ∧
      IsContinuousBrownianIntegral hB i g J ∧
      ∀ᵐ ω ∂P, ∀ u : Set.Iic T,
        J u ω = I (min u (τ ω)) ω - I (min u (σ ω)) ω := by
  classical
  have : IsProbabilityMeasure P := hB.probability
  obtain ⟨g, hg⟩ := exists_stoppedIntervalInput_provider f σ τ hσ hτ
  obtain ⟨J, hJ⟩ := exists_continuousBrownianIntegral_provider hB i g
  refine ⟨g, J, hg, hJ, ?_⟩
  -- At a deterministic endpoint, apply the prefix identity at both clipped stops.
  have hfixed (u : Set.Iic T) : J u =ᵐ[P]
      (fun ω => I (min u (τ ω)) ω - I (min u (σ ω)) ω) := by
    have hτu : IsStoppingTime ℱ (fun ω => ((min u (τ ω)).val : WithTop ℝ≥0)) := by
      convert hτ.min_const u.val using 1
      funext ω
      change ((min u.val (τ ω).val : ℝ≥0) : WithTop ℝ≥0) = _
      simp only [WithTop.coe_min, min_comm]
    have hσu : IsStoppingTime ℱ (fun ω => ((min u (σ ω)).val : WithTop ℝ≥0)) := by
      convert hσ.min_const u.val using 1
      funext ω
      change ((min u.val (σ ω).val : ℝ≥0) : WithTop ℝ≥0) = _
      simp only [WithTop.coe_min, min_comm]
    obtain ⟨d, hd⟩ := exists_prefix_input g (fun _ => u) (isStoppingTime_const ℱ u.val)
    obtain ⟨dτ, hdτ⟩ := exists_prefix_input f (fun ω => min u (τ ω)) hτu
    obtain ⟨dσ, hdσ⟩ := exists_prefix_input f (fun ω => min u (σ ω)) hσu
    have heq : d = dτ - dσ := by
      apply Subtype.ext
      apply Lp.ext
      filter_upwards [hd, hdτ, hdσ, hg, Lp.coeFn_sub dτ.val dσ.val] with z hd' ht hs hg' hsub
      change d.val z = (dτ.val - dσ.val) z
      rw [hd', hsub, Pi.sub_apply, ht, hs, hg']
      change (if z.1 ≤ u.val then
        (if (σ z.2).val < z.1 ∧ z.1 ≤ (τ z.2).val then f.val z else 0) else 0) =
        (if z.1 ≤ min u.val (τ z.2).val then f.val z else 0) -
          (if z.1 ≤ min u.val (σ z.2).val then f.val z else 0)
      by_cases hu : z.1 ≤ u.val <;> by_cases ht : z.1 ≤ (τ z.2).val <;>
        by_cases hs : z.1 ≤ (σ z.2).val
      all_goals simp only [le_min_iff, lt_iff_not_ge, hu, ht, hs, not_true_eq_false,
        not_false_eq_true, and_self, false_and, and_false, ite_true, ite_false,
        sub_zero, sub_self]
      exact False.elim (ht (hs.trans (hστ z.2)))
    have hdu := integral_at_stop_of_input hJ (fun _ => u)
      (isStoppingTime_const ℱ u.val) d hd
    have htu := integral_at_stop_of_input hI (fun ω => min u (τ ω)) hτu dτ hdτ
    have hsu := integral_at_stop_of_input hI (fun ω => min u (σ ω)) hσu dσ hdσ
    rw [heq, map_sub] at hdu
    filter_upwards [hdu, htu, hsu,
      Lp.coeFn_sub (brownianIntegralL2 hB i ⟨T, le_rfl⟩ dτ)
        (brownianIntegralL2 hB i ⟨T, le_rfl⟩ dσ)] with ω hj ht hs hsub
    rw [hsub, Pi.sub_apply, ht, hs] at hj
    exact hj.symm
  -- Continuity makes the deterministic identities simultaneous for every endpoint.
  exact ae_forall_eq_of_continuous hJ.2.1
    (hI.2.1.mono (fun ω hc =>
      (hc.comp (continuous_id.min continuous_const)).sub
        (hc.comp (continuous_id.min continuous_const)))) hfixed


/-- If the stopped integrand vanishes in time and probability, the
corresponding increments of its continuous Brownian integral vanish on
one event for all endpoints. This implements the pre-support-entry
vanishing in [BI-4.1] and the cutoff consistency used by [BI-3.4a]. -/
theorem IsContinuousBrownianIntegral.stopped_interval_zero_provider
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {a : Matrix ι ι ℝ} {B : Set.Iic T → Ω → EuclideanSpace ℝ ι}
    {hB : IsBrownianVectorOn ℱ a T B P} {i : ι}
    {f : elementaryIntegralDomain ℱ T P} {I : Set.Iic T → Ω → ℝ}
    (hI : IsContinuousBrownianIntegral hB i f I)
    (σ τ : Ω → Set.Iic T)
    (hσ : IsStoppingTime ℱ (fun ω => ((σ ω).val : WithTop ℝ≥0)))
    (hτ : IsStoppingTime ℱ (fun ω => ((τ ω).val : WithTop ℝ≥0)))
    (hστ : ∀ ω, σ ω ≤ τ ω)
    (hzero : ∀ᵐ z ∂timeProbabilityMeasure T P,
      stoppedIntervalIntegrand (fun v ω => f.val (v, ω)) σ τ z.1 z.2 = 0) :
    ∀ᵐ ω ∂P, ∀ u : Set.Iic T,
      I (min u (τ ω)) ω - I (min u (σ ω)) ω = 0 := by
  have : IsProbabilityMeasure P := hB.probability
  obtain ⟨g, J, hg, hJ, hstop⟩ := hI.stopped_interval_provider σ τ hσ hτ hστ
  have hg0 : g = 0 := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [hg, hzero, Lp.coeFn_zero (E := ℝ) (p := 2)
      (μ := timeProbabilityMeasure T P)] with z hz hz0 h0
    change g.val z = (0 : Lp ℝ 2 (timeProbabilityMeasure T P)) z
    rw [hz, hz0, h0]
    rfl
  have hJ0 : ∀ᵐ ω ∂P, ∀ u, J u ω = 0 := by
    apply ae_forall_eq_of_continuous hJ.2.1 (Eventually.of_forall (fun _ => continuous_const))
    intro u
    have he := hJ.2.2 u
    rw [hg0, map_zero] at he
    exact he.trans (Lp.coeFn_zero (E := ℝ) (p := 2) (μ := P))
  filter_upwards [hstop, hJ0] with ω hs hz
  exact fun u => (hs u).symm.trans (hz u)


private theorem stopped_terminal_input
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {a : Matrix ι ι ℝ} {B : Set.Iic T → Ω → EuclideanSpace ℝ ι}
    {hB : IsBrownianVectorOn ℱ a T B P} {i : ι}
    {f : elementaryIntegralDomain ℱ T P} {I : Set.Iic T → Ω → ℝ}
    (hI : IsContinuousBrownianIntegral hB i f I) (σ τ : Ω → Set.Iic T)
    (hσ : IsStoppingTime ℱ (fun ω => ((σ ω).val : WithTop ℝ≥0)))
    (hτ : IsStoppingTime ℱ (fun ω => ((τ ω).val : WithTop ℝ≥0)))
    (hστ : ∀ ω, σ ω ≤ τ ω) :
    ∃ g : elementaryIntegralDomain ℱ T P,
      (∀ᵐ z ∂timeProbabilityMeasure T P,
        g.val z = stoppedIntervalIntegrand (fun v ω => f.val (v, ω)) σ τ z.1 z.2) ∧
      (fun ω => I (τ ω) ω - I (σ ω) ω) =ᵐ[P]
        (brownianIntegralL2 hB i ⟨T, le_rfl⟩ g : Ω → ℝ) := by
  obtain ⟨g, J, hg, hJ, hs⟩ := hI.stopped_interval_provider σ τ hσ hτ hστ
  refine ⟨g, hg, ?_⟩
  have hmin (r : Set.Iic T) : min ⟨T, le_rfl⟩ r = r := min_eq_right r.property
  have ht : J ⟨T, le_rfl⟩ =ᵐ[P] (fun ω => I (τ ω) ω - I (σ ω) ω) :=
    hs.mono (fun ω hω => by simpa only [hmin] using hω ⟨T, le_rfl⟩)
  exact ht.symm.trans (hJ.2.2 _)

/-- The stopped coordinate isometry, including integrability; [BI-3.4a], [BI-4.5]. -/
theorem IsContinuousBrownianIntegral.stopped_isometry_provider
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {a : Matrix ι ι ℝ} {B : Set.Iic T → Ω → EuclideanSpace ℝ ι}
    {hB : IsBrownianVectorOn ℱ a T B P} {i : ι}
    {f : elementaryIntegralDomain ℱ T P} {I : Set.Iic T → Ω → ℝ}
    (hI : IsContinuousBrownianIntegral hB i f I)
    (σ τ : Ω → Set.Iic T)
    (hσ : IsStoppingTime ℱ (fun ω => ((σ ω).val : WithTop ℝ≥0)))
    (hτ : IsStoppingTime ℱ (fun ω => ((τ ω).val : WithTop ℝ≥0)))
    (hστ : ∀ ω, σ ω ≤ τ ω) :
    MemLp (fun ω => I (τ ω) ω - I (σ ω) ω) 2 P ∧
      Integrable (fun ω => (I (τ ω) ω - I (σ ω) ω) ^ 2) P ∧
      Integrable (fun z =>
        (stoppedIntervalIntegrand (fun v ω => f.val (v, ω))
          σ τ z.1 z.2) ^ 2) (timeProbabilityMeasure T P) ∧
      (∫ ω, (I (τ ω) ω - I (σ ω) ω) ^ 2 ∂P) =
        a i i * ∫ z,
          (stoppedIntervalIntegrand (fun v ω => f.val (v, ω))
            σ τ z.1 z.2) ^ 2 ∂timeProbabilityMeasure T P := by
  obtain ⟨g, hg, he⟩ := stopped_terminal_input hI σ τ hσ hτ hστ
  have hi := brownianIntegralL2_isometry_provider hB i ⟨T, le_rfl⟩ g
  refine ⟨(Lp.memLp _).ae_eq he.symm, hi.1.congr (Filter.EventuallyEq.pow_const he 2).symm,
    hi.2.1.congr (Filter.EventuallyEq.pow_const hg 2), ?_⟩
  calc
    _ = ∫ ω, (brownianIntegralL2 hB i ⟨T, le_rfl⟩ g ω) ^ 2 ∂P :=
      integral_congr_ae (Filter.EventuallyEq.pow_const he 2)
    _ = a i i * ∫ z, (g.val z) ^ 2 ∂timeProbabilityMeasure T P := hi.2.2
    _ = _ := congrArg (fun x : ℝ => a i i * x)
      (integral_congr_ae (Filter.EventuallyEq.pow_const hg 2))


/-- Covariance of stopped coordinate integrals in the specified filtration; [BI-4.5]. -/
theorem IsContinuousBrownianIntegral.stopped_cross_provider
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {a : Matrix ι ι ℝ} {B : Set.Iic T → Ω → EuclideanSpace ℝ ι}
    {hB : IsBrownianVectorOn ℱ a T B P} {i j : ι}
    {f g : elementaryIntegralDomain ℱ T P}
    {I J : Set.Iic T → Ω → ℝ}
    (hI : IsContinuousBrownianIntegral hB i f I)
    (hJ : IsContinuousBrownianIntegral hB j g J)
    (σ τ σ' τ' : Ω → Set.Iic T)
    (hσ : IsStoppingTime ℱ (fun ω => ((σ ω).val : WithTop ℝ≥0)))
    (hτ : IsStoppingTime ℱ (fun ω => ((τ ω).val : WithTop ℝ≥0)))
    (hσ' : IsStoppingTime ℱ (fun ω => ((σ' ω).val : WithTop ℝ≥0)))
    (hτ' : IsStoppingTime ℱ (fun ω => ((τ' ω).val : WithTop ℝ≥0)))
    (hστ : ∀ ω, σ ω ≤ τ ω) (hστ' : ∀ ω, σ' ω ≤ τ' ω) :
    Integrable (fun ω =>
      (I (τ ω) ω - I (σ ω) ω) * (J (τ' ω) ω - J (σ' ω) ω)) P ∧
      Integrable (fun z =>
        stoppedIntervalIntegrand (fun v ω => f.val (v, ω)) σ τ z.1 z.2 *
        stoppedIntervalIntegrand (fun v ω => g.val (v, ω)) σ' τ' z.1 z.2)
        (timeProbabilityMeasure T P) ∧
      (∫ ω, (I (τ ω) ω - I (σ ω) ω) *
        (J (τ' ω) ω - J (σ' ω) ω) ∂P) =
        a i j * ∫ z,
          stoppedIntervalIntegrand (fun v ω => f.val (v, ω)) σ τ z.1 z.2 *
          stoppedIntervalIntegrand (fun v ω => g.val (v, ω)) σ' τ' z.1 z.2
          ∂timeProbabilityMeasure T P := by
  obtain ⟨f', hf', hIf⟩ := stopped_terminal_input hI σ τ hσ hτ hστ
  obtain ⟨g', hg', hJg⟩ := stopped_terminal_input hJ σ' τ' hσ' hτ' hστ'
  have hi := brownianIntegralL2_cross_provider hB i j ⟨T, le_rfl⟩ ⟨T, le_rfl⟩ f' g'
  simp only [min_self] at hi
  refine ⟨hi.1.congr (hIf.mul hJg).symm, hi.2.1.congr (Filter.EventuallyEq.mul hf' hg'), ?_⟩
  calc
    _ = ∫ ω, brownianIntegralL2 hB i ⟨T, le_rfl⟩ f' ω *
        brownianIntegralL2 hB j ⟨T, le_rfl⟩ g' ω ∂P := integral_congr_ae (hIf.mul hJg)
    _ = a i j * ∫ z, f'.val z * g'.val z ∂timeProbabilityMeasure T P := hi.2.2
    _ = _ := congrArg (fun x : ℝ => a i j * x)
      (integral_congr_ae (Filter.EventuallyEq.mul hf' hg'))


private theorem stopped_difference_input
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {a : Matrix ι ι ℝ} {B : Set.Iic T → Ω → EuclideanSpace ℝ ι}
    {hB : IsBrownianVectorOn ℱ a T B P} {i j : ι}
    {f : elementaryIntegralDomain ℱ T P} {I J : Set.Iic T → Ω → ℝ}
    (hI : IsContinuousBrownianIntegral hB i f I) (hJ : IsContinuousBrownianIntegral hB j f J)
    (σ τ : Ω → Set.Iic T)
    (hσ : IsStoppingTime ℱ (fun ω => ((σ ω).val : WithTop ℝ≥0)))
    (hτ : IsStoppingTime ℱ (fun ω => ((τ ω).val : WithTop ℝ≥0))) (hστ : ∀ ω, σ ω ≤ τ ω) :
    ∃ g : elementaryIntegralDomain ℱ T P,
      (∀ᵐ z ∂timeProbabilityMeasure T P,
        g.val z = stoppedIntervalIntegrand (fun v ω => f.val (v, ω)) σ τ z.1 z.2) ∧
      (fun ω => (I (τ ω) ω - I (σ ω) ω) - (J (τ ω) ω - J (σ ω) ω)) =ᵐ[P]
        (fun ω => brownianIntegralL2 hB i ⟨T, le_rfl⟩ g ω -
          brownianIntegralL2 hB j ⟨T, le_rfl⟩ g ω) := by
  obtain ⟨g, hg, he⟩ := stopped_terminal_input hI σ τ hσ hτ hστ
  obtain ⟨g', hg', he'⟩ := stopped_terminal_input hJ σ τ hσ hτ hστ
  have hgg : g = g' := Subtype.ext (Lp.ext (Filter.EventuallyEq.trans hg (Filter.EventuallyEq.symm
    hg')))
  subst g'
  exact ⟨g, hg, he.sub he'⟩

/-- The stopped variance-two isometry for distinct standard coordinates; [BI-4.5]. -/
theorem stopped_brownian_difference_isometry_provider
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {B : Set.Iic T → Ω → EuclideanSpace ℝ ι}
    {hB : IsBrownianVectorOn ℱ (1 : Matrix ι ι ℝ) T B P}
    {i j : ι} (hij : i ≠ j) {f : elementaryIntegralDomain ℱ T P}
    {I J : Set.Iic T → Ω → ℝ}
    (hI : IsContinuousBrownianIntegral hB i f I)
    (hJ : IsContinuousBrownianIntegral hB j f J)
    (σ τ : Ω → Set.Iic T)
    (hσ : IsStoppingTime ℱ (fun ω => ((σ ω).val : WithTop ℝ≥0)))
    (hτ : IsStoppingTime ℱ (fun ω => ((τ ω).val : WithTop ℝ≥0)))
    (hστ : ∀ ω, σ ω ≤ τ ω) :
    MemLp (fun ω => (I (τ ω) ω - I (σ ω) ω) -
      (J (τ ω) ω - J (σ ω) ω)) 2 P ∧
      Integrable (fun ω => ((I (τ ω) ω - I (σ ω) ω) -
        (J (τ ω) ω - J (σ ω) ω)) ^ 2) P ∧
      Integrable (fun z =>
        (stoppedIntervalIntegrand (fun v ω => f.val (v, ω))
          σ τ z.1 z.2) ^ 2) (timeProbabilityMeasure T P) ∧
      (∫ ω, ((I (τ ω) ω - I (σ ω) ω) -
        (J (τ ω) ω - J (σ ω) ω)) ^ 2 ∂P) =
        2 * ∫ z,
          (stoppedIntervalIntegrand (fun v ω => f.val (v, ω))
            σ τ z.1 z.2) ^ 2 ∂timeProbabilityMeasure T P := by
  obtain ⟨g, hg, he⟩ := stopped_difference_input hI hJ σ τ hσ hτ hστ
  have hm := ((Lp.memLp (brownianIntegralL2 hB i ⟨T, le_rfl⟩ g)).sub
    (Lp.memLp (brownianIntegralL2 hB j ⟨T, le_rfl⟩ g))).ae_eq he.symm
  have hi := (brownianIntegralL2_difference_cross_provider hB i j i j ⟨T, le_rfl⟩ ⟨T,
    le_rfl⟩ g g).2.2
  simp only [min_self, Matrix.one_apply, hij, Ne.symm hij, ite_false, ite_true,
    sub_zero, one_add_one_eq_two, ← sq] at hi
  refine ⟨hm, hm.integrable_sq, (Lp.memLp g.val).integrable_sq.congr
    (Filter.EventuallyEq.pow_const hg 2), ?_⟩
  calc
    _ = ∫ ω, (brownianIntegralL2 hB i ⟨T, le_rfl⟩ g ω -
        brownianIntegralL2 hB j ⟨T, le_rfl⟩ g ω) ^ 2 ∂P :=
      integral_congr_ae (Filter.EventuallyEq.pow_const he 2)
    _ = 2 * ∫ z, (g.val z) ^ 2 ∂timeProbabilityMeasure T P := hi
    _ = _ := congrArg (fun x : ℝ => 2 * x)
      (integral_congr_ae (Filter.EventuallyEq.pow_const hg 2))


/-- Stopped integrals driven by disjoint coordinate pairs are orthogonal; [BI-4.5]. -/
theorem stopped_brownian_disjoint_pair_cross_provider
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {B : Set.Iic T → Ω → EuclideanSpace ℝ ι}
    {hB : IsBrownianVectorOn ℱ (1 : Matrix ι ι ℝ) T B P}
    {i j k l : ι} (hdisjoint : Disjoint ({i, j} : Finset ι) {k, l})
    {f g : elementaryIntegralDomain ℱ T P}
    {I₁ I₂ J₁ J₂ : Set.Iic T → Ω → ℝ}
    (hI₁ : IsContinuousBrownianIntegral hB i f I₁)
    (hI₂ : IsContinuousBrownianIntegral hB j f I₂)
    (hJ₁ : IsContinuousBrownianIntegral hB k g J₁)
    (hJ₂ : IsContinuousBrownianIntegral hB l g J₂)
    (σ τ σ' τ' : Ω → Set.Iic T)
    (hσ : IsStoppingTime ℱ (fun ω => ((σ ω).val : WithTop ℝ≥0)))
    (hτ : IsStoppingTime ℱ (fun ω => ((τ ω).val : WithTop ℝ≥0)))
    (hσ' : IsStoppingTime ℱ (fun ω => ((σ' ω).val : WithTop ℝ≥0)))
    (hτ' : IsStoppingTime ℱ (fun ω => ((τ' ω).val : WithTop ℝ≥0)))
    (hστ : ∀ ω, σ ω ≤ τ ω) (hστ' : ∀ ω, σ' ω ≤ τ' ω) :
    Integrable (fun ω =>
      ((I₁ (τ ω) ω - I₁ (σ ω) ω) - (I₂ (τ ω) ω - I₂ (σ ω) ω)) *
      ((J₁ (τ' ω) ω - J₁ (σ' ω) ω) - (J₂ (τ' ω) ω - J₂ (σ' ω) ω))) P ∧
      (∫ ω,
        ((I₁ (τ ω) ω - I₁ (σ ω) ω) - (I₂ (τ ω) ω - I₂ (σ ω) ω)) *
        ((J₁ (τ' ω) ω - J₁ (σ' ω) ω) - (J₂ (τ' ω) ω - J₂ (σ' ω) ω))
        ∂P) = 0 := by
  obtain ⟨f', _, he⟩ := stopped_difference_input hI₁ hI₂ σ τ hσ hτ hστ
  obtain ⟨g', _, he'⟩ := stopped_difference_input hJ₁ hJ₂ σ' τ' hσ' hτ' hστ'
  have hne (p : ι) (hp : p ∈ ({i, j} : Finset ι)) (q : ι) (hq : q ∈ ({k, l} : Finset ι)) :
      p ≠ q := fun h => Finset.disjoint_left.mp hdisjoint hp (h ▸ hq)
  have hi := brownianIntegralL2_difference_cross_provider hB i j k l
    ⟨T, le_rfl⟩ ⟨T, le_rfl⟩ f' g'
  have hik := hne i (by simp) k (by simp)
  have hil := hne i (by simp) l (by simp)
  have hjk := hne j (by simp) k (by simp)
  have hjl := hne j (by simp) l (by simp)
  have hz := hi.2.2
  simp only [Matrix.one_apply, hik, hil, hjk, hjl, ite_false, sub_self,
    add_zero, zero_mul] at hz
  refine ⟨hi.1.congr (he.mul he').symm, ?_⟩
  exact (integral_congr_ae (he.mul he')).trans hz

end PathLaws

end
