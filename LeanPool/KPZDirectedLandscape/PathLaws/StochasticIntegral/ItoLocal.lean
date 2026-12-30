/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.StochasticIntegral.ItoDefinitions
public import LeanPool.KPZDirectedLandscape.PathLaws.StochasticIntegral.ItoAux
public import Mathlib.MeasureTheory.Function.UniformIntegrable

/-! # Local Brownian integrals

Continuous L² inputs and energy-localized continuous integrals for [BI-3.4a].
-/

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

/-- A continuous L² integral is also a local integral of every
representative of its input; [BI-3.4a], [BI-4.5]. -/
theorem IsContinuousBrownianIntegral.isLocal
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {a : Matrix ι ι ℝ} {B : Iic T → Ω → EuclideanSpace ℝ ι}
    {hB : IsBrownianVectorOn ℱ a T B P} {i : ι}
    {f : elementaryIntegralDomain ℱ T P} {I H : Iic T → Ω → ℝ}
    (hI : IsContinuousBrownianIntegral hB i f I)
    (hf : ∀ᵐ z ∂timeProbabilityMeasure T P, ∀ hz : z.1 ≤ T,
      f.val z = H ⟨z.1, hz⟩ z.2) :
    IsLocalBrownianIntegral hB i H I := by
  -- The constant terminal localization already covers the entire horizon.
  refine ⟨hI.1, hI.2.1, fun _ _ => ⟨T, le_rfl⟩,
    fun _ => isStoppingTime_const ℱ T, fun _ _ _ _ => le_rfl,
    Eventually.of_forall (fun _ => Eventually.of_forall (fun _ => rfl)), ?_⟩
  intro n
  refine ⟨f, I, ?_, hI, Eventually.of_forall (fun _ u => ?_)⟩
  · filter_upwards [hf] with z hz hzt
    rw [hz hzt, ite_eq_left hzt]
  · rw [min_eq_left (show u ≤ (⟨T, le_rfl⟩ : Iic T) from u.property)]

/-- Continuous adapted inputs have square-integrable stopped inputs in
the closed elementary domain. Localization uses their accumulated energy,
with no expectation assumption on the original input; [BI-3.4a]. -/
theorem exists_localized_inputs_of_continuous_adapted
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {T : ℝ≥0} {P : Measure Ω} [IsProbabilityMeasure P]
    (H : Set.Iic T → Ω → ℝ)
    (hHadapted : ∀ u : Set.Iic T, Measurable[ℱ u.val] (H u))
    (hHcontinuous : ∀ᵐ ω ∂P, Continuous (fun u => H u ω)) :
    ∃ ρ : ℕ → Ω → Set.Iic T,
      (∀ n, IsStoppingTime ℱ (fun ω => ((ρ n ω).val : WithTop ℝ≥0))) ∧
      (∀ ω, Monotone (fun n => ρ n ω)) ∧
      (∀ᵐ ω ∂P, ∀ᶠ n in atTop, ρ n ω = ⟨T, le_rfl⟩) ∧
      ∀ n, ∃ f : elementaryIntegralDomain ℱ T P,
        ∀ᵐ z ∂timeProbabilityMeasure T P, ∀ hz : z.1 ≤ T,
          f.val z = if z.1 ≤ (ρ n z.2).val then H ⟨z.1, hz⟩ z.2 else 0 := by
  classical
  let ν : Measure ℝ≥0 := Measure.map Real.toNNReal
    (volume.restrict (Set.Icc (0 : ℝ) (T : ℝ)))
  let K : ℝ≥0 → Ω → ℝ := fun v ω => if hv : v ≤ T then H ⟨v, hv⟩ ω else 0
  have hKu (u : Set.Iic T) : K u.val = H u := by
    funext ω
    dsimp only [K]
    split
    · rfl
    · rename_i hu
      exact (hu u.property).elim
  have hK : IsContinuousAdaptedOn ℱ T P K := by
    refine ⟨fun u => ?_, ?_⟩
    · rw [hKu]
      exact hHadapted u
    · simpa only [hKu] using hHcontinuous
  have hp := aestronglyMeasurable_predictable_of_continuous_adapted hK
  let K' : ℝ≥0 → Ω → ℝ := fun v ω => hp.mk (fun z : ℝ≥0 × Ω => K z.1 z.2) (v, ω)
  have hK'p : IsStronglyPredictable ℱ K' := hp.stronglyMeasurable_mk
  have he : ∀ᵐ z ∂ν.prod P, K' z.1 z.2 = K z.1 z.2 := hp.ae_eq_mk.symm
  have hepaths : ∀ᵐ ω ∂P, ∀ᵐ v ∂ν, K' v ω = K v ω :=
    Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := P) (ν := ν)).quasiMeasurePreserving.tendsto_ae he)
  -- Compact continuous paths have finite energy, with a path-dependent bound.
  have hfinite : ∀ᵐ ω ∂P,
      (ν.withDensity (fun v => ENNReal.ofReal ((K' v ω) ^ 2))) (Set.Iic T) ≠ ∞ := by
    filter_upwards [hepaths, hHcontinuous] with ω heω hc
    obtain ⟨M, hMpos, hM⟩ := (isCompact_range hc).isBounded.exists_pos_norm_le
    rw [withDensity_apply _ measurableSet_Iic]
    apply ne_of_lt
    apply lt_of_le_of_lt (b := ∫⁻ _ in Set.Iic T, ENNReal.ofReal (M ^ 2) ∂ν)
    · apply lintegral_mono_ae
      filter_upwards [ae_restrict_of_ae heω, ae_restrict_mem measurableSet_Iic] with v hv hvT
      rw [hv, congrFun (hKu ⟨v, hvT⟩) ω]
      apply ENNReal.ofReal_le_ofReal
      have hb := hM (H ⟨v, hvT⟩ ω) ⟨⟨v, hvT⟩, rfl⟩
      simpa only [Real.norm_eq_abs, sq_abs] using
        (sq_le_sq₀ (norm_nonneg _) hMpos.le).mpr hb
    · rw [lintegral_const]
      finiteness
  -- Apply the shared predictable-input localization to this representative.
  obtain ⟨ρ, hρ, hmono, htop, hf⟩ :=
    exists_localized_inputs_of_predictable_energy K' hK'p hfinite
  refine ⟨ρ, hρ, hmono, htop, ?_⟩
  intro n
  obtain ⟨f, hfn⟩ := hf n
  refine ⟨f, ?_⟩
  filter_upwards [hfn, he] with z hz hzK
  intro hzT
  rw [hz, hzK, congrFun (hKu ⟨z.1, hzT⟩) z.2]

/-- Specified continuous L² integral versions of localized inputs glue
into a local integral, retaining their common localization identities.
This keeps the same energy stops when applying P14 in [BI-3.4a]. -/
theorem exists_localBrownianIntegral_of_localized_versions
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {a : Matrix ι ι ℝ} {B : Set.Iic T → Ω → EuclideanSpace ℝ ι}
    (hB : IsBrownianVectorOn ℱ a T B P) (i : ι)
    (H : Set.Iic T → Ω → ℝ) (ρ : ℕ → Ω → Set.Iic T)
    (hρ : ∀ n, IsStoppingTime ℱ (fun ω => ((ρ n ω).val : WithTop ℝ≥0)))
    (hmono : ∀ ω, Monotone (fun n => ρ n ω))
    (htop : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ρ n ω = ⟨T, le_rfl⟩)
    (f : ℕ → elementaryIntegralDomain ℱ T P)
    (J : ℕ → Set.Iic T → Ω → ℝ)
    (hf : ∀ n, ∀ᵐ z ∂timeProbabilityMeasure T P, ∀ hz : z.1 ≤ T,
      (f n).val z = if z.1 ≤ (ρ n z.2).val then H ⟨z.1, hz⟩ z.2 else 0)
    (hJ : ∀ n, IsContinuousBrownianIntegral hB i (f n) (J n)) :
    ∃ I, IsLocalBrownianIntegral hB i H I ∧
      ∀ n, ∀ᵐ ω ∂P, ∀ u : Set.Iic T,
        J n u ω = I (min u (ρ n ω)) ω := by
  classical
  have : IsProbabilityMeasure P := hB.probability
  -- Each stopped input has an integral that is constant after its stop.
  have hstopped (n : ℕ) : ∀ᵐ ω ∂P, ∀ u : Set.Iic T,
      J n u ω = J n (min u (ρ n ω)) ω := by
    have hz := (hJ n).stopped_interval_zero_provider (ρ n) (fun _ => ⟨T, le_rfl⟩)
      (hρ n) (isStoppingTime_const ℱ T) (fun ω => (ρ n ω).property) ?_
    · filter_upwards [hz] with ω hω
      intro u
      have he := hω u
      rw [min_eq_left (show u ≤ (⟨T, le_rfl⟩ : Set.Iic T) from u.property)] at he
      exact sub_eq_zero.mp he
    filter_upwards [hf n, ae_timeProbabilityMeasure_mem_Ioc T P] with z hz hzt
    dsimp only [stoppedIntervalIntegrand]
    split
    · rename_i hcell
      exact (hz hzt.2).trans (ite_eq_right (not_le.mpr hcell.1))
    · rfl
  -- Consistency holds up to the smaller of any two localization times.
  have hpair (n m : ℕ) : ∀ᵐ ω ∂P, ∀ u : Set.Iic T,
      u ≤ min (ρ n ω) (ρ m ω) → J n u ω = J m u ω := by
    have hstop : IsStoppingTime ℱ
        (fun ω => ((min (ρ n ω) (ρ m ω)).val : WithTop ℝ≥0)) := by
      convert (hρ n).min (hρ m) using 1
    apply (hJ n).localization_consistency_provider (hJ m) _ hstop
    filter_upwards [hf n, hf m, ae_timeProbabilityMeasure_mem_Ioc T P] with z hn hm hzt
    intro hz
    rw [hn hzt.2, hm hzt.2, ite_eq_left (hz.trans (min_le_left _ _)),
      ite_eq_left (hz.trans (min_le_right _ _))]
  let I : Set.Iic T → Ω → ℝ := fun u ω => limsup (fun n => J n u ω) atTop
  have hpairs : ∀ᵐ ω ∂P, ∀ n m, ∀ u : Set.Iic T,
      u ≤ min (ρ n ω) (ρ m ω) → J n u ω = J m u ω :=
    ae_all_iff.2 (fun n => ae_all_iff.2 (hpair n))
  -- At a localized endpoint, the sequence of integral values is eventually constant.
  have hlocal (n : ℕ) : ∀ᵐ ω ∂P, ∀ u : Set.Iic T,
      J n u ω = I (min u (ρ n ω)) ω := by
    filter_upwards [hpairs, hstopped n] with ω hc hs
    intro u
    have hevent : ∀ᶠ m in atTop, J m (min u (ρ n ω)) ω = J n u ω := by
      filter_upwards [eventually_ge_atTop n] with m hm
      have hle : min u (ρ n ω) ≤ min (ρ n ω) (ρ m ω) :=
        le_min (min_le_right _ _) ((min_le_right _ _).trans (hmono ω hm))
      exact (hc n m _ hle).symm.trans (hs u).symm
    have hlim : Tendsto (fun m => J m (min u (ρ n ω)) ω) atTop (𝓝 (J n u ω)) :=
      tendsto_const_nhds.congr' (hevent.mono (fun _ hm => hm.symm))
    exact hlim.limsup_eq.symm
  refine ⟨I, ⟨(fun u => Measurable.limsup (fun n => (hJ n).1 u)), ?_,
    ρ, hρ, hmono, htop, (fun n => ⟨f n, J n, hf n, hJ n, hlocal n⟩)⟩, hlocal⟩
  -- Eventually a localization is the whole horizon on each good path.
  filter_upwards [ae_all_iff.2 hlocal, ae_all_iff.2 (fun n => (hJ n).2.1), htop]
    with ω hl hc ht
  obtain ⟨n, hn⟩ := ht.exists
  have heq : (fun u => I u ω) = (fun u => J n u ω) := by
    funext u
    have he := hl n u
    rw [hn, min_eq_left (show u ≤ (⟨T, le_rfl⟩ : Set.Iic T) from u.property)] at he
    exact he.symm
  rw [heq]
  exact hc n

/-- Increasing square-integrable stopped inputs glue to a continuous local
Brownian integral. This is the localization construction in [BI-3.4a]. -/
theorem exists_localBrownianIntegral_of_localized_inputs
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {a : Matrix ι ι ℝ} {B : Set.Iic T → Ω → EuclideanSpace ℝ ι}
    (hB : IsBrownianVectorOn ℱ a T B P) (i : ι)
    (H : Set.Iic T → Ω → ℝ) (ρ : ℕ → Ω → Set.Iic T)
    (hρ : ∀ n, IsStoppingTime ℱ (fun ω => ((ρ n ω).val : WithTop ℝ≥0)))
    (hmono : ∀ ω, Monotone (fun n => ρ n ω))
    (htop : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ρ n ω = ⟨T, le_rfl⟩)
    (hinput : ∀ n, ∃ f : elementaryIntegralDomain ℱ T P,
      ∀ᵐ z ∂timeProbabilityMeasure T P, ∀ hz : z.1 ≤ T,
        f.val z = if z.1 ≤ (ρ n z.2).val then H ⟨z.1, hz⟩ z.2 else 0) :
    ∃ I, IsLocalBrownianIntegral hB i H I := by
  classical
  choose f hf using hinput
  choose J hJ using (fun n => exists_continuousBrownianIntegral_provider hB i (f n))
  obtain ⟨I, hI, _⟩ :=
    exists_localBrownianIntegral_of_localized_versions hB i H ρ hρ hmono htop f J hf hJ
  exact ⟨I, hI⟩

/-- Every continuous adapted real integrand has a continuous local Brownian
integral. No expectation bound is needed, since its squared time integral
is finite along each continuous path on a compact interval; [BI-3.4a]. -/
theorem exists_localBrownianIntegral_of_continuous_adapted_provider
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {a : Matrix ι ι ℝ} {B : Set.Iic T → Ω → EuclideanSpace ℝ ι}
    (hB : IsBrownianVectorOn ℱ a T B P) (i : ι)
    (H : Set.Iic T → Ω → ℝ)
    (hHadapted : ∀ u : Set.Iic T, Measurable[ℱ u.val] (H u))
    (hHcontinuous : ∀ᵐ ω ∂P, Continuous (fun u => H u ω)) :
    ∃ I, IsLocalBrownianIntegral hB i H I := by
  have : IsProbabilityMeasure P := hB.probability
  -- Stop the accumulated squared time integral to obtain genuine L² inputs.
  obtain ⟨ρ, hρ, hmono, htop, hf⟩ :=
    exists_localized_inputs_of_continuous_adapted H hHadapted hHcontinuous
  -- Continuous integral versions glue by consistency up to each localization.
  exact exists_localBrownianIntegral_of_localized_inputs hB i H ρ hρ hmono htop hf

/-- Local Brownian integrals of the same integrand are indistinguishable.
Thus all versions give the same values at all bounded random endpoints
on one event, as required in [BI-3.4a], [BI-3.4] and [BI-4.1]. -/
theorem IsLocalBrownianIntegral.indistinguishable_provider
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {a : Matrix ι ι ℝ} {B : Set.Iic T → Ω → EuclideanSpace ℝ ι}
    {hB : IsBrownianVectorOn ℱ a T B P} {i : ι}
    {H I J : Set.Iic T → Ω → ℝ}
    (hI : IsLocalBrownianIntegral hB i H I)
    (hJ : IsLocalBrownianIntegral hB i H J) :
    ∀ᵐ ω ∂P, ∀ u : Set.Iic T, I u ω = J u ω := by
  have : IsProbabilityMeasure P := hB.probability
  obtain ⟨ρ, hρ, _, hρtop, hρlocal⟩ := hI.2.2
  obtain ⟨σ, hσ, _, hσtop, hσlocal⟩ := hJ.2.2
  choose f U hf hU hUI using hρlocal
  choose g V hg hV hVJ using hσlocal
  -- Two localizations have the same input up to the smaller stopping time.
  have hcommon (n : ℕ) : ∀ᵐ ω ∂P, ∀ u : Set.Iic T,
      u ≤ min (ρ n ω) (σ n ω) → U n u ω = V n u ω := by
    have hstop : IsStoppingTime ℱ
        (fun ω => ((min (ρ n ω) (σ n ω)).val : WithTop ℝ≥0)) := by
      convert (hρ n).min (hσ n) using 1
    apply (hU n).localization_consistency_provider (hV n) _ hstop
    filter_upwards [hf n, hg n, ae_timeProbabilityMeasure_mem_Ioc T P]
      with z hzf hzg hzt
    intro hz
    have hzρ : z.1 ≤ (ρ n z.2).val := hz.trans (min_le_left _ _)
    have hzσ : z.1 ≤ (σ n z.2).val := hz.trans (min_le_right _ _)
    rw [hzf hzt.2, hzg hzt.2, ite_eq_left hzρ, ite_eq_left hzσ]
  -- Countably many localization identities share an event. Eventually both
  -- stopping times equal the horizon, so that event gives every endpoint.
  filter_upwards [ae_all_iff.2 hcommon, ae_all_iff.2 hUI,
    ae_all_iff.2 hVJ, hρtop, hσtop] with ω hc hIω hJω hρevent hσevent
  obtain ⟨n, hnρ, hnσ⟩ := (hρevent.and hσevent).exists
  intro u
  have hu : u ≤ min (ρ n ω) (σ n ω) := by
    rw [hnρ, hnσ, min_self]
    exact u.property
  have he := hc n u hu
  rw [hIω n u, hJω n u, hnρ, hnσ,
    min_eq_left (show u ≤ (⟨T, le_rfl⟩ : Set.Iic T) from u.property)] at he
  exact he

/-- A continuous adapted input with finite time-probability square integral
has a representative in the closed elementary L² domain; [BI-3.4a]. -/
theorem exists_elementaryIntegralDomain_of_continuous_adapted
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {T : ℝ≥0} {P : Measure Ω} [IsProbabilityMeasure P]
    (H : Set.Iic T → Ω → ℝ)
    (hHadapted : ∀ u : Set.Iic T, Measurable[ℱ u.val] (H u))
    (hHcontinuous : ∀ᵐ ω ∂P, Continuous (fun u => H u ω))
    (hHsq : Integrable (fun z : ℝ≥0 × Ω =>
      if hz : z.1 ≤ T then (H ⟨z.1, hz⟩ z.2) ^ 2 else 0)
        (timeProbabilityMeasure T P)) :
    ∃ f : elementaryIntegralDomain ℱ T P,
      ∀ᵐ z ∂timeProbabilityMeasure T P, ∀ hz : z.1 ≤ T,
        f.val z = H ⟨z.1, hz⟩ z.2 := by
  classical
  -- Left-endpoint approximation gives a predictable representative of H.
  let K : ℝ≥0 → Ω → ℝ := fun v ω => if hv : v ≤ T then H ⟨v, hv⟩ ω else 0
  have hKu (u : Set.Iic T) : K u.val = H u := by
    funext ω
    dsimp only [K]
    split
    · rfl
    · rename_i hu
      exact (hu u.property).elim
  have hK : IsContinuousAdaptedOn ℱ T P K := by
    constructor
    · intro u
      rw [hKu]
      exact hHadapted u
    · simpa only [hKu] using hHcontinuous
  have hp := aestronglyMeasurable_predictable_of_continuous_adapted hK
  let K' : ℝ≥0 → Ω → ℝ := fun v ω =>
    hp.mk (fun z : ℝ≥0 × Ω => K z.1 z.2) (v, ω)
  have hK'p : IsStronglyPredictable ℱ K' := hp.stronglyMeasurable_mk
  have hm : AEStronglyMeasurable (fun z : ℝ≥0 × Ω => K' z.1 z.2)
      (timeProbabilityMeasure T P) :=
    (hK'p.mono (predictable_le_product ℱ)).aestronglyMeasurable
  have hsq : Integrable (fun z : ℝ≥0 × Ω => (K z.1 z.2) ^ 2)
      (timeProbabilityMeasure T P) := by
    have heq : (fun z : ℝ≥0 × Ω => (K z.1 z.2) ^ 2) =
        (fun z : ℝ≥0 × Ω => if hz : z.1 ≤ T then (H ⟨z.1, hz⟩ z.2) ^ 2 else 0) := by
      funext z
      dsimp only [K]
      split <;> simp only [zero_pow (by decide : (2 : ℕ) ≠ 0)]
    rw [heq]
    exact hHsq
  have hmem : MemLp (fun z : ℝ≥0 × Ω => K' z.1 z.2) 2
      (timeProbabilityMeasure T P) :=
    (memLp_two_iff_integrable_sq hm).mpr (hsq.congr (hp.ae_eq_mk.pow_const 2))
  -- Predictable L² inputs belong to the closed elementary domain by P14.
  let f : elementaryIntegralDomain ℱ T P :=
    ⟨hmem.toLp _, mem_elementaryIntegralDomain_of_predictable_provider K' hK'p hmem⟩
  have hf : ∀ᵐ z ∂timeProbabilityMeasure T P, ∀ hz : z.1 ≤ T,
      f.val z = H ⟨z.1, hz⟩ z.2 := by
    filter_upwards [hmem.coeFn_toLp, hp.ae_eq_mk] with z hz hzK
    intro hzT
    change hmem.toLp _ z = _
    rw [hz]
    change hp.mk (fun z : ℝ≥0 × Ω => K z.1 z.2) z = _
    rw [← hzK]
    exact congrFun (hKu ⟨z.1, hzT⟩) z.2
  exact ⟨f, hf⟩

/-- If a continuous adapted integrand is square integrable in time and
probability, its local integral is a P13 square-integrable continuous
version. Membership in the closed elementary domain is a conclusion,
not an additional premise; [BI-3.4a] and [BI-4.5]. -/
theorem IsLocalBrownianIntegral.of_integrable_sq_provider
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {a : Matrix ι ι ℝ} {B : Set.Iic T → Ω → EuclideanSpace ℝ ι}
    {hB : IsBrownianVectorOn ℱ a T B P} {i : ι}
    {H I : Set.Iic T → Ω → ℝ}
    (hI : IsLocalBrownianIntegral hB i H I)
    (hHadapted : ∀ u : Set.Iic T, Measurable[ℱ u.val] (H u))
    (hHcontinuous : ∀ᵐ ω ∂P, Continuous (fun u => H u ω))
    (hHsq : Integrable (fun z : ℝ≥0 × Ω =>
      if hz : z.1 ≤ T then (H ⟨z.1, hz⟩ z.2) ^ 2 else 0)
        (timeProbabilityMeasure T P)) :
    ∃ f : elementaryIntegralDomain ℱ T P,
      (∀ᵐ z ∂timeProbabilityMeasure T P, ∀ hz : z.1 ≤ T,
        f.val z = H ⟨z.1, hz⟩ z.2) ∧
      IsContinuousBrownianIntegral hB i f I ∧
      ∀ u : Set.Iic T, MemLp (I u) 2 P := by
  classical
  have : IsProbabilityMeasure P := hB.probability
  obtain ⟨f, hf⟩ := exists_elementaryIntegralDomain_of_continuous_adapted
    H hHadapted hHcontinuous hHsq
  obtain ⟨J, hJ⟩ := exists_continuousBrownianIntegral_provider hB i f
  have hJlocal := hJ.isLocal hf
  -- Local uniqueness identifies the given version with this global one.
  have he := hI.indistinguishable_provider hJlocal
  have hIf : IsContinuousBrownianIntegral hB i f I := by
    refine ⟨hI.1, hI.2.1, ?_⟩
    intro u
    filter_upwards [he, hJ.2.2 u] with ω heω hJω
    exact (heω u).trans hJω
  exact ⟨f, hf, hIf, hIf.memLp_and_zero_provider.1⟩


/-- Left-endpoint sums for a bounded continuous adapted input converge
in probability to its continuous Brownian integral; [BI-3.4a]. -/
theorem IsContinuousBrownianIntegral.tendsto_leftEndpointSum
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {a : Matrix ι ι ℝ} {B : Set.Iic T → Ω → EuclideanSpace ℝ ι}
    {hB : IsBrownianVectorOn ℱ a T B P} {i : ι}
    {f : elementaryIntegralDomain ℱ T P} {I : Set.Iic T → Ω → ℝ}
    (hI : IsContinuousBrownianIntegral hB i f I)
    (H : Set.Iic T → Ω → ℝ)
    (hHadapted : ∀ u : Set.Iic T, Measurable[ℱ u.val] (H u))
    (hHcontinuous : ∀ᵐ ω ∂P, Continuous (fun u => H u ω))
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ᵐ ω ∂P, ∀ u, |H u ω| ≤ C)
    (hf : ∀ᵐ z ∂timeProbabilityMeasure T P, ∀ hz : z.1 ≤ T,
      f.val z = H ⟨z.1, hz⟩ z.2)
    (p : ℕ → TimePartition T)
    (hmesh : Tendsto (fun n => (p n).mesh) atTop (𝓝 0)) :
    TendstoInMeasure P (fun n ω => ∑ k : Fin (p n).count,
      H ((p n).point k.castSucc) ω *
        (B ((p n).point k.succ) ω i - B ((p n).point k.castSucc) ω i))
      atTop (I ⟨T, le_rfl⟩) := by
  classical
  have : IsProbabilityMeasure P := hB.probability
  let μ := timeProbabilityMeasure T P
  have : IsFiniteMeasure μ := by unfold μ timeProbabilityMeasure; infer_instance
  let F (n : ℕ) : PredictableElementary ℱ T P := {
    count := (p n).count
    left := fun k => (p n).point k.castSucc
    right := fun k => (p n).point k.succ
    left_le_right := fun k => (p n).monotone_point (Fin.castSucc_le_succ k)
    coeff := fun k => H ((p n).point k.castSucc)
    measurable_coeff := fun k => hHadapted _
    memLp_coeff := fun k => MemLp.of_bound
      (((hHadapted _).mono (ℱ.le _) le_rfl).aestronglyMeasurable) C
      (hbound.mono (fun ω hω => by simpa only [Real.norm_eq_abs] using hω ((p n).point k.castSucc)))
        }
  let U (n : ℕ) (z : ℝ≥0 × Ω) := (F n).process z.1 z.2
  have hUm (n : ℕ) : MemLp (U n) 2 μ := (F n).memLp_process_provider
  have hUstep (n : ℕ) (v : Set.Iic T) (ω : Ω) :
      U n (v.val, ω) = (p n).leftStep (fun u => H u ω) v := by
    dsimp only [U, F, PredictableElementary.process, TimePartition.leftStep]
    apply Finset.sum_congr rfl
    intro k _
    rw [Set.indicator_apply]
    rfl
  let K : ℝ≥0 × Ω → ℝ := fun z => if hz : z.1 ≤ T then H ⟨z.1, hz⟩ z.2 else 0
  have hfK : (f.val : ℝ≥0 × Ω → ℝ) =ᵐ[μ] K := by
    filter_upwards [hf, ae_timeProbabilityMeasure_mem_Ioc T P] with z hz hzt
    have hKz : K z = H ⟨z.1, hzt.2⟩ z.2 := by
      dsimp only [K]
      split
      · rfl
      · rename_i h
        exact (h hzt.2).elim
    exact (hz hzt.2).trans hKz.symm
  have hKmem : MemLp K 2 μ := (Lp.memLp f.val).ae_eq hfK
  have hUb (n : ℕ) : ∀ᵐ z ∂μ, ‖U n z‖ ≤ C := by
    have hB : ∀ᵐ z ∂μ, ∀ u, |H u z.2| ≤ C :=
      Measure.quasiMeasurePreserving_snd.tendsto_ae hbound
    filter_upwards [hB, ae_timeProbabilityMeasure_mem_Ioc T P] with z hz hzt
    obtain ⟨k, hk⟩ := (p n).exists_cell ⟨z.1, hzt.2⟩ hzt.1
    rw [hUstep n ⟨z.1, hzt.2⟩ z.2, (p n).leftStep_eq _ _ k hk, Real.norm_eq_abs]
    exact hz _
  have hUlim : ∀ᵐ z ∂μ, Tendsto (fun n => U n z) atTop (𝓝 (K z)) := by
    have hc : ∀ᵐ z ∂μ, Continuous (fun u => H u z.2) :=
      Measure.quasiMeasurePreserving_snd.tendsto_ae hHcontinuous
    filter_upwards [hc, ae_timeProbabilityMeasure_mem_Ioc T P] with z hz hzt
    have hh := TimePartition.tendsto_leftStep p hmesh (fun u => H u z.2) hz
      ⟨z.1, hzt.2⟩ hzt.1
    simpa only [K, dite_eq_left hzt.2, ← hUstep] using hh
  have hui : UnifIntegrable U 2 μ :=
    (unifIntegrable_const (ι := ℕ) (p := 2) (by norm_num) (by norm_num)
      (memLp_const C : MemLp (fun _ : ℝ≥0 × Ω => C) 2 μ)).ae_mono
      (fun n => (hUm n).aestronglyMeasurable) (fun n => (hUb n).mono (fun z hz => by
        simpa only [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg hC] using
          ENNReal.ofReal_le_ofReal hz))
  have hLp := tendsto_Lp_finite_of_tendsto_ae (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (fun n => (hUm n).aestronglyMeasurable) hKmem hui hUlim
  let fN : ℕ → elementaryIntegralDomain ℱ T P := fun n =>
    elementaryDomainInclusion ⟨(hUm n).toLp (U n), F n, (hUm n).coeFn_toLp⟩
  have hfN : Tendsto fN atTop (𝓝 f) := by
    apply tendsto_subtype_rng.mpr
    have hto : hKmem.toLp K = f.val := by
      apply Lp.ext
      exact hKmem.coeFn_toLp.trans hfK.symm
    rw [← hto]
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm _ K hKmem).mpr
    apply hLp.congr'
    exact Filter.Eventually.of_forall (fun n =>
      (eLpNorm_congr_ae ((hUm n).coeFn_toLp.sub Filter.EventuallyEq.rfl)).symm)
  have hlast (n : ℕ) : (F n).brownianSum B i ⟨T, le_rfl⟩ =
      (fun ω => ∑ k : Fin (p n).count, H ((p n).point k.castSucc) ω *
        (B ((p n).point k.succ) ω i - B ((p n).point k.castSucc) ω i)) := by
    funext ω
    have hmin (v : Set.Iic T) : min v (⟨T, le_rfl⟩ : Set.Iic T) = v := min_eq_left v.property
    simp only [PredictableElementary.brownianSum, F, hmin]
  have ht := tendstoInMeasure_of_tendsto_Lp
    (tendsto_brownianIntegralL2_provider hB i ⟨T, le_rfl⟩ fN f hfN)
  apply ht.congr
    (fun n => (brownianIntegralL2_elementary_provider hB i ⟨T, le_rfl⟩ (F n) (fN n)
      (hUm n).coeFn_toLp).trans (Filter.EventuallyEq.of_eq (hlast n)))
    (hI.2.2 ⟨T, le_rfl⟩).symm

end PathLaws

end
