/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.StochasticIntegral.Ito.DeterministicLimits
public import LeanPool.KPZDirectedLandscape.PathLaws.Markov.ClosedSetHit
public import Mathlib.MeasureTheory.Integral.Indicator
public import Mathlib.MeasureTheory.VectorMeasure.BoundedVariation
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.Order.IsLUB

/-! # Energy localization for [BI-3.4a]

Finite-prefix energy clocks and predictable inputs stopped at energy levels.
-/

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

/-- An atomless finite measure has a continuous cumulative mass. This is
used for the accumulated-square-integral localizations in [BI-3.4a]. -/
theorem continuous_cumulative_mass (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    [NullSingletonClass μ] : Continuous (fun t : ℝ≥0 => μ (Set.Iic t)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (𝓝 t)
    measurableSet_Iic (fun _ => measurableSet_Iic)
  filter_upwards [μ.ae_ne t] with v hv
  rcases lt_or_gt_of_ne hv with hvt | htv
  · filter_upwards [Ioi_mem_nhds hvt] with u hu
    exact iff_of_true hu.le hvt.le
  · filter_upwards [Iio_mem_nhds htv] with u hu
    exact iff_of_false (not_le.mpr hu) (not_le.mpr htv)

/-- The supremum of the finite masses of initial intervals. On a path
whose total squared time integral is finite this is its ordinary energy
clock. Retaining the extended codomain handles exceptional nonintegrable
paths without completing the filtration in [BI-3.4a]. -/
noncomputable def finitePrefixMass (μ : Measure ℝ≥0) (t : ℝ≥0) : ℝ≥0∞ :=
  ⨆ (s : ℝ≥0) (_ : s ≤ t) (_ : μ (Set.Iic s) ≠ ∞), μ (Set.Iic s)

/-- Finite-prefix mass is nondecreasing in time; [BI-3.4a]. -/
theorem finitePrefixMass_mono (μ : Measure ℝ≥0) : Monotone (finitePrefixMass μ) := by
  intro s t hst
  apply iSup_le
  intro r
  apply iSup_le
  intro hrs
  apply iSup_le
  intro hr
  exact le_iSup_of_le r (le_iSup_of_le (hrs.trans hst) (le_iSup_of_le hr le_rfl))

/-- A finite initial interval has its actual mass in the finite-prefix
clock, rather than a truncated or default value; [BI-3.4a]. -/
theorem finitePrefixMass_eq (μ : Measure ℝ≥0) (t : ℝ≥0)
    (ht : μ (Set.Iic t) ≠ ∞) : finitePrefixMass μ t = μ (Set.Iic t) := by
  apply le_antisymm
  · apply iSup_le
    intro s
    apply iSup_le
    intro hs
    apply iSup_le
    intro _
    exact measure_mono (Set.Iic_subset_Iic.mpr hs)
  · exact le_iSup_of_le t (le_iSup_of_le le_rfl (le_iSup_of_le ht le_rfl))

/-- The cumulative mass of a finite prefix is bounded by the full
finite-prefix clock at every time; [BI-3.4a]. -/
theorem restrict_cumulative_le_finitePrefixMass (μ : Measure ℝ≥0)
    (s t : ℝ≥0) (hs : μ (Set.Iic s) ≠ ∞) :
    μ.restrict (Set.Iic s) (Set.Iic t) ≤ finitePrefixMass μ t := by
  have he : μ.restrict (Set.Iic s) (Set.Iic t) = μ (Set.Iic (min t s)) := by
    rw [Measure.restrict_apply measurableSet_Iic, Set.Iic_inter_Iic]
  rw [he]
  have hmin : μ (Set.Iic (min t s)) ≠ ∞ :=
    ne_top_of_le_ne_top hs (measure_mono (Set.Iic_subset_Iic.mpr (min_le_right _ _)))
  exact le_iSup_of_le (min t s)
    (le_iSup_of_le (min_le_left _ _) (le_iSup_of_le hmin le_rfl))

/-- The finite-prefix clock is continuous even on exceptional paths with
an infinite energy integral. Atomlessness prevents jumps before explosion;
after an immediate failure of integrability the finite prefix freezes.
This supplies exact stopping times without a usual-filtration premise in
[BI-3.4a]. -/
theorem continuous_finitePrefixMass (μ : Measure ℝ≥0) [NullSingletonClass μ] :
    Continuous (finitePrefixMass μ) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply tendsto_order.mpr
  constructor
  · intro c hc
    obtain ⟨s, hc⟩ := lt_iSup_iff.mp hc
    obtain ⟨hst, hc⟩ := lt_iSup_iff.mp hc
    obtain ⟨hs, hc⟩ := lt_iSup_iff.mp hc
    have : IsFiniteMeasure (μ.restrict (Set.Iic s)) := ⟨by
      simpa only [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter] using
        lt_top_iff_ne_top.mpr hs⟩
    have he : μ.restrict (Set.Iic s) (Set.Iic t) = μ (Set.Iic s) := by
      rw [Measure.restrict_apply measurableSet_Iic,
        Set.inter_eq_right.mpr (Set.Iic_subset_Iic.mpr hst)]
    have hlim : Tendsto (fun v => μ.restrict (Set.Iic s) (Set.Iic v))
        (𝓝 t) (𝓝 (μ (Set.Iic s))) := by
      simpa only [he] using (continuous_cumulative_mass (μ.restrict (Set.Iic s))).tendsto t
    filter_upwards [hlim (Ioi_mem_nhds hc)] with u hu
    exact hu.trans_le (restrict_cumulative_le_finitePrefixMass μ s u hs)
  · intro c hc
    by_cases hex : ∃ u : ℝ≥0, t < u ∧ μ (Set.Iic u) ≠ ∞
    · obtain ⟨u, htu, hu⟩ := hex
      have : IsFiniteMeasure (μ.restrict (Set.Iic u)) := ⟨by
        simpa only [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter] using
          lt_top_iff_ne_top.mpr hu⟩
      have hfinite (v : ℝ≥0) (hv : v ≤ u) : μ (Set.Iic v) ≠ ∞ :=
        ne_top_of_le_ne_top hu (measure_mono (Set.Iic_subset_Iic.mpr hv))
      have he (v : ℝ≥0) (hv : v ≤ u) :
          μ.restrict (Set.Iic u) (Set.Iic v) = finitePrefixMass μ v := by
        rw [finitePrefixMass_eq μ v (hfinite v hv), Measure.restrict_apply measurableSet_Iic,
          Set.inter_eq_left.mpr (Set.Iic_subset_Iic.mpr hv)]
      have hlim : Tendsto (fun v => μ.restrict (Set.Iic u) (Set.Iic v))
          (𝓝 t) (𝓝 (finitePrefixMass μ t)) := by
        simpa only [he t htu.le] using (continuous_cumulative_mass (μ.restrict (Set.Iic u))).tendsto
          t
      filter_upwards [hlim.eventually_lt_const hc, Iio_mem_nhds htu] with v hv hvu
      rwa [he v hvu.le] at hv
    · apply Filter.Eventually.of_forall
      intro v
      apply lt_of_le_of_lt _ hc
      apply iSup_le
      intro s
      apply iSup_le
      intro _
      apply iSup_le
      intro hs
      have hst : s ≤ t := le_of_not_gt (fun hts => hex ⟨s, hts, hs⟩)
      exact le_iSup_of_le s (le_iSup_of_le hst (le_iSup_of_le hs le_rfl))

/-- An atomless finite-prefix clock is determined by any dense set of
observed times. A countable dense set therefore proves its adaptedness
without completing the filtration in [BI-3.4a]. -/
theorem finitePrefixMass_eq_iSup_dense (μ : Measure ℝ≥0) [NullSingletonClass μ]
    (D : Set ℝ≥0) (hD : Dense D) (t : ℝ≥0) :
    finitePrefixMass μ t = ⨆ q : D,
      if q.val ≤ t ∧ μ (Set.Iic q.val) ≠ ∞ then μ (Set.Iic q.val) else 0 := by
  classical
  apply le_antisymm
  · apply iSup_le
    intro s
    apply iSup_le
    intro hst
    apply iSup_le
    intro hs
    apply le_of_forall_lt
    intro c hc
    have hs0 : 0 < s := by
      by_contra h
      have he : s = 0 := le_antisymm (not_lt.mp h) zero_le
      subst s
      change c < μ (Set.Iic (⊥ : ℝ≥0)) at hc
      have hc0 : c < 0 := by simpa only [Set.Iic_bot, measure_singleton] using hc
      exact not_lt_of_ge zero_le hc0
    have : IsFiniteMeasure (μ.restrict (Set.Iic s)) := ⟨by
      simpa only [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter] using
        lt_top_iff_ne_top.mpr hs⟩
    let C := fun v : ℝ≥0 => μ.restrict (Set.Iic s) (Set.Iic v)
    have hC : Continuous C := continuous_cumulative_mass _
    have hCs : C s = μ (Set.Iic s) := by
      simp only [C, Measure.restrict_apply measurableSet_Iic, Set.inter_self]
    have hopen : IsOpen ({v : ℝ≥0 | c < C v} ∩ Set.Iio s) :=
      (isOpen_lt continuous_const hC).inter isOpen_Iio
    have hnonempty : ({v : ℝ≥0 | c < C v} ∩ Set.Iio s).Nonempty := by
      have : NeBot (𝓝[<] s) := nhdsLT_neBot_of_exists_lt ⟨0, hs0⟩
      have hnear : {v : ℝ≥0 | c < C v} ∈ 𝓝 s := by
        apply (isOpen_lt continuous_const hC).mem_nhds
        change c < C s
        rwa [hCs]
      have hnear' : ∀ᶠ v in 𝓝[<] s, c < C v :=
        Filter.Eventually.filter_mono nhdsWithin_le_nhds hnear
      exact Filter.nonempty_of_mem
        (hnear'.and self_mem_nhdsWithin)
    obtain ⟨q, hqD, hq⟩ := hD.exists_mem_open hopen hnonempty
    have hqs : q ≤ s := hq.2.le
    have hqt : q ≤ t := hqs.trans hst
    have hqfinite : μ (Set.Iic q) ≠ ∞ :=
      ne_top_of_le_ne_top hs (measure_mono (Set.Iic_subset_Iic.mpr hqs))
    have he : C q = μ (Set.Iic q) := by
      change μ.restrict (Set.Iic s) (Set.Iic q) = _
      rw [Measure.restrict_apply measurableSet_Iic,
        Set.inter_eq_left.mpr (Set.Iic_subset_Iic.mpr hqs)]
    have hbound : μ (Set.Iic q) ≤ ⨆ r : D,
        if r.val ≤ t ∧ μ (Set.Iic r.val) ≠ ∞ then μ (Set.Iic r.val) else 0 := by
      apply le_iSup_of_le ⟨q, hqD⟩
      rw [ite_eq_left ⟨hqt, hqfinite⟩]
    have hcq : c < C q := hq.1
    rw [he] at hcq
    exact hcq.trans_le hbound
  · apply iSup_le
    intro q
    split
    · rename_i hq
      exact le_iSup_of_le q.val (le_iSup_of_le hq.1 (le_iSup_of_le hq.2 le_rfl))
    · exact zero_le

/-- Accumulated squared predictable inputs are measurable in the observed
past. This is the adapted-clock step of [BI-3.4a]. -/
theorem measurable_predictable_energy
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    (ν : Measure ℝ≥0) [SFinite ν] {H : ℝ≥0 → Ω → ℝ}
    (hH : IsStronglyPredictable ℱ H) (t : ℝ≥0) :
    Measurable[ℱ t] (fun ω =>
      (ν.withDensity (fun v => ENNReal.ofReal ((H v ω) ^ 2))) (Set.Iic t)) := by
  let mPast : MeasurableSpace (ℝ≥0 × Ω) :=
    (inferInstance : MeasurableSpace ℝ≥0).prod (ℱ t)
  have hclip : @Measurable (ℝ≥0 × Ω) (Set.Iic t × Ω) mPast
      (Subtype.instMeasurableSpace.prod (ℱ t))
      (fun z => (⟨min z.1 t, min_le_right _ _⟩, z.2)) := by
    exact ((measurable_fst.min measurable_const).subtype_mk).prodMk measurable_snd
  have hm : Measurable[mPast] (fun z : ℝ≥0 × Ω => H (min z.1 t) z.2) :=
    (hH.isStronglyProgressive t).measurable.comp hclip
  have he (ω : Ω) :
      (ν.withDensity (fun v => ENNReal.ofReal ((H v ω) ^ 2))) (Set.Iic t) =
        ∫⁻ v in Set.Iic t, ENNReal.ofReal ((H (min v t) ω) ^ 2) ∂ν := by
    rw [withDensity_apply _ measurableSet_Iic]
    apply setLIntegral_congr_fun measurableSet_Iic
    intro v hv
    have hvt : v ≤ t := hv
    dsimp only
    rw [min_eq_left hvt]
  simp_rw [he]
  exact @Measurable.lintegral_prod_left ℝ≥0 Ω inferInstance (ℱ t)
    (ν.restrict (Set.Iic t)) inferInstance
    (fun v ω => ENNReal.ofReal ((H (min v t) ω) ^ 2)) (hm.pow_const 2).ennreal_ofReal

/-- The continuous finite-prefix energy clock is adapted to the original
filtration. Countable observations suffice, including on exceptional
paths, in the localization argument of [BI-3.4a]. -/
theorem measurable_finitePrefixMass_predictable_energy
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    (ν : Measure ℝ≥0) [SFinite ν] [NullSingletonClass ν]
    {H : ℝ≥0 → Ω → ℝ} (hH : IsStronglyPredictable ℱ H) (t : ℝ≥0) :
    Measurable[ℱ t] (fun ω =>
      finitePrefixMass (ν.withDensity (fun v => ENNReal.ofReal ((H v ω) ^ 2))) t) := by
  classical
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  have : Countable D := hDc.to_subtype
  simp_rw [finitePrefixMass_eq_iSup_dense _ D hDd t]
  apply Measurable.iSup
  intro q
  by_cases hqt : q.val ≤ t
  · simp only [hqt, true_and]
    have hm := (measurable_predictable_energy ν hH q.val).mono (ℱ.mono hqt) le_rfl
    exact Measurable.ite (hm (measurableSet_singleton ∞)).compl hm measurable_const
  · simp only [hqt, false_and, ite_false]
    exact measurable_const

/-- Predictable inputs with almost surely finite squared time integral
have increasing bounded stopping times with bounded stopped energy. The
finite-prefix clock handles exceptional paths and preserves the original
filtration, as required by the local construction in [BI-3.4a]. -/
theorem exists_energy_localizing_stops
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} (ν : Measure ℝ≥0) [SFinite ν] [NullSingletonClass ν]
    {H : ℝ≥0 → Ω → ℝ} (hH : IsStronglyPredictable ℱ H) (T : ℝ≥0)
    (hfinite : ∀ᵐ ω ∂P,
      (ν.withDensity (fun v => ENNReal.ofReal ((H v ω) ^ 2))) (Set.Iic T) ≠ ∞) :
    ∃ ρ : ℕ → Ω → Set.Iic T,
      (∀ n, IsStoppingTime ℱ (fun ω => ((ρ n ω).val : WithTop ℝ≥0))) ∧
      (∀ ω, Monotone (fun n => ρ n ω)) ∧
      (∀ᵐ ω ∂P, ∀ᶠ n in atTop, ρ n ω = ⟨T, le_rfl⟩) ∧
      ∀ n, ∀ᵐ ω ∂P,
        (ν.withDensity (fun v => ENNReal.ofReal ((H v ω) ^ 2)))
          (Set.Iic (ρ n ω).val) ≤ (n + 1 : ℕ) := by
  classical
  let : MetricSpace ℝ≥0∞ := TopologicalSpace.metrizableSpaceMetric ℝ≥0∞
  let μ := fun ω => ν.withDensity (fun v => ENNReal.ofReal ((H v ω) ^ 2))
  let C := fun t ω => finitePrefixMass (μ ω) t
  have hC (ω : Ω) : Continuous (fun t => C t ω) := continuous_finitePrefixMass (μ ω)
  have hCad : Adapted ℱ C := measurable_finitePrefixMass_predictable_energy ν hH
  let σ := fun (n : ℕ) (ω : Ω) =>
    Function.hittingBtwn (C · ω) (Set.Ici ((n + 1 : ℕ) : ℝ≥0∞)) 0 T
  let ρ : ℕ → Ω → Set.Iic T := fun n ω => ⟨σ n ω, by
    change σ n ω ≤ T
    exact Function.hittingBtwn_le _ _ _ _⟩
  have hC0 (ω : Ω) : C 0 ω = 0 := by
    have hz : μ ω (Set.Iic (0 : ℝ≥0)) = 0 := by
      change μ ω (Set.Iic (⊥ : ℝ≥0)) = 0
      simp only [Set.Iic_bot, measure_singleton]
    exact (finitePrefixMass_eq (μ ω) 0 (hz.trans_ne ENNReal.zero_ne_top)).trans hz
  have hbound (n : ℕ) (ω : Ω) : C (σ n ω) ω ≤ (n + 1 : ℕ) := by
    by_contra hno
    have hlarge : ((n + 1 : ℕ) : ℝ≥0∞) < C (σ n ω) ω := lt_of_not_ge hno
    have htarget : ((n + 1 : ℕ) : ℝ≥0∞) ∈ Set.Icc (C 0 ω) (C (σ n ω) ω) :=
      ⟨by rw [hC0]; exact zero_le, hlarge.le⟩
    obtain ⟨v, hv, hCv⟩ := intermediate_value_Icc (show (0 : ℝ≥0) ≤ σ n ω from zero_le)
      (hC ω).continuousOn htarget
    have hvlt : v < σ n ω := lt_of_le_of_ne hv.2 (by
      intro he
      rw [he] at hCv
      exact hlarge.ne hCv.symm)
    have havoid := Function.notMem_of_lt_hittingBtwn (show (0 : ℝ≥0) ≤ v from zero_le) hvlt
    exact havoid (show C v ω ∈ Set.Ici ((n + 1 : ℕ) : ℝ≥0∞) from hCv.symm.le)
  refine ⟨ρ, ?_, ?_, ?_, ?_⟩
  · intro n
    exact isStoppingTime_hittingBtwn_of_continuous_provider ℱ C _ T isClosed_Ici hC hCad
  · intro ω n m hnm
    exact Function.hittingBtwn_set_antitone (C · ω) 0 T
      (Set.Ici_subset_Ici.mpr (Nat.cast_le.mpr (Nat.add_le_add_right hnm 1)))
  · filter_upwards [hfinite] with ω hω
    obtain ⟨N, hN⟩ := exists_nat_gt (μ ω (Set.Iic T)).toReal
    have hN' : μ ω (Set.Iic T) < (N : ℝ≥0∞) :=
      (ENNReal.toReal_lt_toReal hω (by simp only [ne_eq, ENNReal.natCast_ne_top,
        not_false_eq_true])).mp
        (by simpa only [ENNReal.toReal_natCast] using hN)
    filter_upwards [eventually_ge_atTop N] with n hn
    apply Subtype.ext
    apply hittingBtwn_eq_end_of_not_hit_provider C _ T ω
    rintro ⟨v, hv, hhit⟩
    have hCv : C v ω ≤ μ ω (Set.Iic T) := by
      rw [← finitePrefixMass_eq (μ ω) T hω]
      exact finitePrefixMass_mono (μ ω) hv
    have hn' : (N : ℝ≥0∞) ≤ (n + 1 : ℕ) := Nat.cast_le.mpr (hn.trans (Nat.le_succ n))
    exact (not_le_of_gt (hCv.trans_lt (hN'.trans_le hn'))) hhit
  · intro n
    filter_upwards [hfinite] with ω hω
    have hrfinite : μ ω (Set.Iic (ρ n ω).val) ≠ ∞ :=
      ne_top_of_le_ne_top hω (measure_mono (Set.Iic_subset_Iic.mpr (ρ n ω).property))
    rw [← finitePrefixMass_eq (μ ω) _ hrfinite]
    exact hbound n ω

/-- Predictable inputs with finite pathwise energy have square-integrable
stopped inputs in the closed elementary domain. Energy stopping followed
by predictable-domain membership is the local construction in [BI-3.4a]. -/
theorem exists_localized_inputs_of_predictable_energy
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {T : ℝ≥0} {P : Measure Ω} [IsProbabilityMeasure P]
    (H : ℝ≥0 → Ω → ℝ) (hHpredictable : IsStronglyPredictable ℱ H)
    (hfinite : ∀ᵐ ω ∂P,
      ((Measure.map Real.toNNReal (volume.restrict (Set.Icc (0 : ℝ) (T : ℝ)))).withDensity
        (fun v => ENNReal.ofReal ((H v ω) ^ 2))) (Set.Iic T) ≠ ∞) :
    ∃ ρ : ℕ → Ω → Set.Iic T,
      (∀ n, IsStoppingTime ℱ (fun ω => ((ρ n ω).val : WithTop ℝ≥0))) ∧
      (∀ ω, Monotone (fun n => ρ n ω)) ∧
      (∀ᵐ ω ∂P, ∀ᶠ n in atTop, ρ n ω = ⟨T, le_rfl⟩) ∧
      ∀ n, ∃ f : elementaryIntegralDomain ℱ T P,
        ∀ᵐ z ∂timeProbabilityMeasure T P,
          f.val z = if z.1 ≤ (ρ n z.2).val then H z.1 z.2 else 0 := by
  classical
  -- The finite-horizon time measure has no atoms, including at zero.
  let ν : Measure ℝ≥0 := Measure.map Real.toNNReal
    (volume.restrict (Set.Icc (0 : ℝ) (T : ℝ)))
  have : NullSingletonClass ν := ⟨fun v => by
    rw [show ν = Measure.map Real.toNNReal
      (volume.restrict (Set.Icc (0 : ℝ) (T : ℝ))) from rfl,
      Measure.map_apply (by fun_prop) (measurableSet_singleton v),
      Measure.restrict_apply (measurableSet_singleton v |>.preimage (by fun_prop))]
    apply measure_mono_null (t := {(v : ℝ)}) _ (measure_singleton _)
    intro x hx
    have hx0 : 0 ≤ x := hx.2.1
    have he : Real.toNNReal x = v := hx.1
    have he' := congrArg (fun r : ℝ≥0 => (r : ℝ)) he
    rw [Real.coe_toNNReal x hx0] at he'
    exact he'⟩
  obtain ⟨ρ, hρ, hmono, htop, henergy⟩ := exists_energy_localizing_stops ν hHpredictable T hfinite
  refine ⟨ρ, hρ, hmono, htop, ?_⟩
  intro n
  let Q := stoppedIntervalIntegrand H (fun _ => ⟨0, T.val_nonneg⟩) (ρ n)
  have hQp : IsStronglyPredictable ℱ Q :=
    isStronglyPredictable_stoppedIntervalIntegrand_provider hHpredictable _ _
      (isStoppingTime_const ℱ 0) (hρ n)
  have hQm : Measurable (fun z : ℝ≥0 × Ω => Q z.1 z.2) :=
    (hQp.mono (predictable_le_product ℱ)).measurable
  have hsq (ω : Ω) : (∫⁻ v, ENNReal.ofReal ((Q v ω) ^ 2) ∂ν) =
      (ν.withDensity (fun v => ENNReal.ofReal ((H v ω) ^ 2))) (Set.Iic (ρ n ω).val) := by
    rw [withDensity_apply _ measurableSet_Iic, ← lintegral_indicator measurableSet_Iic]
    apply lintegral_congr_ae
    filter_upwards [ν.ae_ne 0] with v hv
    have hvpos : 0 < v := pos_iff_ne_zero.mpr hv
    dsimp only [Q, stoppedIntervalIntegrand, Set.indicator_apply]
    by_cases hvr : v ≤ (ρ n ω).val
    · simp only [hvpos, hvr, true_and, ite_true, Set.indicator_apply, Set.mem_Iic]
    · simp only [hvr, and_false, ite_false, Set.indicator_apply, Set.mem_Iic, zero_pow (by decide :
      (2 : ℕ) ≠ 0),
        ENNReal.ofReal_zero]
  have htotal : (∫⁻ z : ℝ≥0 × Ω, ENNReal.ofReal ((Q z.1 z.2) ^ 2) ∂ν.prod P) < ∞ := by
    calc
      _ = ∫⁻ ω, ∫⁻ v, ENNReal.ofReal ((Q v ω) ^ 2) ∂ν ∂P :=
        lintegral_prod_symm _ (hQm.pow_const 2).ennreal_ofReal.aemeasurable
      _ ≤ ∫⁻ _ : Ω, ((n + 1 : ℕ) : ℝ≥0∞) ∂P := by
        apply lintegral_mono_ae
        filter_upwards [henergy n] with ω hω
        rw [hsq]
        exact hω
      _ < ∞ := by simp only [lintegral_const, measure_univ, mul_one]; finiteness
  have hQmem : MemLp (fun z : ℝ≥0 × Ω => Q z.1 z.2) 2 (timeProbabilityMeasure T P) :=
    (memLp_two_iff_integrable_sq hQm.aestronglyMeasurable).mpr
      ⟨(hQm.pow_const 2).aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (fun _ => sq_nonneg _))).mpr
          htotal⟩
  refine ⟨⟨hQmem.toLp _, mem_elementaryIntegralDomain_of_predictable_provider Q hQp hQmem⟩, ?_⟩
  filter_upwards [hQmem.coeFn_toLp, ae_timeProbabilityMeasure_mem_Ioc T P] with z hz hzt
  rw [hz]
  dsimp only [Q, stoppedIntervalIntegrand]
  simp only [hzt.1, true_and]


end PathLaws

end
