/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.StochasticIntegral.ContinuousAux
public import LeanPool.KPZDirectedLandscape.PathLaws.StochasticIntegral.PartitionLimits
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P13ContinuousIntegral.IsContinuousBrownianIntegral
public import Mathlib.Probability.Process.Stopping

/-! # Finite-grid stopping and upward rounding

The square-integrable stopping argument of [BI-3.4a].
-/

@[expose] public section
namespace PathLaws
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
variable {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
variable {a : Matrix ι ι ℝ} {B : Set.Iic T → Ω → EuclideanSpace ℝ ι}

section Stopping



open Classical in
private noncomputable def elementaryInput [IsProbabilityMeasure P]
    (H : PredictableElementary ℱ T P) : elementaryIntegralDomain ℱ T P :=
  elementaryDomainInclusion ⟨(H.memLp_process_provider).toLp _, H,
    H.memLp_process_provider.coeFn_toLp⟩

open Classical in
private theorem elementaryInput_ae [IsProbabilityMeasure P]
    (H : PredictableElementary ℱ T P) :
    ∀ᵐ z ∂timeProbabilityMeasure T P, (elementaryInput H).val z = H.process z.1 z.2 :=
  H.memLp_process_provider.coeFn_toLp

open Classical in
private noncomputable def afterEvent (H : PredictableElementary ℱ T P)
    (r : Set.Iic T) (A : Set Ω) (hA : MeasurableSet[ℱ r.val] A) :
    PredictableElementary ℱ T P where
  count := H.count
  left k := max (H.left k) r
  right k := max (H.right k) r
  left_le_right k := max_le_max (H.left_le_right k) le_rfl
  coeff k := A.indicator (H.coeff k)
  measurable_coeff k :=
    ((H.measurable_coeff k).mono (ℱ.mono (le_max_left _ _)) le_rfl).indicator
      ((ℱ.mono (le_max_right (H.left k) r)) A hA)
  memLp_coeff k := (H.memLp_coeff k).indicator ((ℱ.le r.val) A hA).nullMeasurableSet

open Classical in
private theorem afterEvent_process (H : PredictableElementary ℱ T P)
    (r : Set.Iic T) (A : Set Ω) (hA : MeasurableSet[ℱ r.val] A) (t : ℝ≥0) (ω : Ω) :
    (afterEvent H r A hA).process t ω =
      if ω ∈ A then (if r.val < t then H.process t ω else 0) else 0 := by
  classical
  unfold PredictableElementary.process afterEvent
  have hmax (x y : Set.Iic T) : (max x y).val = max x.val y.val := by
    by_cases h : x ≤ y
    · rw [max_eq_right h, max_eq_right (show x.val ≤ y.val from h)]
    · rw [max_eq_left (le_of_not_ge h), max_eq_left (show y.val ≤ x.val from le_of_not_ge h)]
  by_cases hω : ω ∈ A
  · rw [ite_eq_left hω]
    by_cases hrt : r.val < t
    · rw [ite_eq_left hrt]
      apply Finset.sum_congr rfl
      intro k _
      have hc : (max (H.left k).val r.val < t ∧ t ≤ max (H.right k).val r.val) ↔
          ((H.left k).val < t ∧ t ≤ (H.right k).val) := by
        simp only [max_lt_iff, le_max_iff]
        constructor
        · rintro ⟨⟨hl, _⟩, hr | hr⟩
          · exact ⟨hl, hr⟩
          · exact (not_le_of_gt hrt hr).elim
        · exact fun h => ⟨⟨h.1, hrt⟩, Or.inl h.2⟩
      simp only [hmax, hc, Set.indicator_of_mem hω]
    · rw [ite_eq_right hrt]
      apply Finset.sum_eq_zero
      intro k _
      have hc : ¬(max (H.left k).val r.val < t ∧ t ≤ max (H.right k).val r.val) := by order
      simp only [hmax, ite_eq_right hc]
  · rw [ite_eq_right hω]
    apply Finset.sum_eq_zero
    intro k _
    simp only [Set.indicator_of_notMem hω, ite_self]

omit [Fintype ι] [DecidableEq ι] in
open Classical in
private theorem afterEvent_sum (H : PredictableElementary ℱ T P)
    (r : Set.Iic T) (A : Set Ω) (hA : MeasurableSet[ℱ r.val] A)
    (B : Set.Iic T → Ω → EuclideanSpace ℝ ι) (i : ι) (ω : Ω) :
    (afterEvent H r A hA).brownianSum B i ⟨T, le_rfl⟩ ω =
      if ω ∈ A then H.brownianSum B i ⟨T, le_rfl⟩ ω - H.brownianSum B i r ω else 0 := by
  classical
  have htop (v : Set.Iic T) : min v ⟨T, le_rfl⟩ = v := min_eq_left v.property
  simp only [PredictableElementary.brownianSum, afterEvent, htop]
  by_cases hω : ω ∈ A
  · rw [ite_eq_left hω, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [Set.indicator_of_mem hω, ← mul_sub]
    congr 1
    have hp (x : Set.Iic T) :
        B (max x r) ω i + B (min x r) ω i = B x ω i + B r ω i := by
      rcases le_total x r with h | h
      · rw [max_eq_right h, min_eq_left h]; ring
      · rw [max_eq_left h, min_eq_right h]
    linarith only [hp (H.left k), hp (H.right k)]
  · simp only [Set.indicator_of_notMem hω, zero_mul, Finset.sum_const_zero, ite_eq_right hω]

open Classical in
private theorem elementary_finite_stop [IsProbabilityMeasure P]
    (H : PredictableElementary ℱ T P) (hB : IsBrownianVectorOn ℱ a T B P)
    (i : ι) (grid : Finset (Set.Iic T)) (σ : Ω → Set.Iic T)
    (hσ : ∀ ω, σ ω ∈ grid)
    (hmσ : ∀ r ∈ grid, MeasurableSet[ℱ r.val] {ω | σ ω = r}) :
    ∃ d : elementaryIntegralDomain ℱ T P,
      (∀ᵐ z ∂timeProbabilityMeasure T P,
        d.val z = if z.1 ≤ (σ z.2).val then H.process z.1 z.2 else 0) ∧
      (brownianIntegralL2 hB i ⟨T, le_rfl⟩ d : Ω → ℝ) =ᵐ[P]
        (fun ω => H.brownianSum B i (σ ω) ω) := by
  classical
  let : DecidableEq (Set.Iic T) := Classical.decEq _
  let K (r : {r // r ∈ grid}) := afterEvent H r.val {ω | σ ω = r.val} (hmσ r.val r.property)
  let d : elementaryIntegralDomain ℱ T P :=
    elementaryInput H - ∑ r : {r // r ∈ grid}, elementaryInput (K r)
  have hsel (ω : Ω) (Y : Set.Iic T → ℝ) :
      (∑ r : {r // r ∈ grid}, if σ ω = r.val then Y r.val else 0) = Y (σ ω) := by
    simpa only [Subtype.ext_iff] using
      Finset.sum_ite_eq_of_mem Finset.univ (⟨σ ω, hσ ω⟩ : {r // r ∈ grid})
        (fun r => Y r.val) (Finset.mem_univ _)
  refine ⟨d, ?_, ?_⟩
  · filter_upwards [elementaryInput_ae H,
      ae_all_iff.2 (fun r => elementaryInput_ae (K r)),
      Lp.coeFn_sub (elementaryInput H).val (∑ r, (elementaryInput (K r)).val),
      Lp.coeFn_fun_finsetSum Finset.univ (fun r => (elementaryInput (K r)).val)] with z hH hK hd
          hsum
    have hval : d.val = (elementaryInput H).val - ∑ r, (elementaryInput (K r)).val := by
      simp only [d, Submodule.coe_sub, Submodule.coe_sum]
    rw [hval]
    rw [hd, Pi.sub_apply, hsum, hH]
    simp only [hK]
    have hs : (∑ r, (K r).process z.1 z.2) =
        if (σ z.2).val < z.1 then H.process z.1 z.2 else 0 := by
      calc
        _ = ∑ r : {r // r ∈ grid}, if σ z.2 = r.val then
            (if r.val.val < z.1 then H.process z.1 z.2 else 0) else 0 := by
          apply Finset.sum_congr rfl
          intro r _
          simpa only [K, Set.mem_ofPred_eq] using
            afterEvent_process H r.val {ω | σ ω = r.val} (hmσ r.val r.property) z.1 z.2
        _ = _ := hsel z.2 (fun r => if r.val < z.1 then H.process z.1 z.2 else 0)
    rw [hs]
    by_cases hz : z.1 ≤ (σ z.2).val
    · rw [ite_eq_right (not_lt_of_ge hz), ite_eq_left hz, sub_zero]
    · rw [ite_eq_left (lt_of_not_ge hz), ite_eq_right hz, sub_self]
  · have he (L : PredictableElementary ℱ T P) :=
      brownianIntegralL2_elementary_provider hB i ⟨T, le_rfl⟩ L (elementaryInput L)
        (elementaryInput_ae L)
    dsimp only [d]
    rw [map_sub, map_sum]
    filter_upwards [he H, ae_all_iff.2 (fun r => he (K r)),
      Lp.coeFn_sub (brownianIntegralL2 hB i ⟨T, le_rfl⟩ (elementaryInput H))
        (∑ r, brownianIntegralL2 hB i ⟨T, le_rfl⟩ (elementaryInput (K r))),
      Lp.coeFn_fun_finsetSum Finset.univ
        (fun r => brownianIntegralL2 hB i ⟨T, le_rfl⟩ (elementaryInput (K r)))] with ω hH hK hd hsum
    rw [hd, Pi.sub_apply, hsum, hH]
    simp only [hK]
    have hs : (∑ r, (K r).brownianSum B i ⟨T, le_rfl⟩ ω) =
        H.brownianSum B i ⟨T, le_rfl⟩ ω - H.brownianSum B i (σ ω) ω := by
      calc
        _ = ∑ r : {r // r ∈ grid}, if σ ω = r.val then
            H.brownianSum B i ⟨T, le_rfl⟩ ω - H.brownianSum B i r.val ω else 0 := by
          apply Finset.sum_congr rfl
          intro r _
          simpa only [K, Set.mem_ofPred_eq] using
            afterEvent_sum H r.val {ω | σ ω = r.val} (hmσ r.val r.property) B i ω
        _ = _ := hsel ω (fun r => H.brownianSum B i ⟨T, le_rfl⟩ ω - H.brownianSum B i r ω)
    rw [hs]
    ring

open Classical in
/-- The finite-grid stopped identity holds for every L² input, by elementary
approximation and the isometry, before rounding any stop; [BI-3.4a]. -/
theorem IsContinuousBrownianIntegral.finite_stopped_input
    {hB : IsBrownianVectorOn ℱ a T B P} {i : ι}
    {f : elementaryIntegralDomain ℱ T P} {I : Set.Iic T → Ω → ℝ}
    (hI : IsContinuousBrownianIntegral hB i f I)
    (grid : Finset (Set.Iic T)) (τ : Ω → Set.Iic T)
    (hτ : ∀ ω, τ ω ∈ grid)
    (hmτ : ∀ r ∈ grid, MeasurableSet[ℱ r.val] {ω | τ ω = r}) :
    ∃ g : elementaryIntegralDomain ℱ T P,
      (∀ᵐ z ∂timeProbabilityMeasure T P,
        g.val z = if z.1 ≤ (τ z.2).val then f.val z else 0) ∧
      (brownianIntegralL2 hB i ⟨T, le_rfl⟩ g : Ω → ℝ) =ᵐ[P]
        (fun ω => I (τ ω) ω) := by
  classical
  have : IsProbabilityMeasure P := hB.probability
  -- Elementary coefficients on the grid give the stopped input and identity.
  obtain ⟨H, v, hv, hlim⟩ := (mem_elementaryIntegralDomain_iff_provider f.val).mp f.property
  let F : ℕ → elementaryIntegralDomain ℱ T P := fun n =>
    elementaryDomainInclusion ⟨v n, H n, hv n⟩
  have hF : Tendsto F atTop (𝓝 f) := tendsto_subtype_rng.mpr hlim
  choose d hd he using (fun n => elementary_finite_stop (H n) hB i grid τ hτ hmτ)
  have hm : MeasurableSet {z : ℝ≥0 × Ω | z.1 ≤ (τ z.2).val} := by
    have heq : {z : ℝ≥0 × Ω | z.1 ≤ (τ z.2).val} =
        ⋃ r ∈ grid, Iic r.val ×ˢ {ω | τ ω = r} := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod, Set.mem_Iic]
      constructor
      · intro hz; exact ⟨τ z.2, hτ z.2, hz, rfl⟩
      · rintro ⟨r, _, hz, hr⟩; simpa only [hr] using hz
    rw [heq]
    exact MeasurableSet.biUnion grid.countable_toSet
      (fun r hr => measurableSet_Iic.prod (ℱ.le r.val _ (hmτ r hr)))
  let V (z : ℝ≥0 × Ω) := if z.1 ≤ (τ z.2).val then f.val z else 0
  have hV : MemLp V 2 (timeProbabilityMeasure T P) :=
      (Lp.memLp f.val).indicator hm.nullMeasurableSet
  let e := hV.toLp V
  -- Masking contracts ordinary L², so the finite-grid identity passes to completion.
  have hb (n) : ‖(d n).val - e‖ ≤ ‖(F n).val - f.val‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hd n, hV.coeFn_toLp, hv n,
      Lp.coeFn_sub (d n).val e, Lp.coeFn_sub (F n).val f.val] with z hdn hez hvz hs ht
    change (F n).val z = (H n).process z.1 z.2 at hvz
    rw [hs, ht, Pi.sub_apply, Pi.sub_apply, hdn, hez, hvz]
    dsimp only [V]
    split <;> simp only [sub_self, norm_zero, le_refl, norm_nonneg]
  have hde : Tendsto (fun n => (d n).val) atTop (𝓝 e) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero (fun n => norm_nonneg _) hb (by simpa only [Function.comp_def, sub_self,
      norm_zero] using
      ((((continuous_subtypeVal.tendsto f).comp hF).sub_const f.val).norm))
  have hemem := isClosed_elementaryIntegralDomain_provider.mem_of_tendsto hde
    (Eventually.of_forall (fun n => (d n).property))
  let g : elementaryIntegralDomain ℱ T P := ⟨e, hemem⟩
  have hdg : Tendsto d atTop (𝓝 g) := tendsto_subtype_rng.mpr hde
  refine ⟨g, hV.coeFn_toLp, ?_⟩
  -- On a finite grid, endpoint convergence suffices for random evaluation.
  have hpath : TendstoInMeasure P (fun n ω => (H n).brownianSum B i (τ ω) ω)
      atTop (fun ω => I (τ ω) ω) := by
    apply tendstoInMeasure_finite_evaluation grid τ hτ
      (fun r hr => ℱ.le r.val _ (hmτ r hr))
      (fun n r => (H n).brownianSum B i r) I
      (fun n r => ((H n).measurable_brownianSum_provider hB i r).mono (ℱ.le r.val) le_rfl)
    intro r
    exact (tendstoInMeasure_of_tendsto_Lp
      (tendsto_brownianIntegralL2_provider hB i r F f hF)).congr
        (fun n => brownianIntegralL2_elementary_provider hB i r (H n) (F n) (hv n))
        (hI.2.2 r).symm
  have hinput := (tendstoInMeasure_of_tendsto_Lp
    (tendsto_brownianIntegralL2_provider hB i ⟨T, le_rfl⟩ d g hdg)).congr he
      Filter.EventuallyEq.rfl
  exact tendstoInMeasure_ae_unique hinput hpath

open Classical in
/-- Nested finite grids round a bounded stop upward to decreasing stopping times; [BI-3.4a]. -/
theorem exists_antitone_stopping_grid_approximation
    (τ : Ω → Set.Iic T)
    (hτ : IsStoppingTime ℱ (fun ω => ((τ ω).val : WithTop ℝ≥0)))
    (D : ℕ → Set.Iic T) (hD : DenseRange D) :
    ∃ (G : ℕ → Finset (Set.Iic T)) (σ : ℕ → Ω → Set.Iic T),
      (∀ n ω, σ n ω ∈ G n) ∧
      (∀ n, ∀ r ∈ G n, MeasurableSet[ℱ r.val] {ω | σ n ω = r}) ∧
      (∀ n ω, τ ω ≤ σ n ω) ∧
      (∀ ω, Antitone (fun n => σ n ω)) ∧
      (∀ n, IsStoppingTime ℱ (fun ω => ((σ n ω).val : WithTop ℝ≥0))) ∧
      ∀ ω, Tendsto (fun n => σ n ω) atTop (𝓝 (τ ω)) := by
  classical
  let G (n : ℕ) := insert (⟨T, le_rfl⟩ : Set.Iic T) ((Finset.range n).image D)
  let S (n : ℕ) (ω : Ω) := (G n).filter (fun v => τ ω ≤ v)
  have hne (n ω) : (S n ω).Nonempty :=
    ⟨⟨T, le_rfl⟩, Finset.mem_filter.2 ⟨Finset.mem_insert_self _ _, (τ ω).property⟩⟩
  let σ (n : ℕ) (ω : Ω) := (S n ω).min' (hne n ω)
  have hmem (n ω) : σ n ω ∈ G n ∧ τ ω ≤ σ n ω :=
    Finset.mem_filter.1 (Finset.min'_mem _ _)
  have hle (n ω v) (hv : v ∈ G n) (hτv : τ ω ≤ v) : σ n ω ≤ v :=
    Finset.min'_le _ _ (Finset.mem_filter.2 ⟨hv, hτv⟩)
  have hm (r : Set.Iic T) : MeasurableSet[ℱ r.val] {ω | τ ω ≤ r} := by
    convert hτ.measurableSet_le r.val using 1
    ext ω
    exact (show ((τ ω).val : WithTop ℝ≥0) ≤ r.val ↔ (τ ω).val ≤ r.val from
      WithTop.coe_le_coe).symm
  have hmgrid (n : ℕ) (r : Set.Iic T) (hr : r ∈ G n) :
      MeasurableSet[ℱ r.val] {ω | σ n ω = r} := by
    have heq : {ω | σ n ω = r} = {ω | τ ω ≤ r} \
        ⋃ v ∈ (G n).filter (fun v => v < r), {ω | τ ω ≤ v} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_iUnion, Finset.mem_filter, not_exists]
      constructor
      · intro h
        refine ⟨h ▸ (hmem n ω).2, ?_⟩
        intro v hv hτv
        have hrv := h ▸ hle n ω v hv.1 hτv
        exact (not_le_of_gt hv.2) hrv
      · rintro ⟨hτr, hnone⟩
        apply le_antisymm (hle n ω r hr hτr)
        apply le_of_not_gt
        intro hlt
        exact hnone (σ n ω) ⟨(hmem n ω).1, hlt⟩ (hmem n ω).2
    rw [heq]
    refine (hm r).diff (MeasurableSet.biUnion ((G n).filter (fun v => v < r)).countable_toSet ?_)
    intro v hv
    exact (ℱ.mono (Finset.mem_filter.1 hv).2.le) _ (hm v)
  have hanti (ω : Ω) : Antitone (fun n => σ n ω) := by
    intro n m hnm
    apply hle m ω (σ n ω) _ (hmem n ω).2
    exact Finset.mem_insert.mpr ((Finset.mem_insert.mp (hmem n ω).1).imp_right
      (fun h => Finset.image_subset_image (Finset.range_mono hnm) h))
  have hstop (n : ℕ) : IsStoppingTime ℱ (fun ω => ((σ n ω).val : WithTop ℝ≥0)) := by
    intro t
    have heq : {ω | ((σ n ω).val : WithTop ℝ≥0) ≤ t} =
        ⋃ r ∈ (G n).filter (fun r => r.val ≤ t), {ω | σ n ω = r} := by
      ext ω
      simp only [WithTop.coe_le_coe, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter]
      constructor
      · intro h; exact ⟨σ n ω, ⟨(hmem n ω).1, h⟩, rfl⟩
      · rintro ⟨r, ⟨_, hr⟩, he⟩; simpa only [he] using hr
    rw [heq]
    exact MeasurableSet.biUnion ((G n).filter (fun r => r.val ≤ t)).countable_toSet (fun r hr =>
      (ℱ.mono (Finset.mem_filter.mp hr).2) _ (hmgrid n r (Finset.mem_filter.mp hr).1))
  refine ⟨G, σ, fun n ω => (hmem n ω).1, hmgrid, fun n ω => (hmem n ω).2,
    hanti, hstop, ?_⟩
  intro ω
  apply tendsto_order.2
  constructor
  · intro v hv
    exact Eventually.of_forall (fun n => hv.trans_le (hmem n ω).2)
  · intro v hv
    obtain ⟨w, ⟨k, rfl⟩, hτw, hwv⟩ := hD.exists_between hv
    filter_upwards [eventually_ge_atTop (k + 1)] with n hn
    exact (hle n ω (D k) (Finset.mem_insert_of_mem
      (Finset.mem_image.2 ⟨k, Finset.mem_range.2 (by omega), rfl⟩)) hτw.le).trans_lt hwv

open Classical in
/-- Upward rounding and dominated convergence prove stopping for a general L² input; [BI-3.4a]. -/
theorem IsContinuousBrownianIntegral.stopped_input
    {hB : IsBrownianVectorOn ℱ a T B P} {i : ι}
    {f : elementaryIntegralDomain ℱ T P} {I : Set.Iic T → Ω → ℝ}
    (hI : IsContinuousBrownianIntegral hB i f I)
    (τ : Ω → Set.Iic T)
    (hτ : IsStoppingTime ℱ (fun ω => ((τ ω).val : WithTop ℝ≥0))) :
    ∃ d : elementaryIntegralDomain ℱ T P,
      (∀ᵐ z ∂timeProbabilityMeasure T P,
        d.val z = if z.1 ≤ (τ z.2).val then f.val z else 0) ∧
      (brownianIntegralL2 hB i ⟨T, le_rfl⟩ d : Ω → ℝ) =ᵐ[P]
        (fun ω => I (τ ω) ω) := by
  have : IsProbabilityMeasure P := hB.probability
  have : Nonempty (Set.Iic T) := ⟨⟨0, T.val_nonneg⟩⟩
  obtain ⟨D, hD⟩ := TopologicalSpace.exists_dense_seq (Set.Iic T)
  obtain ⟨G, σ, hσG, hmσ, hge, _, _, hσlim⟩ := exists_antitone_stopping_grid_approximation τ hτ D hD
  choose d hd hsum using (fun n => hI.finite_stopped_input (G n) (σ n) (hσG n) (hmσ n))
  let x (n : ℕ) (z : ℝ≥0 × Ω) := if z.1 ≤ (σ n z.2).val then f.val z else 0
  let v (z : ℝ≥0 × Ω) := if z.1 ≤ (τ z.2).val then f.val z else 0
  have hlim (z) : Tendsto (fun n => x n z) atTop (𝓝 (v z)) := by
    have heq : ∀ᶠ n in atTop, x n z = v z := by
      by_cases hz : z.1 ≤ (τ z.2).val
      · exact Eventually.of_forall (fun n => by
          simp only [x, v, ite_eq_left (hz.trans (hge n z.2)), ite_eq_left hz])
      have ht := (continuous_subtypeVal.tendsto (τ z.2)).comp (hσlim z.2)
      filter_upwards [(tendsto_order.1 ht).2 _ (lt_of_not_ge hz)] with n hn
      change (σ n z.2).val < z.1 at hn
      simp only [x, v, ite_eq_right (not_le_of_gt hn), ite_eq_right hz]
    exact tendsto_const_nhds.congr' (Filter.EventuallyEq.symm heq)
  have hxm (n) : AEStronglyMeasurable (x n) (timeProbabilityMeasure T P) :=
    (Lp.memLp (d n).val).aestronglyMeasurable.congr (hd n)
  have hvm := aestronglyMeasurable_of_tendsto_ae atTop hxm (Eventually.of_forall hlim)
  have hv : MemLp v 2 (timeProbabilityMeasure T P) :=
    (Lp.memLp f.val).mono hvm (Eventually.of_forall (fun z => by
      by_cases hz : z.1 ≤ (τ z.2).val
      · simp only [v, ite_eq_left hz]; exact le_rfl
      · simp only [v, ite_eq_right hz, norm_zero]; exact norm_nonneg _))
  let e := hv.toLp v
  -- Dominated convergence for squared differences gives convergence in ordinary L².
  have hbd (n) : ∀ᵐ z ∂timeProbabilityMeasure T P,
      ‖(x n z - v z) ^ 2‖ ≤ f.val z ^ 2 :=
    Eventually.of_forall (fun z => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      dsimp only [x, v]; split_ifs <;> nlinarith only [sq_nonneg (f.val z)])
  have hlimsq : ∀ᵐ z ∂timeProbabilityMeasure T P,
      Tendsto (fun n => (x n z - v z) ^ 2) atTop (𝓝 (0 : ℝ)) :=
    Eventually.of_forall (fun z => by
      convert ((hlim z).sub_const (v z)).pow 2 using 1; norm_num)
  have hi := tendsto_integral_of_dominated_convergence
    (F := fun n z => (x n z - v z) ^ 2) (f := fun _ => (0 : ℝ))
    (fun z => f.val z ^ 2)
    (fun n => ((hxm n).sub hvm).pow 2) (Lp.memLp f.val).integrable_sq hbd hlimsq
  have hnorm : Tendsto (fun n => ‖(d n).val - e‖) atTop (𝓝 0) := by
    have heq (n) : (∫ z, (x n z - v z) ^ 2 ∂timeProbabilityMeasure T P) =
        ‖(d n).val - e‖ ^ 2 := by
      rw [← (integral_sq_eq_norm_sq ((d n).val - e)).2]
      apply integral_congr_ae
      filter_upwards [hd n, hv.coeFn_toLp, Lp.coeFn_sub (d n).val e] with z hn he hs
      rw [hs, Pi.sub_apply, hn, he]
    simpa only [Function.comp_def, heq, integral_zero, Real.sqrt_sq_eq_abs, abs_norm,
      Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hi
  have he := tendsto_iff_norm_sub_tendsto_zero.2 hnorm
  have hemem := isClosed_elementaryIntegralDomain_provider.mem_of_tendsto he
    (Eventually.of_forall (fun n => (d n).property))
  let q : elementaryIntegralDomain ℱ T P := ⟨e, hemem⟩
  have hdq : Tendsto d atTop (𝓝 q) := tendsto_subtype_rng.mpr he
  refine ⟨q, hv.coeFn_toLp, ?_⟩
  have hpath : ∀ᵐ ω ∂P, Tendsto (fun n => I (σ n ω) ω)
      atTop (𝓝 (I (τ ω) ω)) := by
    filter_upwards [hI.2.1] with ω hc
    exact (hc.tendsto (τ ω)).comp (hσlim ω)
  have hp := tendstoInMeasure_of_tendsto_ae
    (fun n => (Lp.memLp _).aestronglyMeasurable.congr (hsum n)) hpath
  have hq := tendstoInMeasure_of_tendsto_Lp
    (tendsto_brownianIntegralL2_provider hB i ⟨T, le_rfl⟩ d q hdq)
  exact tendstoInMeasure_ae_unique (hq.congr hsum Filter.EventuallyEq.rfl) hp

open Classical in
/-- Stopping an elementary integral is the specialization of the L² stopped identity; [BI-3.4a]. -/
theorem PredictableElementary.stopped_input
    (H : PredictableElementary ℱ T P) (hB : IsBrownianVectorOn ℱ a T B P) (i : ι)
    (τ : Ω → Set.Iic T)
    (hτ : IsStoppingTime ℱ (fun ω => ((τ ω).val : WithTop ℝ≥0))) :
    ∃ d : elementaryIntegralDomain ℱ T P,
      (∀ᵐ z ∂timeProbabilityMeasure T P,
        d.val z = if z.1 ≤ (τ z.2).val then H.process z.1 z.2 else 0) ∧
      (brownianIntegralL2 hB i ⟨T, le_rfl⟩ d : Ω → ℝ) =ᵐ[P]
        (fun ω => H.brownianSum B i (τ ω) ω) := by
  have : IsProbabilityMeasure P := hB.probability
  have hI : IsContinuousBrownianIntegral hB i (elementaryInput H) (H.brownianSum B i) :=
    ⟨H.measurable_brownianSum_provider hB i, H.continuous_brownianSum hB i,
      fun u => (brownianIntegralL2_elementary_provider hB i u H
        (elementaryInput H) (elementaryInput_ae H)).symm⟩
  obtain ⟨d, hd, he⟩ := hI.stopped_input τ hτ
  refine ⟨d, ?_, he⟩
  filter_upwards [hd, elementaryInput_ae H] with z hz hH
  rw [hz, hH]

end Stopping

end PathLaws
end
