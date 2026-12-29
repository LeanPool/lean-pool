/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.StochasticIntegral.Continuous
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.MeasureTheory.PiSystem

/-! # Stopped aux -/

@[expose] public section

namespace PathLaws

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology symmDiff

/-- Indicator density for a generating pi-system in a finite measure space;
this is the measurable-set approximation step used in [BI-3.4a]. -/
theorem indicator_mem_closedSubmodule_of_piSystem
    {X : Type*} {m : MeasurableSpace X} {μ : Measure X} [IsFiniteMeasure μ]
    (D : Submodule ℝ (Lp ℝ 2 μ)) (hD : IsClosed (D : Set (Lp ℝ 2 μ)))
    (S : Set (Set X)) (hm : m = MeasurableSpace.generateFrom S)
    (hS : IsPiSystem S)
    (hbase : ∀ s ∈ S, ∀ hs : MeasurableSet s,
      indicatorConstLp 2 hs (measure_ne_top μ s) (1 : ℝ) ∈ D)
    (hone : indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ univ) (1 : ℝ) ∈ D)
    (s : Set X) (hs : MeasurableSet s) :
    indicatorConstLp 2 hs (measure_ne_top μ s) (1 : ℝ) ∈ D := by
  classical
  -- A closed linear space containing the generators is a Dynkin system.
  induction s, hs using MeasurableSpace.induction_on_inter hm hS with
  | empty => simpa only [indicatorConstLp_empty] using D.zero_mem
  | basic s hs => exact hbase s hs _
  | compl s hs ih =>
    have heq : indicatorConstLp 2 hs.compl (measure_ne_top μ sᶜ) (1 : ℝ) =
        indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ univ) (1 : ℝ) -
          indicatorConstLp 2 hs (measure_ne_top μ s) (1 : ℝ) := by
      apply Lp.ext
      filter_upwards [indicatorConstLp_coeFn (μ := μ) (p := 2) (c := (1 : ℝ))
          (hs := hs.compl) (hμs := measure_ne_top μ sᶜ),
        indicatorConstLp_coeFn (μ := μ) (p := 2) (c := (1 : ℝ))
          (hs := MeasurableSet.univ) (hμs := measure_ne_top μ univ),
        indicatorConstLp_coeFn (μ := μ) (p := 2) (c := (1 : ℝ))
          (hs := hs) (hμs := measure_ne_top μ s),
        Lp.coeFn_sub
          (indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ univ) (1 : ℝ))
          (indicatorConstLp 2 hs (measure_ne_top μ s) (1 : ℝ))] with x hc hu hs' hd
      rw [hd, Pi.sub_apply, hc, hu, hs']
      by_cases hx : x ∈ s <;> simp [hx]
    rw [heq]
    exact D.sub_mem hone ih
  | iUnion f hdis hf ih =>
    let A (n : ℕ) := ⋃ i ∈ Finset.range n, f i
    have hA (n : ℕ) : MeasurableSet (A n) := by
      dsimp [A]
      exact MeasurableSet.biUnion (Set.to_countable _) (fun i _ => hf i)
    have hmem (n : ℕ) : indicatorConstLp 2 (hA n) (measure_ne_top μ (A n)) (1 : ℝ) ∈ D := by
      induction n with
      | zero => simp [A]
      | succ n ihn =>
        have ha : A (n + 1) = A n ∪ f n := by
          ext x
          simp only [A, Set.mem_iUnion, Finset.mem_range, Set.mem_union, exists_prop]
          constructor
          · rintro ⟨i, hi, hx⟩
            obtain hi | rfl := lt_or_eq_of_le (Nat.lt_succ_iff.mp hi)
            · exact Or.inl ⟨i, hi, hx⟩
            · exact Or.inr hx
          · rintro (⟨i, hi, hx⟩ | hx)
            · exact ⟨i, Nat.lt_succ_of_lt hi, hx⟩
            · exact ⟨n, Nat.lt_succ_self n, hx⟩
        have hd : Disjoint (A n) (f n) := by
          rw [Set.disjoint_iUnion_left]
          intro i
          rw [Set.disjoint_iUnion_left]
          intro hi
          exact hdis (Nat.ne_of_lt (Finset.mem_range.mp hi))
        have heq : indicatorConstLp 2 (hA (n + 1)) (measure_ne_top μ (A (n + 1))) (1 : ℝ) =
            indicatorConstLp 2 (hA n) (measure_ne_top μ (A n)) (1 : ℝ) +
            indicatorConstLp 2 (hf n) (measure_ne_top μ (f n)) (1 : ℝ) := by
          convert indicatorConstLp_disjoint_union (hA n) (hf n)
            (measure_ne_top μ (A n)) (measure_ne_top μ (f n)) hd (1 : ℝ) using 1
          congr 1
        rw [heq]
        exact D.add_mem ihn (ih n)
    have htail : Tendsto (fun n => μ (⋃ i ≥ n, f i)) atTop (𝓝 0) :=
      tendsto_measure_biUnion_Ici_zero_of_pairwise_disjoint
        (fun i => (hf i).nullMeasurableSet) hdis
    have heq (n : ℕ) : A n ∆ (⋃ i, f i) = ⋃ i ≥ n, f i := by
      ext x
      simp only [A, Set.mem_symmDiff, Set.mem_iUnion, Finset.mem_range, exists_prop]
      constructor
      · rintro (⟨⟨i, hi, hx⟩, hn⟩ | ⟨⟨i, hx⟩, hn⟩)
        · exact False.elim (hn ⟨i, hx⟩)
        · exact ⟨i, le_of_not_gt (fun hi => hn ⟨i, hi, hx⟩), hx⟩
      · rintro ⟨i, hi, hx⟩
        right
        refine ⟨⟨i, hx⟩, ?_⟩
        rintro ⟨j, hj, hjx⟩
        exact (hdis (Nat.ne_of_lt (hj.trans_le hi))).le_bot ⟨hjx, hx⟩
    have ht : Tendsto (fun n => indicatorConstLp 2 (hA n) (measure_ne_top μ (A n)) (1 : ℝ))
        atTop (𝓝 (indicatorConstLp 2 (MeasurableSet.iUnion hf)
          (measure_ne_top μ (⋃ i, f i)) (1 : ℝ))) := by
      apply tendsto_indicatorConstLp_set (by norm_num)
      simpa only [heq] using htail
    exact hD.mem_of_tendsto ht (Eventually.of_forall hmem)

/-- A closed submodule containing the indicators of a smaller sigma-algebra
contains its square-integrable measurable functions; used in [BI-3.4a]. -/
theorem mem_closedSubmodule_of_stronglyMeasurable
    {X : Type*} {m : MeasurableSpace X} {μ : Measure X} [IsFiniteMeasure μ]
    {m' : MeasurableSpace X} (hm : m' ≤ m)
    (D : Submodule ℝ (Lp ℝ 2 μ)) (hD : IsClosed (D : Set (Lp ℝ 2 μ)))
    (hind : ∀ s, ∀ hs : MeasurableSet[m'] s,
      indicatorConstLp 2 (hm s hs) (measure_ne_top μ s) (1 : ℝ) ∈ D)
    (F : X → ℝ) (hF : StronglyMeasurable[m'] F) (hmem : MemLp F 2 μ) :
    hmem.toLp F ∈ D := by
  classical
  let ν := μ.trim hm
  have hp : @MeasurePreserving X X m m' id μ ν :=
    @MeasurePreserving.mk X X m m' id μ ν
      (@measurable_id'' X m' m hm) (@trim_eq_map X m' m μ hm).symm
  let L := Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ id hp
  have hi (s : Set X) (hs : MeasurableSet[m'] s) (c : ℝ) :
      L (indicatorConstLp 2 hs (measure_ne_top ν s) c) =
        c • indicatorConstLp 2 (hm s hs) (measure_ne_top μ s) (1 : ℝ) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving
        (indicatorConstLp 2 hs (measure_ne_top ν s) c) hp,
      ae_eq_of_ae_eq_trim (indicatorConstLp_coeFn (μ := ν) (p := 2)
        (hs := hs) (hμs := measure_ne_top ν s) (c := c)),
      Lp.coeFn_smul c (indicatorConstLp 2 (hm s hs) (measure_ne_top μ s) (1 : ℝ)),
      indicatorConstLp_coeFn (μ := μ) (p := 2) (hs := hm s hs)
        (hμs := measure_ne_top μ s) (c := (1 : ℝ))] with x hx hc hsm h1
    change (Lp.compMeasurePreserving id hp _) x = _
    rw [hx]
    change (indicatorConstLp 2 hs (measure_ne_top ν s) c) x = _
    rw [hc, hsm, Pi.smul_apply, h1]
    by_cases hxs : x ∈ s <;> simp [hxs]
  have hall : ∀ f : @Lp X ℝ m' _ 2 ν, L f ∈ D := by
    refine Lp.induction (by norm_num) (fun f => L f ∈ D) ?_ ?_ ?_
    · intro c s hs _
      change L (indicatorConstLp 2 hs (measure_ne_top ν s) c) ∈ D
      rw [hi]
      exact D.smul_mem c (hind s hs)
    · intro f g _ _ _ hf hg
      exact D.add_mem hf hg
    · exact hD.preimage L.continuous
  have htrim : @MemLp X ℝ m' _ _ F 2 ν := by
    rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero, eLpNorm_trim hm hF]
    exact hmem.eLpNorm_lt_top
  have heq : L (htrim.toLp F) = hmem.toLp F := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving (htrim.toLp F) hp,
      ae_eq_of_ae_eq_trim htrim.coeFn_toLp, hmem.coeFn_toLp] with x hx hxt hxm
    change (Lp.compMeasurePreserving id hp _) x = _
    rw [hx]
    exact hxt.trans hxm.symm
  rw [← heq]
  exact hall _

private def predictableGenerators {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) : Set (Set (ℝ≥0 × Ω)) :=
  {s | ∃ A, MeasurableSet[ℱ 0] A ∧ s = {0} ×ˢ A} ∪
    {s | ∃ t A, MeasurableSet[ℱ t] A ∧ s = Ioi t ×ˢ A}

private theorem predictableGenerators_pi {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) : IsPiSystem (predictableGenerators ℱ) := by
  rintro s (⟨A, hA, rfl⟩ | ⟨t, A, hA, rfl⟩)
    v (⟨B, hB, rfl⟩ | ⟨u, B, hB, rfl⟩) hne
  · left
    exact ⟨A ∩ B, hA.inter hB, by ext z; simp only [Set.mem_inter_iff,
      Set.mem_prod, Set.mem_singleton_iff]; tauto⟩
  · obtain ⟨z, hz, hz'⟩ := hne
    have hz0 : z.1 = 0 := hz.1
    exact False.elim (not_lt_of_ge (show (0 : ℝ≥0) ≤ u from zero_le) (hz0 ▸ hz'.1))
  · obtain ⟨z, hz, hz'⟩ := hne
    have hz0 : z.1 = 0 := hz'.1
    exact False.elim (not_lt_of_ge (show (0 : ℝ≥0) ≤ t from zero_le) (hz0 ▸ hz.1))
  · right
    refine ⟨max t u, A ∩ B,
      (ℱ.mono (le_max_left t u) _ hA).inter (ℱ.mono (le_max_right t u) _ hB), ?_⟩
    ext z
    simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_Ioi, max_lt_iff]
    tauto

/-- The predictable sigma-algebra lies in the ambient product sigma-algebra;
used for predictable L² approximation in [BI-3.4a]. -/
theorem predictable_le_product {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) : ℱ.predictable ≤ (inferInstance : MeasurableSpace ℝ≥0).prod mΩ := by
  apply measurableSpace_le_predictable_of_measurableSet
  · intro A hA
    exact (measurableSet_singleton _).prod (ℱ.le 0 _ hA)
  · intro t A hA
    exact (measurableSet_Ioi (a := t)).prod (ℱ.le t _ hA)

/-- Ordinary time-probability measure is carried by positive times through
the cap; changing the value at time zero has no effect in [BI-3.4a]. -/
theorem ae_timeProbabilityMeasure_mem_Ioc
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (T : ℝ≥0) (P : Measure Ω) [SFinite P] :
    ∀ᵐ z ∂timeProbabilityMeasure T P, z.1 ∈ Ioc (0 : ℝ≥0) T := by
  have ht : ∀ᵐ v ∂Measure.map Real.toNNReal
      (volume.restrict (Icc (0 : ℝ) (T : ℝ))), v ∈ Ioc (0 : ℝ≥0) T := by
    apply (ae_map_iff (by fun_prop) (measurableSet_Ioc)).mpr
    rw [← restrict_Ioc_eq_restrict_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact ⟨Real.toNNReal_pos.mpr hx.1,
      (Real.toNNReal_le_iff_le_coe).mpr hx.2⟩
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.preimage measurable_fst)).mpr
  exact ht.mono (fun _ hv => Eventually.of_forall (fun _ => hv))

private theorem indicator_Ioi_prod_mem_domain
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (T : ℝ≥0) (P : Measure Ω) [IsProbabilityMeasure P]
    (t : ℝ≥0) (A : Set Ω) (hA : MeasurableSet[ℱ t] A) :
    indicatorConstLp 2 ((measurableSet_Ioi (a := t)).prod (ℱ.le t _ hA))
      (by unfold timeProbabilityMeasure; finiteness : timeProbabilityMeasure T P (Ioi t ×ˢ A) ≠ ∞)
      (1 : ℝ) ∈ elementaryIntegralDomain ℱ T P := by
  classical
  let μ := timeProbabilityMeasure T P
  have : IsFiniteMeasure μ := by dsimp [μ, timeProbabilityMeasure]; infer_instance
  by_cases ht : t ≤ T
  · let K : PredictableElementary ℱ T P :=
      { count := 1
        left := fun _ => ⟨t, ht⟩
        right := fun _ => ⟨T, le_rfl⟩
        left_le_right := fun _ => ht
        coeff := fun _ => A.indicator (fun _ => (1 : ℝ))
        measurable_coeff := fun _ => measurable_const.indicator hA
        memLp_coeff := fun _ => (memLp_const (1 : ℝ)).indicator (ℱ.le t _ hA).nullMeasurableSet }
    apply Submodule.le_topologicalClosure _
    apply Submodule.subset_span
    refine ⟨K, ?_⟩
    filter_upwards [indicatorConstLp_coeFn (μ := μ) (p := 2)
      (hs := (measurableSet_Ioi (a := t)).prod (ℱ.le t _ hA)) (hμs := measure_ne_top μ _) (c := (1 :
        ℝ)),
      ae_timeProbabilityMeasure_mem_Ioc T P] with z hz hzt
    rw [hz]
    change (Ioi t ×ˢ A).indicator (fun _ => (1 : ℝ)) z =
      ∑ k : Fin 1, if t < z.1 ∧ z.1 ≤ T then A.indicator (fun _ => (1 : ℝ)) z.2 else 0
    simp only [Fin.sum_univ_one, Set.indicator_apply, Set.mem_prod, Set.mem_Ioi]
    by_cases htz : t < z.1 <;> by_cases hzA : z.2 ∈ A <;> simp [htz, hzA, hzt.2]
  · have heq : indicatorConstLp 2 ((measurableSet_Ioi (a := t)).prod (ℱ.le t _ hA))
        (measure_ne_top μ _) (1 : ℝ) = (0 : Lp ℝ 2 μ) := by
      apply Lp.ext
      filter_upwards [indicatorConstLp_coeFn (μ := μ) (p := 2)
        (hs := (measurableSet_Ioi (a := t)).prod (ℱ.le t _ hA)) (hμs := measure_ne_top μ _) (c := (1
          : ℝ)),
        ae_timeProbabilityMeasure_mem_Ioc T P, Lp.coeFn_zero (E := ℝ) (p := 2) (μ := μ)]
        with z hz hzt hz0
      rw [hz, hz0]
      apply Set.indicator_of_notMem
      exact fun hzA => (not_le.mp ht).not_ge (hzA.1.le.trans hzt.2)
    rw [heq]
    exact Submodule.zero_mem _

/-- Indicators of all predictable sets belong to the closed elementary
integral domain. This is the generator-density step in [BI-3.4a]. -/
theorem predictable_indicator_mem_domain
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (T : ℝ≥0) (P : Measure Ω) [IsProbabilityMeasure P]
    (s : Set (ℝ≥0 × Ω)) (hs : MeasurableSet[ℱ.predictable] s) :
    indicatorConstLp 2 (predictable_le_product ℱ s hs)
      (by unfold timeProbabilityMeasure; finiteness : timeProbabilityMeasure T P s ≠ ∞)
      (1 : ℝ) ∈ elementaryIntegralDomain ℱ T P := by
  classical
  let μ := timeProbabilityMeasure T P
  have : IsFiniteMeasure μ := by dsimp [μ, timeProbabilityMeasure]; infer_instance
  let D := elementaryIntegralDomain ℱ T P
  have hD : IsClosed (D : Set (Lp ℝ 2 μ)) := Submodule.isClosed_topologicalClosure _
  let m' := ℱ.predictable
  let hm := predictable_le_product ℱ
  let ν := μ.trim hm
  let m0 := (inferInstance : MeasurableSpace ℝ≥0).prod mΩ
  have hp : @MeasurePreserving (ℝ≥0 × Ω) (ℝ≥0 × Ω) m0 m' id μ ν :=
    @MeasurePreserving.mk _ _ m0 m' id μ ν
      (@measurable_id'' _ m' m0 hm) (@trim_eq_map _ m' m0 μ hm).symm
  let L := @Lp.compMeasurePreservingₗᵢ _ ℝ m0 2 μ _ _ m' ν ℝ _ _ _ _ id hp
  let E := D.comap L.toLinearMap
  have hE : IsClosed (E : Set (Lp ℝ 2 ν)) := hD.preimage L.continuous
  have hmap (r : Set (ℝ≥0 × Ω)) (hr : MeasurableSet[m'] r) :
      L (indicatorConstLp 2 hr (measure_ne_top ν r) (1 : ℝ)) =
        indicatorConstLp 2 (hm r hr) (measure_ne_top μ r) (1 : ℝ) := by
    apply Lp.ext
    filter_upwards [@Lp.coeFn_compMeasurePreserving _ ℝ m0 2 μ _ _ m' ν id
        (indicatorConstLp 2 hr (measure_ne_top ν r) (1 : ℝ)) hp,
      ae_eq_of_ae_eq_trim (indicatorConstLp_coeFn (μ := ν) (p := 2)
        (hs := hr) (hμs := measure_ne_top ν r) (c := (1 : ℝ))),
      indicatorConstLp_coeFn (μ := μ) (p := 2) (hs := hm r hr)
        (hμs := measure_ne_top μ r) (c := (1 : ℝ))] with z hz hzt hzm
    change (@Lp.compMeasurePreserving _ ℝ m0 2 μ _ _ m' ν id hp _) z = _
    rw [hz]
    exact hzt.trans hzm.symm
  have hzero (A : Set Ω) (hA : MeasurableSet[ℱ 0] A) :
      indicatorConstLp 2 ((measurableSet_singleton (0 : ℝ≥0)).prod (ℱ.le 0 _ hA))
        (measure_ne_top μ _) (1 : ℝ) = (0 : Lp ℝ 2 μ) := by
    apply Lp.ext
    filter_upwards [indicatorConstLp_coeFn (μ := μ) (p := 2)
        (hs := (measurableSet_singleton (0 : ℝ≥0)).prod (ℱ.le 0 _ hA))
        (hμs := measure_ne_top μ _) (c := (1 : ℝ)),
      ae_timeProbabilityMeasure_mem_Ioc T P, Lp.coeFn_zero (E := ℝ) (p := 2) (μ := μ)]
      with z hz hzt hz0
    rw [hz, hz0]
    apply Set.indicator_of_notMem
    intro h
    exact hzt.1.ne' h.1
  have hbase : ∀ r ∈ predictableGenerators ℱ, ∀ hr : MeasurableSet[m'] r,
      indicatorConstLp 2 hr (measure_ne_top ν r) (1 : ℝ) ∈ E := by
    rintro r (⟨A, hA, rfl⟩ | ⟨t, A, hA, rfl⟩) hr
    · change L _ ∈ D
      rw [hmap, hzero A hA]
      exact D.zero_mem
    · change L _ ∈ D
      rw [hmap]
      exact indicator_Ioi_prod_mem_domain ℱ T P t A hA
  have hone : indicatorConstLp 2 MeasurableSet.univ (measure_ne_top ν univ) (1 : ℝ) ∈ E := by
    change L _ ∈ D
    rw [hmap]
    have heq : indicatorConstLp 2 (hm univ MeasurableSet.univ) (measure_ne_top μ univ) (1 : ℝ) =
        indicatorConstLp 2 (measurableSet_Ioi.prod MeasurableSet.univ)
          (measure_ne_top μ (Ioi (0 : ℝ≥0) ×ˢ (univ : Set Ω))) (1 : ℝ) := by
      apply Lp.ext
      filter_upwards [indicatorConstLp_coeFn (μ := μ) (p := 2)
          (hs := hm univ MeasurableSet.univ) (hμs := measure_ne_top μ univ) (c := (1 : ℝ)),
        indicatorConstLp_coeFn (μ := μ) (p := 2)
          (hs := measurableSet_Ioi.prod MeasurableSet.univ)
          (hμs := measure_ne_top μ (Ioi (0 : ℝ≥0) ×ˢ (univ : Set Ω))) (c := (1 : ℝ)),
        ae_timeProbabilityMeasure_mem_Ioc T P] with z hz hz' hzt
      rw [hz, hz']
      simp [hzt.1]
    rw [heq]
    exact indicator_Ioi_prod_mem_domain ℱ T P 0 univ MeasurableSet.univ
  have hfinal := indicator_mem_closedSubmodule_of_piSystem E hE
    (predictableGenerators ℱ) rfl (predictableGenerators_pi ℱ) hbase hone s hs
  change L _ ∈ D at hfinal
  rw [hmap] at hfinal
  exact hfinal


/-- Elementary stopping and uniform path approximation identify the integral
of a prefix-masked input with the continuous integral at the stop; [BI-3.4a]. -/
theorem integral_at_stop_of_input
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {a : Matrix ι ι ℝ} {B : Set.Iic T → Ω → EuclideanSpace ℝ ι}
    {hB : IsBrownianVectorOn ℱ a T B P} {i : ι}
    {f : elementaryIntegralDomain ℱ T P} {I : Set.Iic T → Ω → ℝ}
    (hI : IsContinuousBrownianIntegral hB i f I)
    (τ : Ω → Set.Iic T)
    (hτ : IsStoppingTime ℱ (fun ω => ((τ ω).val : WithTop ℝ≥0)))
    (g : elementaryIntegralDomain ℱ T P)
    (hg : ∀ᵐ z ∂timeProbabilityMeasure T P,
      g.val z = if z.1 ≤ (τ z.2).val then f.val z else 0) :
    (brownianIntegralL2 hB i ⟨T, le_rfl⟩ g : Ω → ℝ) =ᵐ[P]
      (fun ω => I (τ ω) ω) := by
  obtain ⟨d, hd, he⟩ := hI.stopped_input τ hτ
  have hdg : d = g := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [hd, hg] with z hdz hgz
    exact hdz.trans hgz.symm
  simpa only [hdg] using he

/-- Left-endpoint approximations give a predictable representative of an
almost surely continuous adapted input, in time and probability; [BI-3.4a]. -/
theorem aestronglyMeasurable_predictable_of_continuous_adapted
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {T : ℝ≥0} {P : Measure Ω} [IsProbabilityMeasure P] {H : ℝ≥0 → Ω → ℝ}
    (hH : (∀ u : Set.Iic T, Measurable[ℱ u.val] (H u.val)) ∧
      (∀ᵐ ω ∂P, Continuous (fun u : Set.Iic T => H u.val ω))) :
    AEStronglyMeasurable[ℱ.predictable] (fun z : ℝ≥0 × Ω => H z.1 z.2)
      (timeProbabilityMeasure T P) := by
  classical
  let q (n k : ℕ) : ℝ≥0 := T * k / (n + 1)
  have hq (n : ℕ) (k : Fin (n + 1)) : q n k ≤ T := by
    dsimp [q]
    rw [div_le_iff₀ (by positivity)]
    gcongr
    exact_mod_cast k.isLt.le
  let F (n : ℕ) (z : ℝ≥0 × Ω) := ∑ k : Fin (n + 1),
    if q n k < z.1 ∧ z.1 ≤ q n (k + 1) then H (q n k) z.2 else 0
  have hm (n) : Measurable[ℱ.predictable] (F n) :=
    Finset.measurable_sum _ (fun k _ => predictable_cell_measurable _ _ _ (hH.1 ⟨_, hq n k⟩))
  have hsamp (v : ℝ≥0) (hv : v ∈ Ioc (0 : ℝ≥0) T) :
      ∃ k : (n : ℕ) → Fin (n + 1),
        (∀ n, q n (k n) < v ∧ v ≤ q n (k n + 1)) ∧
        Tendsto (fun n => (⟨q n (k n), hq n (k n)⟩ : Set.Iic T)) atTop (𝓝 ⟨v, hv.2⟩) := by
    have hv0 : 0 < v := hv.1
    have hT : 0 < T := hv.1.trans_le hv.2
    let r (n : ℕ) : ℝ≥0 := v * (n + 1) / T
    have hp (n) : 1 ≤ ⌈r n⌉₊ := Nat.one_le_ceil_iff.mpr (by dsimp [r]; positivity)
    have hb (n) : ⌈r n⌉₊ ≤ n + 1 := by
      apply Nat.ceil_le.mpr
      dsimp [r]
      rw [div_le_iff₀ hT]
      simpa only [Nat.cast_add, Nat.cast_one, mul_comm] using
        mul_le_mul_of_nonneg_right hv.2 (show (0 : ℝ≥0) ≤ n + 1 by positivity)
    let k (n : ℕ) : Fin (n + 1) := ⟨⌈r n⌉₊ - 1, by have := hp n; have := hb n; omega⟩
    have hcast (n) : ((k n : ℕ) : ℝ≥0) + 1 = ⌈r n⌉₊ := by
      exact_mod_cast Nat.sub_add_cancel (hp n)
    have hcell (n) : q n (k n) < v ∧ v ≤ q n (k n + 1) := by
      have hl : ((k n : ℕ) : ℝ≥0) < r n := Nat.lt_ceil.mp (by dsimp [k]; have := hp n; omega)
      have hu : r n ≤ ((k n : ℕ) : ℝ≥0) + 1 := by rw [hcast]; exact Nat.le_ceil _
      dsimp [r] at hl hu
      have hl' := (lt_div_iff₀ hT).mp hl
      have hu' := (div_le_iff₀ hT).mp hu
      dsimp [q]
      constructor
      · rw [div_lt_iff₀ (by positivity)]; simpa only [mul_comm] using hl'
      · rw [le_div_iff₀ (by positivity)]; simpa only [Nat.cast_add, Nat.cast_one, mul_comm] using
        hu'
    refine ⟨k, hcell, tendsto_subtype_rng.mpr ?_⟩
    apply NNReal.tendsto_coe.mp
    have hlow (n) : (v : ℝ) - (T : ℝ) / (n + 1) ≤ (q n (k n) : ℝ) := by
      have hu := (hcell n).2
      have he : q n (k n + 1) = q n (k n) + T / (n + 1) := by
        dsimp [q]; push_cast; ring
      rw [he] at hu
      have hur : (v : ℝ) ≤ (q n (k n) : ℝ) + (T : ℝ) / (n + 1) := by exact_mod_cast hu
      linarith
    have hlim : Tendsto (fun n : ℕ => (v : ℝ) - (T : ℝ) / (n + 1)) atTop (𝓝 (v : ℝ)) := by
      simpa using tendsto_const_nhds.sub
        ((tendsto_const_div_atTop_nhds_zero_nat (T : ℝ)).comp (tendsto_add_atTop_nat 1))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds hlow
      (fun n => by exact_mod_cast (hcell n).1.le)
  have hlim : ∀ᵐ z ∂timeProbabilityMeasure T P,
      Tendsto (fun n => F n z) atTop (𝓝 (H z.1 z.2)) := by
    have hc : ∀ᵐ z ∂timeProbabilityMeasure T P,
        Continuous (fun u : Set.Iic T => H u.val z.2) :=
      Measure.quasiMeasurePreserving_snd.tendsto_ae hH.2
    filter_upwards [ae_timeProbabilityMeasure_mem_Ioc T P, hc] with z hz hzc
    obtain ⟨k, hk, hkt⟩ := hsamp z.1 hz
    have he (n) : F n z = H (q n (k n)) z.2 := by
      dsimp only [F]
      rw [Finset.sum_eq_single (k n)]
      · exact ite_eq_left (hk n)
      · intro j _ hj
        have hdis : ¬(q n j < z.1 ∧ z.1 ≤ q n (j + 1)) := by
          intro hjc
          have hnj : (k n : ℕ) ≠ j := by intro he; exact hj (Fin.ext he).symm
          obtain hjk | hkj := lt_or_gt_of_ne hnj
          · have hle : q n (k n + 1) ≤ q n j := by
              dsimp [q]
              gcongr
              exact_mod_cast Nat.succ_le_of_lt hjk
            exact (not_lt_of_ge ((hk n).2.trans hle)) hjc.1
          · have hle : q n (j + 1) ≤ q n (k n) := by
              dsimp [q]
              gcongr
              exact_mod_cast Nat.succ_le_of_lt hkj
            exact (not_lt_of_ge (hjc.2.trans hle)) (hk n).1
        simp only [ite_eq_right hdis]
      · simp
    simp_rw [he]
    exact (hzc.tendsto ⟨z.1, hz.2⟩).comp hkt
  -- The extended-real limsup is measurable even on the exceptional nonconvergent paths.
  let G (z : ℝ≥0 × Ω) := (limsup (fun n => (F n z : EReal)) atTop).toReal
  have hmG : StronglyMeasurable[ℱ.predictable] G :=
    ((Measurable.limsup (fun n => (hm n).coe_real_ereal)).ereal_toReal).stronglyMeasurable
  refine ⟨G, hmG, ?_⟩
  filter_upwards [hlim] with z hz
  have ht := (continuous_coe_real_ereal.tendsto (H z.1 z.2)).comp hz
  change Tendsto (fun n => (F n z : EReal)) atTop (𝓝 (H z.1 z.2 : EReal)) at ht
  dsimp only [G]
  rw [ht.limsup_eq]
  simp

end PathLaws

end
