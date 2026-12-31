/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHMelonRankLowerStep

/-! # CH melon rank lower gibbs -/

@[expose] public section

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace PathLaws.DL

open BrownianBridgeGibbs AvoidingWalk

/-- A singleton crossing comparison used at equal pins for the first step
of Corwin–Hammond Lemma 5.2 (Lemma 2.6). The downward crossing decreases along the ordered paths. -/
theorem unit_no_wall_down_crossing (T : ℝ) (hT : 0 < T)
    (g : ℝ → ℝ) (hg : ContinuousOn g (Icc 0 T)) (a b A B c : ℝ)
    (hgA : g 0 < A) (hgB : g T < B) (ha : a ≤ A) (hb : b ≤ B) :
    let μ := unitBridgeKernel standardWienerPathLaw (⟨T, hT⟩, (a, b))
    let ν := unitBridgeKernel standardWienerPathLaw (⟨T, hT⟩, (A, B))
    let F := {p : C(Icc (0 : ℝ) 1, ℝ) | ∀ u,
      bridgeTimeChange hT (⟨fun t => g t.val, hg.domRestrict⟩ : C(Icc (0 : ℝ) T, ℝ)) u < p u}
    (cond ν F) {p | ∃ t, p t < c} ≤ μ {p | ∃ t, p t < c} := by
  intro μ ν F
  obtain ⟨ρ, hμ, hν, horder⟩ :=
    unit_no_wall_singleton_coupling T hT g hg a b A B hgA hgB ha hb
  change ρ.map Prod.fst = μ at hμ
  change ρ.map Prod.snd = cond ν F at hν
  let D : Set C(Icc (0 : ℝ) 1, ℝ) := {p | ∃ t, p t < c}
  have hD : MeasurableSet D := by
    apply IsOpen.measurableSet
    simp only [D, Set.ofPred_exists]
    exact isOpen_iUnion fun t => isOpen_lt (continuous_eval_const t) continuous_const
  change (cond ν F) D ≤ μ D
  rw [← hν, ← hμ, Measure.map_apply measurable_snd hD, Measure.map_apply measurable_fst hD]
  apply measure_mono_ae
  filter_upwards [horder] with z hz h
  obtain ⟨t, ht⟩ := h
  exact ⟨t, (hz t).trans_lt ht⟩

-- The unit-clock map preserves the lower wall and the crossing event.
private theorem physical_no_wall_down_crossing (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (g : C(Icc (0 : ℝ) (T : ℝ), ℝ)) (a b c : ℝ)
    (hga : g ⟨0, le_rfl, hT.le⟩ < a)
    (hgb : g ⟨T, hT.le, le_rfl⟩ < b) :
    (cond (brownianBridgeLaw hT a b standardWienerPathLaw :
      Measure C(Icc (0 : ℝ) (T : ℝ), ℝ)) {p | ∀ t, g t < p t})
      {p | ∃ t, p t < c} ≤
    (brownianBridgeLaw hT a b standardWienerPathLaw :
      Measure C(Icc (0 : ℝ) (T : ℝ), ℝ)) {p | ∃ t, p t < c} := by
  let μ : Measure C(Icc (0 : ℝ) (T : ℝ), ℝ) :=
    brownianBridgeLaw hT a b standardWienerPathLaw
  let H := bridgeTimeChange hT
  let E : Set C(Icc (0 : ℝ) 1, ℝ) := {p | ∀ t, H g t < p t}
  let D : Set C(Icc (0 : ℝ) 1, ℝ) := {p | ∃ t, p t < c}
  have hH : Measurable H := (continuous_bridgeTimeChange hT).measurable
  have hE : MeasurableSet E := (isOpen_strict_wall (H g)).measurableSet
  have hD : MeasurableSet D := by
    apply IsOpen.measurableSet
    simp only [D, Set.ofPred_exists]
    exact isOpen_iUnion fun t => isOpen_lt (continuous_eval_const t) continuous_const
  have hpE : H ⁻¹' E = {p | ∀ t, g t < p t} := by
    ext p
    exact ((unitTime_surjective hT).forall (p := fun t => g t < p t)).symm
  have hpD : H ⁻¹' D = {p | ∃ t, p t < c} := by
    ext p
    exact ((unitTime_surjective hT).exists (p := fun t => p t < c)).symm
  have hm : μ.map H = unitBridgeKernel standardWienerPathLaw (⟨(T : ℝ), hT⟩, (a, b)) := by
    simpa only [sub_zero] using map_bridgeTimeChange_brownianBridgeLaw standardWienerPathLaw hT a b
  have hc := map_cond_preimage μ H hH E hE
  rw [hm, hpE] at hc
  let f : ℝ → ℝ := fun t => g (projIcc (0 : ℝ) (T : ℝ) hT.le t)
  have hf : ContinuousOn f (Icc 0 T) := (g.continuous.comp continuous_projIcc).continuousOn
  have hf0 : f 0 < a := by simpa [f] using hga
  have hfT : f T < b := by simpa [f] using hgb
  have hb := unit_no_wall_down_crossing T hT f hf a b a b c hf0 hfT le_rfl le_rfl
  change (cond μ {p | ∀ t, g t < p t}) {p | ∃ t, p t < c} ≤ μ {p | ∃ t, p t < c}
  rw [← hpD]
  rw [← Measure.map_apply hH hD, hc, ← Measure.map_apply hH hD, hm]
  convert hb using 1
  congr 3
  ext p
  simp [f, H, E, bridgeTimeChange, ContinuousMap.comp_apply]

-- Translation preserves the lower-wall and downward-crossing events.
private theorem interval_no_wall_down_crossing (A a b c : ℝ) (hA : 0 < A)
    (g : C(Icc (-A) A, ℝ))
    (hga : g ⟨-A, le_rfl, by linarith⟩ < a)
    (hgb : g ⟨A, by linarith, le_rfl⟩ < b) :
    let h : -A < A := by linarith
    (cond (brownianBridgeLaw h a b standardWienerPathLaw : Measure C(Icc (-A) A, ℝ))
      {p | ∀ t, g t < p t}) {p | ∃ t, p t < c} ≤
    (brownianBridgeLaw h a b standardWienerPathLaw : Measure C(Icc (-A) A, ℝ))
      {p | ∃ t, p t < c} := by
  intro h
  let T : ℝ≥0 := ⟨2 * A, by linarith⟩
  have hT : (0 : ℝ) < T := by change 0 < 2 * A; linarith
  let j : C(Icc (0 : ℝ) (T : ℝ), Icc (-A) A) := ⟨fun t =>
    ⟨-A + t.val, by linarith [t.property.1], by have ht : t.val ≤ 2 * A := t.property.2; linarith⟩,
    by fun_prop⟩
  let k : C(Icc (-A) A, Icc (0 : ℝ) (T : ℝ)) := ⟨fun t =>
    ⟨A + t.val, by linarith [t.property.1], by change A + t.val ≤ 2 * A; linarith [t.property.2]⟩,
    by fun_prop⟩
  have hkj (t : Icc (0 : ℝ) (T : ℝ)) : k (j t) = t := by ext; simp [j, k]
  have hjk (t : Icc (-A) A) : j (k t) = t := by ext; simp [j, k]
  let H : C(Icc (0 : ℝ) (T : ℝ), ℝ) → C(Icc (-A) A, ℝ) := fun p => p.comp k
  have hH : Measurable H := (ContinuousMap.continuous_precomp k).measurable
  let E : Set C(Icc (-A) A, ℝ) := {p | ∀ t, g t < p t}
  let D : Set C(Icc (-A) A, ℝ) := {p | ∃ t, p t < c}
  have hE : MeasurableSet E := (isOpen_strict_wall g).measurableSet
  have hD : MeasurableSet D := by
    apply IsOpen.measurableSet
    simp only [D, Set.ofPred_exists]
    exact isOpen_iUnion fun t => isOpen_lt (continuous_eval_const t) continuous_const
  have hpE : H ⁻¹' E = {p | ∀ t, (g.comp j) t < p t} := by
    ext p
    constructor
    · intro hp t
      have ht := hp (j t)
      simpa only [H, ContinuousMap.comp_apply, hkj] using ht
    · intro hp t
      have ht := hp (k t)
      simpa only [H, ContinuousMap.comp_apply, hjk] using ht
  have hpD : H ⁻¹' D = {p | ∃ t, p t < c} := by
    ext p
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨k t, ht⟩
    · rintro ⟨t, ht⟩
      exact ⟨j t, by simpa only [H, ContinuousMap.comp_apply, hkj] using ht⟩
  let μ : Measure C(Icc (0 : ℝ) (T : ℝ), ℝ) := brownianBridgeLaw hT a b standardWienerPathLaw
  have hm : μ.map H = brownianBridgeLaw h a b standardWienerPathLaw :=
    bridge_time_translate h hT A a b (by ring) (by change A + A = 2 * A; ring)
  have hc := map_cond_preimage μ H hH E hE
  rw [hm, hpE] at hc
  have hleft : (g.comp j) ⟨0, le_rfl, hT.le⟩ < a := by simpa [j] using hga
  have hright : (g.comp j) ⟨T, hT.le, le_rfl⟩ < b := by
    have he : j ⟨T, hT.le, le_rfl⟩ = ⟨A, h.le, le_rfl⟩ := by
      apply Subtype.ext
      change -A + 2 * A = A
      ring
    simpa only [ContinuousMap.comp_apply, he] using hgb
  have hb := physical_no_wall_down_crossing T hT (g.comp j) a b c hleft hright
  change (cond (brownianBridgeLaw h a b standardWienerPathLaw : Measure C(Icc (-A) A, ℝ)) E) D ≤
    (brownianBridgeLaw h a b standardWienerPathLaw : Measure C(Icc (-A) A, ℝ)) D
  rw [← hm]
  rw [← hm] at hc
  rw [← hc, Measure.map_apply hH hD, Measure.map_apply hH hD, hpD]
  exact hb

-- Translate the free bridge and the constant-ceiling bridge to the clock
-- starting at zero; both crossing and ceiling events are preserved.
/-- Corwin–Hammond Lemma 5.2: the free bridge on the resampling interval is
bounded by the constant-ceiling reference bridge. Lemma 2.7 lowers the
pins while the law is free, then Lemma 2.6 imposes the ceiling. -/
theorem interval_free_to_ceiling_crossing (A x b u a d : ℝ) (hA : 0 < A)
    (hgap : Real.sqrt A ≤ b - x) (ha : -b ≤ a) (hd : -b ≤ d) :
    let h : -A < A := by linarith
    (brownianBridgeLaw h a d standardWienerPathLaw : Measure C(Icc (-A) A, ℝ))
      {p | ∃ t, p t < -b - u} ≤
    (cond (brownianBridgeLaw h (-b) (-b) standardWienerPathLaw :
      Measure C(Icc (-A) A, ℝ)) {p | ∀ t, p t < -x})
      {p | ∃ t, p t < -b - u} := by
  intro h
  let T : ℝ≥0 := ⟨2 * A, by linarith⟩
  have hT : (0 : ℝ) < T := by change 0 < 2 * A; linarith
  let j : C(Icc (0 : ℝ) (T : ℝ), Icc (-A) A) := ⟨fun t =>
    ⟨-A + t.val, by linarith [t.property.1], by have ht : t.val ≤ 2 * A := t.property.2; linarith⟩,
    by fun_prop⟩
  let k : C(Icc (-A) A, Icc (0 : ℝ) (T : ℝ)) := ⟨fun t =>
    ⟨A + t.val, by linarith [t.property.1], by change A + t.val ≤ 2 * A; linarith [t.property.2]⟩,
    by fun_prop⟩
  have hkj (t : Icc (0 : ℝ) (T : ℝ)) : k (j t) = t := by ext; simp [j, k]
  let H : C(Icc (0 : ℝ) (T : ℝ), ℝ) → C(Icc (-A) A, ℝ) := fun p => p.comp k
  have hH : Measurable H := (ContinuousMap.continuous_precomp k).measurable
  let C : Set C(Icc (-A) A, ℝ) := {p | ∃ t, p t < -b - u}
  let E : Set C(Icc (-A) A, ℝ) := {p | ∀ t, p t < -x}
  have hC : MeasurableSet C := by
    apply IsOpen.measurableSet
    simp only [C, Set.ofPred_exists]
    exact isOpen_iUnion fun t => isOpen_lt (continuous_eval_const t) continuous_const
  have hE : MeasurableSet E := (isOpen_strict_ceiling (ContinuousMap.const _ (-x))).measurableSet
  have hpC : H ⁻¹' C = {p | ∃ t, p t < -b - u} := by
    ext p
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨k t, ht⟩
    · rintro ⟨t, ht⟩
      exact ⟨j t, by simpa only [H, ContinuousMap.comp_apply, hkj] using ht⟩
  have hpE : H ⁻¹' E = {p | ∀ t, p t < -x} := by
    ext p
    constructor
    · intro hp t
      have ht := hp (j t)
      simpa only [H, ContinuousMap.comp_apply, hkj] using ht
    · intro hp t
      exact hp (k t)
  have hmap (v w : ℝ) : (brownianBridgeLaw hT v w standardWienerPathLaw :
      Measure C(Icc (0 : ℝ) (T : ℝ), ℝ)).map H =
      brownianBridgeLaw h v w standardWienerPathLaw := by
    exact bridge_time_translate h hT A v w (by ring) (by change A + A = 2 * A; ring)
  have hx : x < b := by have hs := Real.sqrt_pos.2 hA; linarith
  have hlower : IsLowerSet C := by
    rintro p r hpr ⟨t, ht⟩
    exact ⟨t, (hpr t).trans_lt ht⟩
  -- Lemma 2.7 lowers the pins of the free bridge on the resampling interval.
  have hpins := brownianBridgeLaw_lower_le h standardWienerPathLaw ha hd hC hlower
  -- Lemma 2.6 imposes the auxiliary ceiling with both reference pins fixed.
  have hfree := fixed_pins_free_to_ceiling_crossing T hT x b (-b-u) hx
  have hc := map_cond_preimage (brownianBridgeLaw hT (-b) (-b) standardWienerPathLaw :
    Measure C(Icc (0 : ℝ) (T : ℝ), ℝ)) H hH E hE
  rw [hmap, hpE] at hc
  change (brownianBridgeLaw h a d standardWienerPathLaw : Measure C(Icc (-A) A, ℝ)) C ≤
    (cond (brownianBridgeLaw h (-b) (-b) standardWienerPathLaw :
      Measure C(Icc (-A) A, ℝ)) E) C
  have hreference : (brownianBridgeLaw h (-b) (-b) standardWienerPathLaw :
      Measure C(Icc (-A) A, ℝ)) C =
      (brownianBridgeLaw hT (-b) (-b) standardWienerPathLaw :
        Measure C(Icc (0 : ℝ) (T : ℝ), ℝ)) {p | ∃ t, p t < -b - u} := by
    rw [← hmap (-b) (-b), Measure.map_apply hH hC, hpC]
  refine hpins.trans ?_
  rw [hreference, ← hc, Measure.map_apply hH hC, hpC]
  exact hfree

/-- Corwin–Hammond Lemma 5.2: the free top-row bridge has the reference
tail bound after translating its clock. -/
theorem interval_free_reference_crossing (A x b u a d : ℝ) (hA : 0 < A)
    (hgap : Real.sqrt A ≤ b - x) (hu : 0 < u) (ha : -b ≤ a) (hd : -b ≤ d) :
    let h : -A < A := by linarith
    (brownianBridgeLaw h a d standardWienerPathLaw : Measure C(Icc (-A) A, ℝ)).real
      {p | ∃ t, p t < -b - u} ≤ Real.exp 2 * Real.exp (-(u ^ 2) / A) := by
  intro h
  -- The Lemma 2.11 input is the accepted duration-2A, variance-one calculation.
  have hr := ch_constant_ceiling_bridge_minimum_tail A x b u hA hgap hu
  let ν : Measure C(Icc (-A) A, ℝ) := brownianBridgeLaw h (-b) (-b) standardWienerPathLaw
  let E : Set C(Icc (-A) A, ℝ) := {p | ∀ t, p t < -x}
  let : IsProbabilityMeasure (cond ν E) := cond_isProbabilityMeasure hr.1.ne'
  exact (ENNReal.toReal_mono (measure_ne_top _ _)
    (interval_free_to_ceiling_crossing A x b u a d hA hgap ha hd)).trans hr.2

-- On an accepted top-row fiber, endpoint support supplies the strict wall
-- clearance needed to remove the lower wall before applying the free bound.
private theorem top_wall_reference_crossing (A x b u a d : ℝ) (hA : 0 < A)
    (hgap : Real.sqrt A ≤ b - x) (hu : 0 < u) (g : C(Icc (-A) A, ℝ))
    (ha : -b ≤ a) (hd : -b ≤ d)
    (hpos : let h : -A < A := by linarith
      0 < (brownianBridgeLaw h a d standardWienerPathLaw : Measure C(Icc (-A) A, ℝ))
        {p | ∀ t, g t < p t}) :
    let h : -A < A := by linarith
    (cond (brownianBridgeLaw h a d standardWienerPathLaw : Measure C(Icc (-A) A, ℝ))
      {p | ∀ t, g t < p t}).real {p | ∃ t, p t < -b - u} ≤
      Real.exp 2 * Real.exp (-(u ^ 2) / A) := by
  let h : -A < A := by linarith
  obtain ⟨p, hp, hpL, hpR⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos.ne'
    (ae_mono Measure.restrict_le_self (Provider.brownianBridgeLaw_endpoints_ae
      standardWienerPathLaw standardWienerPathLaw_isBrownian h a d))
  have hleft : g ⟨-A, le_rfl, h.le⟩ < a := by simpa only [hpL] using hp ⟨-A, le_rfl, h.le⟩
  have hright : g ⟨A, h.le, le_rfl⟩ < d := by simpa only [hpR] using hp ⟨A, h.le, le_rfl⟩
  -- Lemma 2.6 removes the lower neighbor while retaining the actual pins.
  have hc := interval_no_wall_down_crossing A a d (-b-u) hA g hleft hright
  exact (ENNReal.toReal_mono (measure_ne_top _ _) hc).trans
    (interval_free_reference_crossing A x b u a d hA hgap hu ha hd)

-- Lean derivation using `Measure.compProd_apply_prod` to integrate the good
-- fibers and charge the complementary exterior event once.
private theorem preimage_le_of_compProd {Ω α β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    (P : Measure Ω) [IsProbabilityMeasure P] (O : Ω → α) (Y : Ω → β)
    (hO : Measurable O) (hY : Measurable Y) (K : Kernel α β) [IsMarkovKernel K]
    (hjoint : P.map (fun X => (O X, Y X)) = (P.map O) ⊗ₘ K)
    (G : Set α) (E : Set β) (hG : MeasurableSet G) (hE : MeasurableSet E)
    (ε : ℝ≥0∞) (hbound : ∀ᵐ o ∂P.map O, o ∈ G → K o E ≤ ε) :
    P (Y ⁻¹' E) ≤ P (O ⁻¹' Gᶜ) + ε := by
  let : IsProbabilityMeasure (P.map O) :=
    (Measure.isProbabilityMeasure_map_iff hO.aemeasurable).2 inferInstance
  have hrect : P (O ⁻¹' G ∩ Y ⁻¹' E) =
      ∫⁻ o in G, K o E ∂P.map O := by
    rw [← Measure.compProd_apply_prod hG hE, ← hjoint,
      Measure.map_apply (hO.prodMk hY) (hG.prod hE)]
    rfl
  have hgood : P (O ⁻¹' G ∩ Y ⁻¹' E) ≤ ε := by
    rw [hrect]
    calc
      (∫⁻ o in G, K o E ∂P.map O) ≤ ∫⁻ _ in G, ε ∂P.map O :=
        lintegral_mono_ae ((ae_restrict_iff' hG).2 hbound)
      _ = ε * (P.map O) G := by rw [lintegral_const, Measure.restrict_apply_univ]
      _ ≤ ε * 1 := mul_le_mul_right (prob_le_one (μ := P.map O) (s := G)) ε
      _ = ε := mul_one _
  have hbad : Y ⁻¹' E \ O ⁻¹' G ⊆ O ⁻¹' Gᶜ := fun _ hx => hx.2
  calc
    P (Y ⁻¹' E) = P (Y ⁻¹' E ∩ O ⁻¹' G) + P (Y ⁻¹' E \ O ⁻¹' G) :=
      (measure_inter_add_sdiff _ (hO hG)).symm
    _ ≤ ε + P (O ⁻¹' Gᶜ) :=
      add_le_add (inter_comm (Y ⁻¹' E) (O ⁻¹' G) ▸ hgood) (measure_mono hbad)
    _ = P (O ⁻¹' Gᶜ) + ε := add_comm _ _

-- Rewrite the actual adjacent-wall event using the unique successor and,
-- when the row has positive rank, the unique predecessor.
private theorem adjacent_wall_crossing (m : ℕ) (i : Fin (m + 2))
    (hi : i.val + 1 < m + 2) (A x b u a d : ℝ) (hA : 0 < A)
    (hgap : Real.sqrt A ≤ b - x) (hu : 0 < u) (ha : -b ≤ a) (hd : -b ≤ d)
    (w : {j // j ∉ ({i} : Finset (Fin (m + 2)))} → C(Icc (-A) A, ℝ))
    (hw : ∀ j, j.val.val + 1 = i.val → ∀ t, -x ≤ w j t) :
    let h : -A < A := by linarith
    let B := (brownianBridgeLaw h a d standardWienerPathLaw : Measure C(Icc (-A) A, ℝ))
    let F := {p : C(Icc (-A) A, ℝ) |
      (∀ j, j.val.val = i.val + 1 → ∀ t, w j t < p t) ∧
      (∀ j, j.val.val + 1 = i.val → ∀ t, p t < w j t)}
    0 < B F →
      (cond B F).real {p | ∃ t, p t < -b - u} ≤ Real.exp 2 * Real.exp (-(u ^ 2) / A) := by
  intro h B F hpos
  let succRow : {j // j ∉ ({i} : Finset (Fin (m + 2)))} :=
    ⟨⟨i.val + 1, hi⟩, by
      simp only [Finset.mem_singleton]
      intro he
      have hv := congrArg Fin.val he
      change i.val + 1 = i.val at hv
      omega⟩
  have lower (p : C(Icc (-A) A, ℝ)) :
      (∀ j, j.val.val = i.val + 1 → ∀ t, w j t < p t) ↔ ∀ t, w succRow t < p t := by
    constructor
    · exact fun hp => hp succRow rfl
    · intro hp j hj
      have he : j = succRow := Subtype.ext (Fin.ext hj)
      exact he.symm ▸ hp
  by_cases htop : i.val = 0
  · have hF : F = {p | ∀ t, w succRow t < p t} := by
      ext p
      exact ⟨fun hp => (lower p).1 hp.1, fun hp =>
        ⟨(lower p).2 hp, fun j hj => by omega⟩⟩
    rw [hF] at hpos ⊢
    exact top_wall_reference_crossing A x b u a d hA hgap hu (w succRow) ha hd hpos
  · let predRow : {j // j ∉ ({i} : Finset (Fin (m + 2)))} :=
      ⟨⟨i.val - 1, by have := i.isLt; omega⟩, by
        simp only [Finset.mem_singleton]
        intro he
        have hv := congrArg Fin.val he
        change i.val - 1 = i.val at hv
        omega⟩
    have hpred : predRow.val.val + 1 = i.val := by change i.val - 1 + 1 = i.val; omega
    have hF : F = {p | ∀ t, w succRow t < p t ∧ p t < w predRow t} := by
      ext p
      constructor
      · intro hp t
        exact ⟨(lower p).1 hp.1 t, hp.2 predRow hpred t⟩
      · intro hp
        refine ⟨(lower p).2 (fun t => (hp t).1), ?_⟩
        intro j hj
        have he : j = predRow := Subtype.ext (Fin.ext (by change j.val.val = i.val - 1; omega))
        exact he.symm ▸ (fun t => (hp t).2)
    rw [hF] at hpos ⊢
    exact two_wall_reference_crossing A x b u a d hA hgap hu (w succRow) (w predRow)
      ha hd (hw predRow hpred) hpos

/-- Corwin–Hammond Lemma 5.2, single-rank lower-tail step. Apply the
comparisons from Lemmas 2.6, 2.7, and 2.6 in order on each good Gibbs fiber.
The cited Lemma 2.11 input is supplied by
`ch_constant_ceiling_bridge_minimum_tail`: the variance-one calculation on
`[-A, A]` has duration `2 * A` and gives the exponent `-u²/A`.
The kernel evaluation on the good exterior is a Lean derivation. -/
theorem rescaledMelon_rank_lower_step
    (m : ℕ) (i : Fin (m + 2)) (hi : i.val + 1 < m + 2)
    {U V A x b u : ℝ} (hL : U ≤ -A) (hA : 0 < A) (hR : A ≤ V)
    (hclock : 0 < rescaledMelonTime ⟨m + 2, by omega⟩ U)
    (hgap : Real.sqrt A ≤ b - x) (hu : 0 < u) :
    let h : -A < A := by linarith
    let P : Measure (Fin (m + 2) → C(Icc U V, ℝ)) :=
      (rescaledBrownianMelonLaw ⟨m + 2, by omega⟩).toMeasure.map
        (rescaledMelonNormalizedWindow U V)
    let l : Icc U V := ⟨-A, hL, h.le.trans hR⟩
    let r : Icc U V := ⟨A, hL.trans h.le, hR⟩
    let G := {X : Fin (m + 2) → C(Icc U V, ℝ) |
      (∀ j : Fin (m + 2), j.val + 1 = i.val →
        ∀ t : Icc U V, t.val ∈ Icc (-A) A → -x ≤ X j t) ∧
      -b ≤ X i l ∧ -b ≤ X i r}
    P.real {X | ∃ t : Icc U V, t.val ∈ Icc (-A) A ∧ X i t < -b - u} ≤
      P.real Gᶜ + Real.exp 2 * Real.exp (-(u ^ 2) / A) := by
  classical
  intro h P l r G
  let I : Finset (Fin (m + 2)) := {i}
  let J := Icc (-A) A
  let Ω := Fin (m + 2) → C(Icc U V, ℝ)
  let Obs := RescaledMelonSubwindowObservation I U V (-A) A
  let s : C(J, Icc U V) :=
    ⟨fun t => ⟨t.val, hL.trans t.property.1, t.property.2.trans hR⟩, by fun_prop⟩
  let O : Ω → Obs := rescaledMelonSubwindowObserve I U V (-A) A
  let Y : Ω → C(J, ℝ) := fun X => (X i).comp s
  let D : Set C(J, ℝ) := {p | ∃ t, p t < -b - u}
  let row : {j // j ∈ I} := ⟨i, by simp [I]⟩
  let a : Obs → ℝ := fun o => o.1 row ⟨-A, Or.inl le_rfl, hL, h.le.trans hR⟩
  let d : Obs → ℝ := fun o => o.1 row ⟨A, Or.inr le_rfl, hL.trans h.le, hR⟩
  let w := fun (o : Obs) (j : {j // j ∉ I}) => (o.2 j).comp s
  let H : Set Obs := {o | (∀ j, j.val.val + 1 = i.val → ∀ t : J, -x ≤ w o j t) ∧
    -b ≤ a o ∧ -b ≤ d o}
  -- The good exterior depends only on complementary rows and the two pins.
  have hH : MeasurableSet H := by
    have hclosed : IsClosed H := by
      change IsClosed ({o : Obs | ∀ j, j.val.val + 1 = i.val →
        ∀ t : J, -x ≤ w o j t} ∩ ({o | -b ≤ a o} ∩ {o | -b ≤ d o}))
      have ha : Continuous a := (continuous_eval_const _).comp
        ((continuous_apply row).comp continuous_fst)
      have hd : Continuous d := (continuous_eval_const _).comp
        ((continuous_apply row).comp continuous_fst)
      refine IsClosed.inter ?_ ((isClosed_le continuous_const ha).inter
        (isClosed_le continuous_const hd))
      simp only [Set.ofPred_forall]
      refine isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_iInter fun t => ?_
      exact isClosed_le continuous_const ((continuous_eval_const (s t)).comp
        ((continuous_apply j).comp continuous_snd))
    exact hclosed.measurableSet
  have hD : MeasurableSet D := by
    apply IsOpen.measurableSet
    simp only [D, Set.ofPred_exists]
    exact isOpen_iUnion fun t => isOpen_lt (continuous_eval_const t) continuous_const
  have hO : Measurable O := measurable_rescaledMelonSubwindowObserve I U V (-A) A
  have hY : Measurable Y :=
    ((ContinuousMap.continuous_precomp s).comp (continuous_apply i)).measurable
  have hG : O ⁻¹' H = G := by
    ext X
    change ((∀ (j : {j // j ∉ I}), j.val.val + 1 = i.val →
      ∀ t : J, -x ≤ X j.val (s t)) ∧ -b ≤ X i l ∧ -b ≤ X i r) ↔ _
    constructor
    · rintro ⟨hw, hl, hr⟩
      refine ⟨fun j hj t ht => ?_, hl, hr⟩
      have hn : j ∉ I := by
        simp only [I, Finset.mem_singleton]
        rintro rfl
        omega
      exact hw ⟨j, hn⟩ hj ⟨t.val, ht⟩
    · rintro ⟨hw, hl, hr⟩
      exact ⟨fun j hj t => hw j.val hj (s t) t.property, hl, hr⟩
  have hcross : Y ⁻¹' D = {X : Ω | ∃ t : Icc U V,
      t.val ∈ Icc (-A) A ∧ X i t < -b - u} := by
    ext X
    change (∃ t : J, X i (s t) < -b - u) ↔ _
    exact ⟨fun ⟨t, ht⟩ => ⟨s t, t.property, ht⟩,
      fun ⟨t, ht, hc⟩ => ⟨⟨t.val, ht⟩, hc⟩⟩
  let : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff
    (measurable_rescaledMelonNormalizedWindow U V).aemeasurable).2
      (rescaledBrownianMelonLaw ⟨m + 2, by omega⟩).prop
  -- Evaluate the accepted joint law and its almost-everywhere conditional law
  -- on the same observation and path maps.
  let B : Obs → Measure C(J, ℝ) := fun o =>
    brownianBridgeLaw h (a o) (d o) standardWienerPathLaw
  let F : Obs → Set C(J, ℝ) := fun o => {p |
    (∀ j, j.val.val = i.val + 1 → ∀ t, w o j t < p t) ∧
    (∀ j, j.val.val + 1 = i.val → ∀ t, p t < w o j t)}
  have hgibbs : ∃ K : Kernel Obs C(J, ℝ), IsMarkovKernel K ∧
      (∀ᵐ o ∂P.map O, 0 < B o (F o) ∧ K o = cond (B o) (F o)) ∧
      P.map (fun X => (O X, Y X)) = (P.map O) ⊗ₘ K :=
    rescaledMelon_singleton_subwindow_gibbs m i hL hA hR hclock
  obtain ⟨K, hK, hfiber, hjoint⟩ := hgibbs
  let : IsMarkovKernel K := hK
  let δ := Real.exp 2 * Real.exp (-(u ^ 2) / A)
  have hδ : 0 ≤ δ := mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have hbound : ∀ᵐ o ∂P.map O, o ∈ H → K o D ≤ ENNReal.ofReal δ := by
    filter_upwards [hfiber] with o ho
    rintro ⟨hw, ha, hd⟩
    have hb : (cond (B o) (F o)).real D ≤ δ :=
      adjacent_wall_crossing m i hi A x b u (a o) (d o) hA hgap hu ha hd (w o) hw ho.1
    have hr : (K o).real D ≤ δ := ho.2.symm ▸ hb
    have he := ENNReal.ofReal_le_ofReal hr
    rwa [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at he
  have hmass := preimage_le_of_compProd P O Y hO hY K hjoint H D hH hD
    (ENNReal.ofReal δ) hbound
  -- Return to the original events and express the bound in real probabilities.
  rw [preimage_compl, hG, hcross] at hmass
  have hfinite : P Gᶜ + ENNReal.ofReal δ ≠ ∞ := ENNReal.add_ne_top.2
    ⟨measure_ne_top P Gᶜ, ENNReal.ofReal_ne_top⟩
  have hreal := ENNReal.toReal_mono hfinite hmass
  rw [ENNReal.toReal_add (measure_ne_top P Gᶜ) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hδ] at hreal
  exact hreal

end PathLaws.DL
