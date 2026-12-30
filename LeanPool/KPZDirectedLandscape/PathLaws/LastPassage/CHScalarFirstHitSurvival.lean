/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHCentralPairNearContact
public import LeanPool.KPZDirectedLandscape.PathLaws.BrownianBridgeGibbs.FirstHitConditioning

/-! # Scalar bridge survival estimate -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace PathLaws.DL

/-- The normalized difference of independent bridges has the scalar bridge
law with normalized endpoint gaps. This extends
`ch_bridge_pair_centered_difference_law` to unequal gaps (Corwin–Hammond
Proposition 5.6, auxiliary reflection calculation). -/
theorem ch_bridge_pair_difference_law (T : ℝ≥0) (hT : (0 : ℝ) < T) (c d : ℝ) :
    (Measure.pi fun i : Fin 2 => (brownianBridgeLaw hT (![0,c] i) (![0,d] i)
      standardWienerPathLaw : Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ))).map
      (fun X => (1 / Real.sqrt 2 : ℝ) • (X 1 - X 0)) =
    (brownianBridgeLaw hT (c / Real.sqrt 2) (d / Real.sqrt 2) standardWienerPathLaw :
      Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)) := by
  let μ : Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) := brownianBridgeLaw hT 0 0 standardWienerPathLaw
  let C := brownianBridgePath hT c d (ContinuousMap.const _ 0)
  let S := fun p : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) => p + C
  let D := fun p : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) × C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) =>
    (1 / Real.sqrt 2 : ℝ) • (p.2 - p.1)
  let H := fun p : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) => p + (1 / Real.sqrt 2 : ℝ) • C
  have mS : Measurable S := by fun_prop
  have mD : Measurable D := by fun_prop
  have mH : Measurable H := by fun_prop
  -- The second bridge is a centered bridge plus its deterministic chord.
  -- The sampler identifies chord addition with the free bridge law.
  have hshift : μ.map S = brownianBridgeLaw hT c d standardWienerPathLaw := by
    change ((standardWienerPathLaw : Measure NonnegativePath).map (brownianBridgePath hT 0 0)).map S
      = _
    rw [Measure.map_map mS (measurable_brownianBridgePath hT 0 0)]
    congr 1
    funext w
    ext u
    simp [S, C, brownianBridgePath, ContinuousMap.const, ContinuousMap.coe_mk]
    ring
  have hp := (measurePreserving_piFinTwo (fun i : Fin 2 =>
    (brownianBridgeLaw hT (![0,c] i) (![0,d] i) standardWienerPathLaw :
      Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)))).map_eq
  have hp' : (Measure.pi fun i : Fin 2 => (brownianBridgeLaw hT (![0,c] i) (![0,d] i)
      standardWienerPathLaw : Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ))).map
      MeasurableEquiv.finTwoArrow = μ.prod (μ.map S) := by
    simpa [μ, hshift] using hp
  -- Normalize the centered difference, then restore the normalized chord.
  have hchord : μ.map H = brownianBridgeLaw hT (c / Real.sqrt 2) (d / Real.sqrt 2)
      standardWienerPathLaw := by
    change ((standardWienerPathLaw : Measure NonnegativePath).map (brownianBridgePath hT 0 0)).map H
      = _
    rw [Measure.map_map mH (measurable_brownianBridgePath hT 0 0)]
    congr 1
    funext w
    ext u
    simp [H, C, brownianBridgePath, ContinuousMap.const, ContinuousMap.coe_mk, div_eq_mul_inv]
    ring
  rw [← hchord]
  have hd : (μ.prod μ).map D = μ := centered_bridge_normalized_difference_law T hT
  rw [← hd]
  change _ = ((μ.prod μ).map D).map H
  rw [Measure.map_map mH mD]
  calc
    _ = (μ.prod (μ.map S)).map D := by
      rw [← hp', Measure.map_map mD MeasurableEquiv.finTwoArrow.measurable]
      rfl
    _ = (μ.prod μ).map (D ∘ Prod.map id S) := by
      conv_lhs => rw [show μ = μ.map id by rw [Measure.map_id],
        Measure.map_prod_map _ _ measurable_id mS, Measure.map_map mD (measurable_id.prodMap mS)]
      rw [Measure.map_id]
    _ = (μ.prod μ).map (H ∘ D) := by
      congr 1
      funext p
      ext u
      simp [D, S, H]
      ring


/-- A standard bridge with positive endpoints has the strict survival mass
obtained from `ch_bridge_pair_difference_law` and `ch_central_pair_order_mass`
(Corwin–Hammond Proposition 5.6, auxiliary reflection calculation). -/
theorem ch_scalar_bridge_strict_survival (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (brownianBridgeLaw hT a b standardWienerPathLaw :
      Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)) {p | ∀ t, 0 < p t} =
      ENNReal.ofReal (1 - Real.exp (-2 * a * b / T)) := by
  let c := Real.sqrt 2 * a
  let d := Real.sqrt 2 * b
  let F := fun X : Fin 2 → C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) =>
    (1 / Real.sqrt 2 : ℝ) • (X 1 - X 0)
  have hr : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hc : c / Real.sqrt 2 = a := by dsimp [c]; field_simp
  have hd : d / Real.sqrt 2 = b := by dsimp [d]; field_simp
  have hm : MeasurableSet {p : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) | ∀ t, 0 < p t} := by
    apply IsOpen.measurableSet
    simpa [Set.range_subset_iff] using
      (ContinuousMap.isOpen_setOfPred_range_subset (X := Set.Icc (0 : ℝ) (T : ℝ))
        (show IsOpen (Set.Ioi (0 : ℝ)) from isOpen_Ioi))
  have hpre : F ⁻¹' {p | ∀ t, 0 < p t} = {X | ∀ t, StrictMono (fun i => X i t)} := by
    ext X
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, F, smul_apply,
      sub_apply, smul_eq_mul]
    constructor
    · intro h t i j hij
      have ht := h t
      have hv : 0 < X 1 t - X 0 t := (mul_pos_iff_of_pos_left (by positivity : 0 < (1 / Real.sqrt 2
        : ℝ))).mp ht
      fin_cases i <;> fin_cases j <;> simp_all
    · intro h t
      have ht := h t (show (0 : Fin 2) < 1 by decide)
      exact mul_pos (by positivity) (sub_pos.mpr ht)
  have h := ch_central_pair_order_mass T hT c d (mul_pos hr ha) (mul_pos hr hb)
  have hlaw := ch_bridge_pair_difference_law T hT c d
  rw [hc, hd] at hlaw
  rw [← hlaw, Measure.map_apply (by fun_prop : Measurable F) hm, hpre]
  rw [h]
  congr 2
  dsimp [c, d]
  rw [show -(Real.sqrt 2 * a) * (Real.sqrt 2 * b) / (T : ℝ) =
    -(Real.sqrt 2 * Real.sqrt 2) * a * b / (T : ℝ) by ring, hs]

/-- The linear survival estimate following from `ch_scalar_bridge_strict_survival`
(Corwin–Hammond Proposition 5.6, auxiliary reflection calculation). -/
theorem ch_scalar_bridge_strict_survival_le (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (brownianBridgeLaw hT a b standardWienerPathLaw :
      Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)).real {p | ∀ t, 0 < p t} ≤
      2 * a * b / T := by
  have hx : -2 * a * b / (T : ℝ) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by nlinarith) hT.le
  have hn : 0 ≤ 1 - Real.exp (-2 * a * b / (T : ℝ)) := by
    have := Real.exp_le_one_iff.mpr hx
    linarith
  have he := Real.add_one_le_exp (-2 * a * b / (T : ℝ))
  change ((brownianBridgeLaw hT a b standardWienerPathLaw :
    Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)) _).toReal ≤ _
  rw [ch_scalar_bridge_strict_survival T hT a b ha hb, ENNReal.toReal_ofReal hn]
  have hs : -2 * a * b / (T : ℝ) = -(2 * a * b / (T : ℝ)) := by ring
  linarith


/-- The unit-parametrized bridge has the same strict survival mass as the
physical bridge, by `map_bridgeTimeChange_brownianBridgeLaw` and
`ch_scalar_bridge_strict_survival` (Corwin–Hammond Proposition 5.6). -/
theorem ch_unit_bridge_strict_survival (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    BrownianBridgeGibbs.unitBridgeKernel standardWienerPathLaw
      (⟨(T : ℝ), hT⟩, (a, b)) {p | ∀ t, 0 < p t} =
      ENNReal.ofReal (1 - Real.exp (-2 * a * b / T)) := by
  let E : Set C(Set.Icc (0 : ℝ) 1, ℝ) := {p | ∀ t, 0 < p t}
  have hm : MeasurableSet E := by
    apply IsOpen.measurableSet
    simpa [E, Set.range_subset_iff] using
      (ContinuousMap.isOpen_setOfPred_range_subset (X := Set.Icc (0 : ℝ) 1)
        (show IsOpen (Set.Ioi (0 : ℝ)) from isOpen_Ioi))
  have hsurj : Function.Surjective (BrownianBridgeGibbs.bridgeUnitTime hT) := by
    intro t
    refine ⟨⟨t.val / T, div_nonneg t.property.1 hT.le, (div_le_one hT).2 t.property.2⟩, ?_⟩
    apply Subtype.ext
    simp only [BrownianBridgeGibbs.bridgeUnitTime, ContinuousMap.coe_mk, zero_add, sub_zero]
    field_simp
  have hpre : (BrownianBridgeGibbs.bridgeTimeChange hT) ⁻¹' E =
      {p | ∀ t, 0 < p t} := by
    ext p
    simp only [Set.mem_preimage, E, Set.mem_ofPred_eq, BrownianBridgeGibbs.bridgeTimeChange,
      ContinuousMap.comp_apply]
    constructor
    · intro h t
      obtain ⟨u, rfl⟩ := hsurj t
      exact h u
    · intro h u
      exact h _
  have hmap := BrownianBridgeGibbs.map_bridgeTimeChange_brownianBridgeLaw
    standardWienerPathLaw hT a b
  change (brownianBridgeLaw hT a b standardWienerPathLaw :
    Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)).map _ = _ at hmap
  simp only [sub_zero] at hmap
  change BrownianBridgeGibbs.unitBridgeKernel standardWienerPathLaw (⟨(T : ℝ), hT⟩, (a, b)) E = _
  rw [← hmap, Measure.map_apply (BrownianBridgeGibbs.continuous_bridgeTimeChange hT).measurable hm,
    hpre, ch_scalar_bridge_strict_survival T hT a b ha hb]


/-- The unit-clock survival probability obeys the linear estimate obtained from
`ch_unit_bridge_strict_survival` (Corwin–Hammond Proposition 5.6). -/
theorem ch_unit_bridge_strict_survival_le (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (BrownianBridgeGibbs.unitBridgeKernel standardWienerPathLaw
      (⟨(T : ℝ), hT⟩, (a, b))).real {p | ∀ t, 0 < p t} ≤ 2 * a * b / T := by
  have hx : -2 * a * b / (T : ℝ) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by nlinarith) hT.le
  have hn : 0 ≤ 1 - Real.exp (-2 * a * b / (T : ℝ)) := by
    have := Real.exp_le_one_iff.mpr hx
    linarith
  have he := Real.add_one_le_exp (-2 * a * b / (T : ℝ))
  change (BrownianBridgeGibbs.unitBridgeKernel standardWienerPathLaw
    (⟨(T : ℝ), hT⟩, (a, b)) _).toReal ≤ _
  rw [ch_unit_bridge_strict_survival T hT a b ha hb, ENNReal.toReal_ofReal hn]
  have hs : -2 * a * b / (T : ℝ) = -(2 * a * b / (T : ℝ)) := by ring
  linarith


/-- A continuous bridge path starting above the level and reaching it or below
before the cap has a retained hit, by the intermediate value theorem. This is
the first-hit step in Corwin–Hammond Proposition 5.6, equations (53)–(54). -/
theorem ch_scalar_early_contact_hit {T A : ℝ≥0} (hT : (0 : ℝ) < T)
    (p : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)) (δ : ℝ)
    (hstart : δ < p ⟨0, le_rfl, hT.le⟩)
    (hnear : ∃ t : Set.Icc (0 : ℝ) (T : ℝ), (t : ℝ) ≤ A ∧ p t ≤ δ) :
    p ∈ BrownianBridgeGibbs.bridgeHitEvent A (ContinuousMap.const ℝ≥0 0) δ := by
  obtain ⟨t, ht, hval⟩ := hnear
  let s : ℝ≥0 := ⟨t.val, t.property.1⟩
  let f := BrownianBridgeGibbs.bridgePathExtension p
  have hsT : s ≤ T := t.property.2
  have hsA : s ≤ A := ht
  have hf0 : f 0 = p ⟨0, le_rfl, hT.le⟩ := by
    simp [f, BrownianBridgeGibbs.bridgePathExtension]
  have hfs : f s = p t := by
    change p ⟨(min s T : ℝ≥0), (min s T).coe_nonneg, min_le_right _ _⟩ = p t
    apply congrArg p
    apply Subtype.ext
    change ((min s T : ℝ≥0) : ℝ) = t.val
    rw [min_eq_left hsT]
    rfl
  -- Apply intermediate values to the negated path, which rises across `-δ`.
  obtain ⟨u, hu, huv⟩ := intermediate_value_Icc (show (0 : ℝ≥0) ≤ s from bot_le)
    f.continuous.neg.continuousOn (show -δ ∈ Set.Icc (-f 0) (-f s) from by
      rw [hf0, hfs]
      exact ⟨neg_le_neg hstart.le, neg_le_neg hval⟩)
  refine ⟨u, hu.2.trans hsA, ?_⟩
  simp only [ContinuousMap.const_apply, zero_add]
  change f u = δ
  dsimp at huv
  linarith


/-- Whole-path positivity implies positivity of the unit-parametrized observed
suffix, by `BrownianBridgeGibbs.movingSuffix` (the single-path projection of
Corwin–Hammond Proposition 5.6, equations (53)–(54)). -/
theorem ch_scalar_positive_moving_suffix {T A : ℝ≥0} (hA : A < T)
    (c : Set.Iic A) (p : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ))
    (hp : ∀ t, 0 < p t) :
    ∀ u, 0 < BrownianBridgeGibbs.movingSuffix hA c p u := by
  intro u
  exact hp (BrownianBridgeGibbs.movingSuffixTime hA c u)

/-- The small-start case of the early-contact estimate follows from the
whole-bridge bound `ch_scalar_bridge_strict_survival_le`
(Corwin–Hammond Proposition 5.6, equations (53)–(54)). -/
theorem ch_scalar_early_contact_small_start (T A : ℝ≥0) (hT : (0 : ℝ) < T)
    (a b δ : ℝ) (ha : 0 < a) (hb : 0 < b) (hsmall : a ≤ δ) :
    (brownianBridgeLaw hT a b standardWienerPathLaw :
      Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)).real
      {p | (∀ t, 0 < p t) ∧ ∃ t : Set.Icc (0 : ℝ) (T : ℝ), (t : ℝ) ≤ A ∧ p t ≤ δ} ≤ 4 * δ * b / T
        := by
  have hm := measureReal_mono (μ := (brownianBridgeLaw hT a b standardWienerPathLaw :
    Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)))
    (show {p | (∀ t, 0 < p t) ∧ ∃ t : Set.Icc (0 : ℝ) (T : ℝ), (t : ℝ) ≤ A ∧ p t ≤ δ} ⊆
      {p | ∀ t, 0 < p t} from fun _ h => h.1)
  have hs := ch_scalar_bridge_strict_survival_le T hT a b ha hb
  have hnum : 2 * a * b ≤ 4 * δ * b := by nlinarith [mul_nonneg (sub_nonneg.mpr hsmall) hb.le]
  have hd := div_le_div_of_nonneg_right hnum hT.le
  exact hm.trans (hs.trans hd)


/-- Under the pinned bridge law, early contact from above gives a retained hit
whose observed suffix is positive. This combines
`ch_scalar_early_contact_hit` and `ch_scalar_positive_moving_suffix` in the
single-path projection of Corwin–Hammond Proposition 5.6, (53)–(54). -/
theorem ch_scalar_early_contact_hit_suffix_ae {T A : ℝ≥0}
    (hT : (0 : ℝ) < T) (hA : A < T) (a b δ : ℝ) (ha : δ < a) :
    ∀ᵐ p ∂(brownianBridgeLaw hT a b standardWienerPathLaw :
      Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)),
      ((∀ t, 0 < p t) ∧ ∃ t : Set.Icc (0 : ℝ) (T : ℝ), (t : ℝ) ≤ A ∧ p t ≤ δ) →
      p ∈ BrownianBridgeGibbs.bridgeHitEvent A (ContinuousMap.const ℝ≥0 0) δ ∧
      ∀ u, 0 < BrownianBridgeGibbs.movingSuffix hA
        (BrownianBridgeGibbs.boundedStopTime
          (BrownianBridgeGibbs.bridgeFirstHit A (ContinuousMap.const ℝ≥0 0) δ)
          (BrownianBridgeGibbs.bridgeFirstHit_le A (ContinuousMap.const ℝ≥0 0) δ) p) p u := by
  filter_upwards [Provider.brownianBridgeLaw_endpoints_ae standardWienerPathLaw
    standardWienerPathLaw_isBrownian hT a b] with p hp h
  refine ⟨ch_scalar_early_contact_hit hT p δ (by rw [hp.1]; exact ha) h.2, ?_⟩
  exact ch_scalar_positive_moving_suffix hA _ p h.1


/-- The survival mass of a unit bridge with duration at least half the total
interval is bounded using `ch_unit_bridge_strict_survival_le`
(Corwin–Hammond Proposition 5.6, equations (53)–(54)). -/
theorem ch_unit_bridge_half_duration_bound (T L : ℝ≥0) (hT : (0 : ℝ) < T)
    (hL : (0 : ℝ) < L) (hhalf : (T : ℝ) / 2 ≤ L)
    (δ b : ℝ) (hδ : 0 < δ) (hb : 0 < b) :
    BrownianBridgeGibbs.unitBridgeKernel standardWienerPathLaw
      (⟨(L : ℝ), hL⟩, (δ, b)) {p | ∀ t, 0 < p t} ≤
      ENNReal.ofReal (4 * δ * b / T) := by
  have hy : 2 * δ * b / (L : ℝ) ≤ 4 * δ * b / (T : ℝ) := by
    apply (div_le_div_iff₀ hL hT).2
    nlinarith [mul_nonneg (mul_nonneg hδ.le hb.le) (by linarith : 0 ≤ 2 * (L : ℝ) - T)]
  have hs := ch_unit_bridge_strict_survival_le L hL δ b hδ hb
  have hfin : BrownianBridgeGibbs.unitBridgeKernel standardWienerPathLaw
      (⟨(L : ℝ), hL⟩, (δ, b)) {p | ∀ t, 0 < p t} ≠ ∞ := measure_ne_top _ _
  have he := ENNReal.ofReal_le_ofReal (hs.trans hy)
  simp only [Measure.real] at he
  rw [ENNReal.ofReal_toReal hfin] at he
  exact he


/-- On a retained first hit, the conditional positive suffix mass is bounded
by the half-window survival estimate, using
`BrownianBridgeGibbs.lintegral_firstBarrierHit_suffix`
(Corwin–Hammond Proposition 5.6, equations (53)–(54)). -/
theorem ch_scalar_hit_positive_suffix_bound {T A : ℝ≥0} (hT : (0 : ℝ) < T)
    (hhalf : (A : ℝ) ≤ T / 2) (a b δ : ℝ) (hb : 0 < b) (hδ : 0 < δ) :
    let hA : A < T := by exact_mod_cast (show (A : ℝ) < T by linarith)
    (brownianBridgeLaw hT a b standardWienerPathLaw :
      Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ))
      {p | p ∈ BrownianBridgeGibbs.bridgeHitEvent A (ContinuousMap.const ℝ≥0 0) δ ∧
        ∀ u, 0 < BrownianBridgeGibbs.movingSuffix hA
          (BrownianBridgeGibbs.boundedStopTime
            (BrownianBridgeGibbs.bridgeFirstHit A (ContinuousMap.const ℝ≥0 0) δ)
            (BrownianBridgeGibbs.bridgeFirstHit_le A (ContinuousMap.const ℝ≥0 0) δ) p) p u} ≤
      ENNReal.ofReal (4 * δ * b / T) := by
  dsimp only
  let hA : A < T := by exact_mod_cast (show (A : ℝ) < T by linarith)
  let μ : Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) := brownianBridgeLaw hT a b standardWienerPathLaw
  let E := BrownianBridgeGibbs.bridgeHitEvent (T := T) A (ContinuousMap.const ℝ≥0 0) δ
  let P : Set C(Set.Icc (0 : ℝ) 1, ℝ) := {p | ∀ t, 0 < p t}
  let S := fun p => BrownianBridgeGibbs.movingSuffix hA
    (BrownianBridgeGibbs.boundedStopTime
      (BrownianBridgeGibbs.bridgeFirstHit A (ContinuousMap.const ℝ≥0 0) δ)
      (BrownianBridgeGibbs.bridgeFirstHit_le A (ContinuousMap.const ℝ≥0 0) δ) p) p
  -- Compact-range positivity is open, so its indicator is measurable.
  have hP : MeasurableSet P := by
    apply IsOpen.measurableSet
    simpa [P, Set.range_subset_iff] using
      (ContinuousMap.isOpen_setOfPred_range_subset (X := Set.Icc (0 : ℝ) 1)
        (show IsOpen (Set.Ioi (0 : ℝ)) from isOpen_Ioi))
  have hS : Measurable S := BrownianBridgeGibbs.measurable_stoppingSuffix hA _
    (BrownianBridgeGibbs.isStoppingTime_bridgeFirstHit A (ContinuousMap.const ℝ≥0 0) δ) _
  let F : Unit × C(Set.Icc (0 : ℝ) 1, ℝ) → ℝ≥0∞ := fun z => P.indicator 1 z.2
  have hF : Measurable F := (measurable_const.indicator hP).comp measurable_snd
  -- Condition the observed suffix on the retained first hit.
  have hi := BrownianBridgeGibbs.lintegral_firstBarrierHit_suffix standardWienerPathLaw
    standardWienerPathLaw_isBrownian hT hA a b (ContinuousMap.const ℝ≥0 0) δ
    (fun _ => ()) measurable_const F hF
  change (∫⁻ p in E, P.indicator 1 (S p) ∂μ) = _ at hi
  have houter : μ {p | p ∈ E ∧ S p ∈ P} = ∫⁻ p in E, P.indicator 1 (S p) ∂μ := by
    change μ {p | p ∈ E ∧ S p ∈ P} = ∫⁻ p in E, P.indicator (fun _ => (1 : ℝ≥0∞)) (S p) ∂μ
    rw [lintegral_indicator_const_comp hS hP, one_mul, Measure.restrict_apply (hP.preimage hS)]
    congr 1
    ext p
    simp [and_comm]
  simp only [F, lintegral_indicator_one hP, ContinuousMap.const_apply, zero_add] at hi
  change μ {p | p ∈ E ∧ S p ∈ P} ≤ _
  rw [houter, hi]
  -- The hit time is at most A, leaving at least half the duration; integrate the uniform bound.
  calc
    _ ≤ ∫⁻ _ in E, ENNReal.ofReal (4 * δ * b / T) ∂μ := by
      apply lintegral_mono
      intro p
      let τ := BrownianBridgeGibbs.bridgeFirstHit A (ContinuousMap.const ℝ≥0 0) δ p
      let L : ℝ≥0 := ⟨(T : ℝ) - τ, by
          have := BrownianBridgeGibbs.bridgeFirstHit_le A (ContinuousMap.const ℝ≥0 0) δ p
          exact sub_nonneg.mpr (by exact_mod_cast this.trans hA.le)⟩
      have hL : (0 : ℝ) < L := by
          change 0 < (T : ℝ) - (τ : ℝ)
          have := BrownianBridgeGibbs.bridgeFirstHit_le A (ContinuousMap.const ℝ≥0 0) δ p
          have ht : (BrownianBridgeGibbs.bridgeFirstHit A (ContinuousMap.const ℝ≥0 0) δ p : ℝ) ≤ A
            := by exact_mod_cast this
          change (BrownianBridgeGibbs.bridgeFirstHit A 0 δ p : ℝ) ≤ A at ht
          dsimp [τ]; linarith
      have hLhalf : (T : ℝ) / 2 ≤ L := by
          change (T : ℝ) / 2 ≤ (T : ℝ) - (τ : ℝ)
          have := BrownianBridgeGibbs.bridgeFirstHit_le A (ContinuousMap.const ℝ≥0 0) δ p
          have ht : (BrownianBridgeGibbs.bridgeFirstHit A (ContinuousMap.const ℝ≥0 0) δ p : ℝ) ≤ A
            := by exact_mod_cast this
          change (BrownianBridgeGibbs.bridgeFirstHit A 0 δ p : ℝ) ≤ A at ht
          dsimp [τ]; linarith
      convert ch_unit_bridge_half_duration_bound T L hT hL hLhalf δ b hδ hb using 1
      rfl
    _ ≤ ENNReal.ofReal (4 * δ * b / T) := by
      rw [lintegral_const]
      calc
        _ ≤ ENNReal.ofReal (4 * δ * b / T) * 1 := by
          gcongr
          simpa using (measure_mono (μ := μ) (Set.subset_univ E))
        _ = _ := by simp


/-- Formalizes the first-half scalar first-hit step in Corwin–Hammond
Proposition 5.6, equations (53)–(54), for early near contact and whole-path
positivity. Lean applies `ch_unit_bridge_half_duration_bound`, the linear
estimate derived from exact exponential survival. The paper applies the
square-root estimate cited as Lemma 2.12. Equation (55) is the subsequent
reversed half and lies outside this scalar theorem. If the initial endpoint is
at most `δ`, the separate small-start branch bounds by whole-path survival.
Otherwise, early contact forces the first hit of level `δ`; at that hit the
suffix starts at level `δ`. The conditional suffix law is the scalar bridge
survival law with endpoints `δ` and `b`, and its linear bound is `2 * δ * b / L`
for physical suffix duration `L`. Since the retained hit is no later than
`A ≤ T / 2`, this duration satisfies `L = T - τ ≥ T / 2`, giving the bound. -/
theorem ch_scalar_bridge_early_near_contact_first_hit (T A : ℝ≥0)
    (hT : (0 : ℝ) < T) (hhalf : (A : ℝ) ≤ T / 2)
    (a b δ : ℝ) (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ) :
    (brownianBridgeLaw hT a b standardWienerPathLaw :
      Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)).real
      {p | (∀ t, 0 < p t) ∧ ∃ t : Set.Icc (0 : ℝ) (T : ℝ), (t : ℝ) ≤ A ∧ p t ≤ δ} ≤
      4 * δ * b / T := by
  by_cases hsmall : a ≤ δ
  · -- A small initial endpoint is controlled by whole-path survival.
    exact ch_scalar_early_contact_small_start T A hT a b δ ha hb hsmall
  · -- Otherwise an early contact forces a hit, followed by a positive suffix.
    let hA : A < T := by exact_mod_cast (show (A : ℝ) < T by linarith)
    let μ : Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) := brownianBridgeLaw hT a b standardWienerPathLaw
    let E : Set C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) :=
      {p | (∀ t, 0 < p t) ∧ ∃ t : Set.Icc (0 : ℝ) (T : ℝ), (t : ℝ) ≤ A ∧ p t ≤ δ}
    let H : Set C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) :=
      {p | p ∈ BrownianBridgeGibbs.bridgeHitEvent A (ContinuousMap.const ℝ≥0 0) δ ∧
        ∀ u, 0 < BrownianBridgeGibbs.movingSuffix hA
          (BrownianBridgeGibbs.boundedStopTime
            (BrownianBridgeGibbs.bridgeFirstHit A (ContinuousMap.const ℝ≥0 0) δ)
            (BrownianBridgeGibbs.bridgeFirstHit_le A (ContinuousMap.const ℝ≥0 0) δ) p) p u}
    have hsub : μ E ≤ μ H := measure_mono_ae
      (ch_scalar_early_contact_hit_suffix_ae hT hA a b δ (lt_of_not_ge hsmall))
    have hhit : μ H ≤ ENNReal.ofReal (4 * δ * b / T) :=
      ch_scalar_hit_positive_suffix_bound hT hhalf a b δ hb hδ
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hsub.trans hhit)
    have hn : 0 ≤ 4 * δ * b / (T : ℝ) := by positivity
    change (μ E).toReal ≤ _
    simpa only [ENNReal.toReal_ofReal hn] using hreal

end PathLaws.DL
