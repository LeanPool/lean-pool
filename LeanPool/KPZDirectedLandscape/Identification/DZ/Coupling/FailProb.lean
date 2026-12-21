/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.DZ.Coupling.GoodEvent
public import LeanPool.KPZDirectedLandscape.Identification.DZ.Coupling.SlabLaws
public import LeanPool.KPZDirectedLandscape.Identification.Existence.MarginalFact
public import LeanPool.KPZDirectedLandscape.Brownian.Glue.Law
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.Headline.IsDirectedLandscapeLaw

import LeanPool.KPZDirectedLandscape.Identification.DZ.Coupling.BrownianLinear
import LeanPool.KPZDirectedLandscape.Identification.DZ.Marginals.Dov
import LeanPool.KPZDirectedLandscape.Identification.DZ.Steps.TailStepShape
import LeanPool.KPZDirectedLandscape.Identification.Existence.IsDLLaw

/-!
# Failure probabilities of the good events

With `p₀(ℓ) = P[L violates the shape bound with constant ℓ] ≤ C exp(-δ ℓ^{3/2})`
(`fieldShape_tail`):
* the column bound of a pre-landscape fails with probability at most `p₀` (`column_fail_le`);
* for fixed good profiles, the sheet events fail for the middle slab of a pre-landscape with
  probability at most `(k + 1)(n + 2) p₀` (`sheetAll_fail_le`);
* a profile with Brownian increments violates a linear modulus with exponentially small probability
  (`linear_fail_le`).
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace KPZIdentification.DZ.Coupling

open KPZDirectedLandscape KPZDirectedLandscape.Brownian KPZIdentification.Transport
  KPZIdentification.Existence PathLaws.DL.Draft

/-- The shape bound with constant `ℓ` on times in `[0, 1]`. -/
@[expose] def FieldShape (ℓ : ℝ) (K : Field) : Prop :=
  ∀ (a b : ℝ) (hab : a < b), 0 ≤ a → b ≤ 1 → ∀ x w : ℝ,
    |fieldAt K a b hab x w + (x - w) ^ 2 / (b - a)| ≤ ℓ * tailStepErr (b - a) (|x| + |w|)

/-- The shape theorem's tail. -/
theorem fieldShape_tail {P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)}
    (hP : IsDirectedLandscapeLaw P) : ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ ℓ : ℝ, 0 < ℓ →
      (dovFieldLaw P : Measure Field) {K | ¬FieldShape ℓ K} ≤
        ENNReal.ofReal (C * Real.exp (-δ * ℓ ^ ((3 : ℝ) / 2))) := by
  obtain ⟨C, δ, hC, hδ, Rg, -, -, htail, hshape⟩ := tailStep_dov_shape hP
  refine ⟨C, δ, hC, hδ, fun ℓ hℓ => ?_⟩
  have h1 : (dovFieldLaw P : Measure Field) {K | ¬FieldShape ℓ K} ≤
      (dovFieldLaw P : Measure Field) {K | ℓ < Rg K} := by
    refine measure_mono_ae ?_
    filter_upwards [hshape] with K hK hbad
    by_contra hc
    exact hbad fun a b hab ha hb x w => (hK a b hab ha hb x w).trans
      (mul_le_mul_of_nonneg_right (not_lt.mp hc) (tailStepErr_nonneg _ _ (sub_pos.mpr hab)))
  refine h1.trans ?_
  rw [← ofReal_measureReal (measure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal (htail ℓ hℓ)

/-- The column of a sheet with endpoint `y`. -/
@[expose] def sheetCol (y : ℝ) (S : C(ℝ × ℝ, ℝ)) : C(ℝ, ℝ) :=
  S.comp ⟨fun z => (z, y), by fun_prop⟩

theorem measurable_sheetCol (y : ℝ) : Measurable (sheetCol y) :=
  (ContinuousMap.continuous_precomp _).measurable

/-- **The column bound of a pre-landscape** (DZ Corollary 3.6 on one column). -/
theorem column_fail_le {μ : FieldLaw} (hμ : IsDLLaw μ)
    {P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)} (hP : IsDirectedLandscapeLaw P)
    (hM : MarginalFact P) {t : ℝ} (ht0 : 0 ≤ t) (ht : t < 1) (y : ℝ) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    ((μ : Measure Field).map (fieldSlab t 1 ht))
      {S | ¬∀ z, |sheetCol y S z + (z - y) ^ 2 / (1 - t)| ≤ ℓ * (136 + 16 * (|z| + |y|))} ≤
        (dovFieldLaw P : Measure Field) {K | ¬FieldShape ℓ K} := by
  set T : Set C(ℝ, ℝ) := {f | ¬∀ z, |f z + (z - y) ^ 2 / (1 - t)| ≤ ℓ * (136 + 16 * (|z| + |y|))}
  have hT : MeasurableSet T := by
    have e : T = {f : C(ℝ, ℝ) | ∀ z, |f z + (z - y) ^ 2 / (1 - t)| ≤
        ℓ * (136 + 16 * (|z| + |y|))}ᶜ := rfl
    rw [e]
    simp only [ofPred_forall]
    exact (isClosed_iInter fun z => isClosed_le
      ((continuous_eval_const z).add continuous_const).abs continuous_const).measurableSet.compl
  change ((μ : Measure Field).map (fieldSlab t 1 ht)) (sheetCol y ⁻¹' T) ≤ _
  rw [← Measure.map_apply (measurable_sheetCol y) hT,
    Measure.map_map (measurable_sheetCol y) (measurable_fieldSlab t 1 ht)]
  have e : sheetCol y ∘ fieldSlab t 1 ht = fieldColumn t 1 ht y := rfl
  rw [e, map_fieldColumn_eq_dov hμ hP hM ht y,
    Measure.map_apply (measurable_fieldColumn t 1 ht y) hT]
  refine measure_mono fun K hK hshape => hK fun z => ?_
  exact (hshape t 1 ht ht0 le_rfl z y).trans (mul_le_mul_of_nonneg_left
    (tailStepErr_le_lin (by linarith) (by linarith) (by positivity)) hℓ)

theorem measurable_profileF {X : Type*} [MeasurableSpace X] {k : ℕ} (ℓ c : ℝ)
    {H V : X → Fin k → C(ℝ, ℝ)} (hH : Measurable H) (hV : Measurable V) :
    Measurable fun x => profileF ℓ c (H x) (V x) :=
  measurable_patch _ _ _ (fun i m => measurableSet_cellSel _ _ _
    (fun i => (measurable_pi_apply i).comp hH) (fun i => (measurable_pi_apply i).comp hV) i m)
    fun i => (measurable_pi_apply i).comp hH

theorem measurableSet_sheetAll {X : Type*} [MeasurableSpace X] {k : ℕ} (ℓ c : ℝ)
    {H V : X → Fin k → C(ℝ, ℝ)} (hH : Measurable H) (hV : Measurable V) :
    MeasurableSet {p : X × C(ℝ × ℝ, ℝ) | SheetAll ℓ c (H p.1) (V p.1) p.2} := by
  have h1 : ∀ i, Measurable fun p : X × C(ℝ × ℝ, ℝ) => (H p.1 i, p.2) := fun i =>
    (((measurable_pi_apply i).comp hH).comp measurable_fst).prodMk measurable_snd
  have h2 : Measurable fun p : X × C(ℝ × ℝ, ℝ) => (profileF ℓ c (H p.1) (V p.1), p.2) :=
    ((measurable_profileF ℓ c hH hV).comp measurable_fst).prodMk measurable_snd
  simp only [SheetAll, ofPred_and, ofPred_forall]
  exact (MeasurableSet.iInter fun i => (h1 i (measurableSet_sheetNear _ _ _ _ _)).inter
    (h1 i (measurableSet_sheetFar _))).inter (h2 (measurableSet_sheetNear _ _ _ _ _))

/-- **The sheet events for the middle slab of a pre-landscape**, for fixed good profiles. -/
theorem sheetAll_fail_le {μ : FieldLaw} (hμ : IsDLLaw μ)
    {P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)} (hP : IsDirectedLandscapeLaw P)
    (hM : MarginalFact P) {k : ℕ} {ℓ c A θ τ s t : ℝ} {y : Fin k → ℝ} {H V : Fin k → C(ℝ, ℝ)}
    (hs : ScaleOK ℓ c A θ y) (hp : ProfileGood ℓ c A τ y H V) (hlog : Real.log (c ^ 3) = -ℓ)
    (hst : s < t) (hs0 : 0 ≤ s) (ht1 : t ≤ 1) (hr : t - s = c ^ 3) :
    ((μ : Measure Field).map (fieldSlab s t hst)) {S | ¬SheetAll ℓ c H V S} ≤
      (k + 1) * ((gridN ℓ c + 2) * (dovFieldLaw P : Measure Field) {K | ¬FieldShape ℓ K}) := by
  have hν := isDLLaw_dovFieldLaw_of_marginalFact P hP hM
  set p := (dovFieldLaw P : Measure Field) {K | ¬FieldShape ℓ K}
  set a := gridA ℓ
  set g := gridG ℓ c
  set n := gridN ℓ c
  set η := slackEta ℓ c
  have hall : ∀ K, FieldShape ℓ K → SheetAll ℓ c H V (fieldSlab s t hst K) := fun K hK =>
    sheetAll_of_shape hs hp hlog fun x z => by
      have := hK s t hst hs0 ht1 x z
      rwa [hr] at this
  have hnear : ∀ h : C(ℝ, ℝ), (∀ K, SheetAll ℓ c H V (fieldSlab s t hst K) →
      SheetNear a g n (ℓ ^ 2) η h (fieldSlab s t hst K)) →
      (μ : Measure Field) {K | ¬SheetNear a g n (ℓ ^ 2) η h (fieldSlab s t hst K)} ≤ (n + 1) * p :=
    fun h hh => by
      have hsub : {K : Field | ¬SheetNear a g n (ℓ ^ 2) η h (fieldSlab s t hst K)} ⊆
          {K | ¬FieldShape ℓ K} := fun K hK hc => hK (hh K (hall K hc))
      exact (measure_not_sheetNear_le hμ hν hst a g n (ℓ ^ 2) η h).trans
        (mul_le_mul' le_rfl (measure_mono hsub))
  have hfar : ∀ i, (μ : Measure Field)
      {K | ¬SheetFar (farGain (ℓ ^ 2) η) (H i) (fieldSlab s t hst K)} ≤ p := fun i => by
    rw [measure_not_sheetFar_eq hμ hν hst]
    exact measure_mono fun K hK hc => hK ((hall K hc).1 i).2
  have hmeas : MeasurableSet {S : C(ℝ × ℝ, ℝ) | ¬SheetAll ℓ c H V S} :=
    ((measurable_const.prodMk measurable_id : Measurable fun S : C(ℝ × ℝ, ℝ) => ((), S))
      (measurableSet_sheetAll ℓ c (H := fun _ => H) (V := fun _ => V) measurable_const
        measurable_const)).compl
  rw [Measure.map_apply (measurable_fieldSlab s t hst) hmeas]
  have hsub : fieldSlab s t hst ⁻¹' {S | ¬SheetAll ℓ c H V S} ⊆
      (⋃ i, ({K | ¬SheetNear a g n (ℓ ^ 2) η (H i) (fieldSlab s t hst K)} ∪
        {K | ¬SheetFar (farGain (ℓ ^ 2) η) (H i) (fieldSlab s t hst K)})) ∪
        {K | ¬SheetNear a g n (ℓ ^ 2) η (profileF ℓ c H V) (fieldSlab s t hst K)} := by
    intro K hK
    by_contra hc
    simp only [mem_union, mem_iUnion, mem_ofPred_eq, not_or, not_exists, not_not] at hc
    exact hK ⟨hc.1, hc.2⟩
  calc _ ≤ _ := measure_mono hsub
    _ ≤ _ := measure_union_le _ _
    _ ≤ (∑ _i : Fin k, ((n + 1) * p + p)) + (n + 1) * p := by
        refine add_le_add ((measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun i _ => ?_))
          (hnear _ fun K hK => hK.2)
        exact (measure_union_le _ _).trans
          (add_le_add (hnear _ fun K hK => (hK.1 i).1) (hfar i))
    _ ≤ (∑ _i : Fin k, ((n + 1) * p + p)) + ((n + 1) * p + p) := by
        gcongr; exact le_self_add
    _ = (k + 1) * ((n + 2) * p) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- **Linear modulus at a base point** for a random function with Brownian increments. -/
theorem linear_fail_le {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} {h : Ω → C(ℝ, ℝ)}
    (hm : Measurable h) {m : ℝ}
    (hlaw : ρ.map (fun ω => h ω - ContinuousMap.const ℝ (h ω 0)) =
      (brownianLaw 2 m : Measure C(ℝ, ℝ))) {κ d u : ℝ} (hκ : |m| + d ≤ κ) (hd : 0 < d) (hu : 0 < u)
    (b : ℝ) : ρ {ω | ¬∀ x, |h ω x - h ω b| ≤ u + κ * |x - b|} ≤
      ENNReal.ofReal (4 * Real.exp (-(d * u))) := by
  have hcen : Measurable fun ω => h ω - ContinuousMap.const ℝ (h ω 0) := by
    refine ContinuousMap.measurable_iff_eval.mpr fun z => ?_
    exact ((continuous_eval_const z).measurable.comp hm).sub
      ((continuous_eval_const 0).measurable.comp hm)
  refine le_trans ?_ (brownian_linear_tail m b hd hu)
  rw [← hlaw]
  refine (measure_mono fun ω hω => ?_).trans (Measure.le_map_apply hcen.aemeasurable _)
  simp only [mem_ofPred_eq, not_forall, not_le] at hω
  obtain ⟨x, hx⟩ := hω
  refine ⟨x, ?_⟩
  have e : (h ω - ContinuousMap.const ℝ (h ω 0)) x - (h ω - ContinuousMap.const ℝ (h ω 0)) b =
      h ω x - h ω b := by simp
  rw [e]
  have h1 : |h ω x - h ω b| ≤ |h ω x - h ω b - m * (x - b)| + |m * (x - b)| := by
    have := abs_add_le (h ω x - h ω b - m * (x - b)) (m * (x - b))
    rwa [sub_add_cancel] at this
  rw [abs_mul] at h1
  have h2 := mul_le_mul_of_nonneg_right hκ (abs_nonneg (x - b))
  linarith

end KPZIdentification.DZ.Coupling

end
