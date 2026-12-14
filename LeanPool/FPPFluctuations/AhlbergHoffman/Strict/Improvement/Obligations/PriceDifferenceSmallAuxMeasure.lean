/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PriceDifferenceSmallAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WorldLawCoordinatesAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ResamplingVariance
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Helpers for `priceDifference_small`: conditioning off the weights of a finite set of edges

For a finite family of edges `emb i` and a bounded measurable `Φ` on worlds, the total gain `defect
Φ` of replacing
each high weight `> bHi` of the family by an independent low draw has expectation at most `B √(|ι|
(p_H + p_H²/p_L))`.
The proof conditions off the weights of the family: the world is `updWorld x (tau x')` for two
independent worlds
`x, x'` (`mixWorld`), and for fixed `x` the weights are iid, so `resampling_variance_bound` applies.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open AhlbergHoffman.Strict.Improvement.WorldLawIndep
  AhlbergHoffman.Strict.Improvement.WorldLawCoordinatesAux

namespace AhlbergHoffman.Strict.Improvement.PriceDifferenceSmallAux

variable {U : PrivateField} {Λ : Type} {ι : Type} [Fintype ι] [DecidableEq ι] {emb : ι → Edge}

/-- The law of a low draw: `ν` conditioned on `(-∞, ℓ]`. -/
noncomputable def lowLaw (ν : Measure ℝ≥0) (ℓ : ℝ≥0) : Measure ℝ≥0 :=
  (ν (Set.Iic ℓ))⁻¹ • ν.restrict (Set.Iic ℓ)

theorem isProbabilityMeasure_lowLaw (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] {ℓ : ℝ≥0}
    (hL : 0 < ν (Set.Iic ℓ)) : IsProbabilityMeasure (lowLaw ν ℓ) := by
  refine ⟨?_⟩
  simp only [lowLaw, FunLike.coe_smul, Pi.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel hL.ne' (measure_ne_top ν _)

theorem ae_lowLaw_le (ν : Measure ℝ≥0) (ℓ : ℝ≥0) : ∀ᵐ u ∂(lowLaw ν ℓ), u ≤ ℓ := by
  unfold lowLaw
  exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Iic) _

variable (emb) in
/-- The total gain of replacing each high weight of the family by a low draw. -/
noncomputable def defect (ν : Measure ℝ≥0) (bHi ℓ : ℝ≥0) (Φ : World U Λ → ℝ) (w : World U Λ) : ℝ :=
  ∑ i : ι, Set.indicator {w : World U Λ | bHi < w.1 (emb i)}
    (fun w => (∫ u, Φ (setW emb w i u) ∂(lowLaw ν ℓ)) - Φ w) w

/-! ### Measurability -/

omit [Fintype ι] [DecidableEq ι] in
theorem measurable_tau : letI := worldMeasurableSpace U Λ; Measurable (tau emb : World U Λ → ι →
  ℝ≥0) := by
  let := worldMeasurableSpace U Λ
  exact measurable_pi_iff.mpr fun i => (measurable_pi_apply (emb i)).comp measurable_fst

omit [Fintype ι] [DecidableEq ι] in
theorem measurable_updWorld_param (hemb : Function.Injective emb) (x : World U Λ) :
    letI := worldMeasurableSpace U Λ
    Measurable (fun τ : ι → ℝ≥0 => updWorld emb x τ) := by
  let := worldMeasurableSpace U Λ
  refine Measurable.prodMk ?_ measurable_const
  refine measurable_pi_iff.mpr fun e => ?_
  by_cases he : e ∈ Set.range emb
  · obtain ⟨i, rfl⟩ := he
    have : (fun τ : ι → ℝ≥0 => (updWorld emb x τ).1 (emb i)) = fun τ => τ i := by
      funext τ; exact updWorld_emb hemb x τ i
    change Measurable (fun τ : ι → ℝ≥0 => (updWorld emb x τ).1 (emb i))
    rw [this]; exact measurable_pi_apply i
  · have : (fun τ : ι → ℝ≥0 => (updWorld emb x τ).1 e) = fun _ => x.1 e := by
      funext τ; exact updWorld_of_notMem x τ he
    change Measurable (fun τ : ι → ℝ≥0 => (updWorld emb x τ).1 e)
    rw [this]; exact measurable_const

omit [Fintype ι] in
theorem measurable_setW (hemb : Function.Injective emb) (i : ι) :
    letI := worldMeasurableSpace U Λ
    Measurable (fun p : World U Λ × ℝ≥0 => setW emb p.1 i p.2) := by
  let := worldMeasurableSpace U Λ
  refine Measurable.prodMk ?_ (measurable_snd.comp measurable_fst)
  · refine measurable_pi_iff.mpr fun e => ?_
    by_cases he : e ∈ Set.range emb
    · obtain ⟨i', rfl⟩ := he
      by_cases h : i' = i
      · subst h
        have : (fun p : World U Λ × ℝ≥0 => (setW emb p.1 i' p.2).1 (emb i')) = fun p => p.2 := by
          funext p; exact setW_emb_self hemb p.1 i' p.2
        change Measurable (fun p : World U Λ × ℝ≥0 => (setW emb p.1 i' p.2).1 (emb i'))
        rw [this]; exact measurable_snd
      · have : (fun p : World U Λ × ℝ≥0 => (setW emb p.1 i p.2).1 (emb i')) = fun p =>
        p.1.1 (emb i') := by
          funext p; exact setW_emb_ne hemb p.1 h p.2
        change Measurable (fun p : World U Λ × ℝ≥0 => (setW emb p.1 i p.2).1 (emb i'))
        rw [this]; exact (measurable_pi_apply (emb i')).comp (measurable_fst.comp measurable_fst)
    · have : (fun p : World U Λ × ℝ≥0 => (setW emb p.1 i p.2).1 e) = fun p => p.1.1 e := by
        funext p; exact setW_of_notMem p.1 i p.2 he
      change Measurable (fun p : World U Λ × ℝ≥0 => (setW emb p.1 i p.2).1 e)
      rw [this]; exact (measurable_pi_apply e).comp (measurable_fst.comp measurable_fst)


/-! ### The world law and the weights of the family -/

theorem measurePreserving_fst_world (P : Measure Config) [IsProbabilityMeasure P] (U : PrivateField)
    (Λ : Type) :
    letI := worldMeasurableSpace U Λ
    MeasurePreserving Prod.fst (worldLaw P U Λ) P := by
  let := worldMeasurableSpace U Λ
  let := U.sampleMeasurable
  have : ∀ j, IsProbabilityMeasure (U.law j) := U.probability
  unfold worldLaw
  exact measurePreserving_fst

/-- The world law of a set defined through the physical configuration is at most the physical law of
that set.
-/
theorem worldLaw_fst_le (P : Measure Config) [IsProbabilityMeasure P] (U : PrivateField) (Λ : Type)
    (S : Set Config) :
    letI := worldMeasurableSpace U Λ
    worldLaw P U Λ (Prod.fst ⁻¹' S) ≤ P S := by
  let := worldMeasurableSpace U Λ
  have hmp := measurePreserving_fst_world P U Λ
  calc worldLaw P U Λ (Prod.fst ⁻¹' S) ≤ (worldLaw P U Λ).map Prod.fst S :=
        Measure.le_map_apply hmp.measurable.aemeasurable S
    _ = P S := by rw [hmp.map_eq]

omit [DecidableEq ι] in
/-- Under the world law the weights of the family are iid. -/
theorem map_tau (P : Measure Config) [IsProbabilityMeasure P] (F : Measure ℝ≥0)
    (hPF : IsIIDWeights P F) (hemb : Function.Injective emb) :
    letI := worldMeasurableSpace U Λ
    Measure.map (tau emb : World U Λ → ι → ℝ≥0) (worldLaw P U Λ) = Measure.pi (fun _ : ι => F) := by
  let := worldMeasurableSpace U Λ
  have hmp := measurePreserving_fst_world P U Λ
  have h1 : (tau emb : World U Λ → ι → ℝ≥0) = (fun ω : Config => fun i => ω (emb i)) ∘ Prod.fst :=
    rfl
  have hg : Measurable (fun ω : Config => fun i : ι => ω (emb i)) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply (emb i)
  rw [h1, ← Measure.map_map hg hmp.measurable, hmp.map_eq]
  have hind : iIndepFun (fun (i : ι) (ω : Config) => ω (emb i)) P := hPF.1.precomp hemb
  have := (iIndepFun_iff_map_fun_eq_pi_map (fun i => (measurable_pi_apply (emb
    i)).aemeasurable)).mp hind
  rw [this]
  congr 1
  funext i
  exact (hPF.2 (emb i)).map_eq

omit [Fintype ι] [DecidableEq ι] in
/-- Mixing in the weights of the family from the first world is replacing them. -/
theorem mixWorld_eq_updWorld (hemb : Function.Injective emb) (x' x : World U Λ) :
    mixWorld {c : Site U Λ | ∃ i, c = Sum.inl (emb i)} x' x = updWorld emb x (tau emb x') := by
  have hnr : ∀ c : Site U Λ, (∀ e, c ≠ Sum.inl e) → c ∉ {c : Site U Λ | ∃ i, c = Sum.inl (emb i)}
    := by
    rintro c hc ⟨i, hi⟩
    exact hc _ hi
  classical
  refine Prod.ext (funext fun e => ?_) (funext fun ℓ => Prod.ext (funext fun i => ?_) (funext fun e
    => ?_))
  · by_cases he : e ∈ Set.range emb
    · obtain ⟨i, rfl⟩ := he
      have hmem : (Sum.inl (emb i) : Site U Λ) ∈ {c : Site U Λ | ∃ i, c = Sum.inl (emb i)} := ⟨i,
        rfl⟩
      change (if (Sum.inl (emb i) : Site U Λ) ∈ _ then x'.1 (emb i) else x.1 (emb i)) = _
      rw [ite_eq_left hmem, updWorld_emb hemb]
      rfl
    · have hnm : (Sum.inl e : Site U Λ) ∉ {c : Site U Λ | ∃ i, c = Sum.inl (emb i)} := by
        rintro ⟨i, hi⟩
        exact he ⟨i, (Sum.inl_injective hi).symm⟩
      change (if (Sum.inl e : Site U Λ) ∈ _ then x'.1 e else x.1 e) = _
      rw [ite_eq_right hnm, updWorld_of_notMem _ _ he]
  · have := hnr (Sum.inr (ℓ, Sum.inl i)) (fun _ => by simp)
    change (if (Sum.inr (ℓ, Sum.inl i) : Site U Λ) ∈ _ then (x'.2 ℓ).1 i else (x.2 ℓ).1 i) = _
    rw [ite_eq_right this]
    rfl
  · have := hnr (Sum.inr (ℓ, Sum.inr e)) (fun _ => by simp)
    change (if (Sum.inr (ℓ, Sum.inr e) : Site U Λ) ∈ _ then (x'.2 ℓ).2 e else (x.2 ℓ).2 e) = _
    rw [ite_eq_right this]
    rfl

theorem defect_updWorld (hemb : Function.Injective emb) (ν : Measure ℝ≥0) (bHi ℓ : ℝ≥0)
    (Φ : World U Λ → ℝ) (x : World U Λ) (τ : ι → ℝ≥0) :
    defect emb ν bHi ℓ Φ (updWorld emb x τ) =
      ∑ i : ι, Set.indicator {τ : ι → ℝ≥0 | bHi < τ i}
        (fun τ => (∫ u, Φ (updWorld emb x (Function.update τ i u)) ∂(lowLaw ν ℓ)) -
          Φ (updWorld emb x τ)) τ := by
  unfold defect
  refine Finset.sum_congr rfl fun i _ => ?_
  have hset : (updWorld emb x τ ∈ {w : World U Λ | bHi < w.1 (emb i)}) ↔
      τ ∈ {τ : ι → ℝ≥0 | bHi < τ i} := by
    simp only [Set.mem_ofPred_eq, updWorld_emb hemb]
  by_cases h : bHi < τ i
  · have hτ : τ ∈ {τ : ι → ℝ≥0 | bHi < τ i} := h
    rw [Set.indicator_of_mem (hset.mpr hτ), Set.indicator_of_mem hτ]
    simp only [setW_updWorld hemb]
  · have hτ : τ ∉ {τ : ι → ℝ≥0 | bHi < τ i} := h
    rw [Set.indicator_of_notMem (fun hh => hτ (hset.mp hh)), Set.indicator_of_notMem hτ]

theorem integral_lowLaw_mem {ν : Measure ℝ≥0} [IsProbabilityMeasure ν] {ℓ : ℝ≥0} (hL : 0 < ν
  (Set.Iic ℓ))
    {α : Type*} {B : ℝ} (g : α → ℝ≥0 → ℝ) (a : α) (h0 : ∀ u, 0 ≤ g a u) (hB : ∀ u, g a u ≤ B) :
    0 ≤ ∫ u, g a u ∂(lowLaw ν ℓ) ∧ ∫ u, g a u ∂(lowLaw ν ℓ) ≤ B := by
  have := isProbabilityMeasure_lowLaw ν hL
  refine ⟨integral_nonneg h0, ?_⟩
  calc ∫ u, g a u ∂(lowLaw ν ℓ) ≤ ∫ _u, B ∂(lowLaw ν ℓ) :=
        integral_mono_of_nonneg (ae_of_all _ h0) (integrable_const B) (ae_of_all _ hB)
    _ = B := by simp

theorem abs_defect_le {ν : Measure ℝ≥0} [IsProbabilityMeasure ν] {bHi ℓ : ℝ≥0} (hL : 0 < ν (Set.Iic
  ℓ)) {B : ℝ}
    (Φ : World U Λ → ℝ) (hΦ0 : ∀ w, 0 ≤ Φ w) (hΦB : ∀ w, Φ w ≤ B) (w : World U Λ) :
    |defect emb ν bHi ℓ Φ w| ≤ (Fintype.card ι : ℝ) * B := by
  have hB0 : 0 ≤ B := (hΦ0 w).trans (hΦB w)
  unfold defect
  calc |∑ i : ι, Set.indicator {w : World U Λ | bHi < w.1 (emb i)}
        (fun w => (∫ u, Φ (setW emb w i u) ∂(lowLaw ν ℓ)) - Φ w) w|
      ≤ ∑ i : ι, |Set.indicator {w : World U Λ | bHi < w.1 (emb i)}
        (fun w => (∫ u, Φ (setW emb w i u) ∂(lowLaw ν ℓ)) - Φ w) w| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : ι, B := by
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases h : w ∈ {w : World U Λ | bHi < w.1 (emb i)}
        · rw [Set.indicator_of_mem h]
          have := integral_lowLaw_mem hL (fun (w : World U Λ) u => Φ (setW emb w i u)) w
            (fun u => hΦ0 _) (fun u => hΦB _)
          rw [abs_le]
          constructor <;> linarith [this.1, this.2, hΦ0 w, hΦB w]
        · rw [Set.indicator_of_notMem h]; simpa using hB0
    _ = (Fintype.card ι : ℝ) * B := by simp


theorem measurable_defect (hemb : Function.Injective emb) {ν : Measure ℝ≥0} [IsProbabilityMeasure ν]
    {bHi ℓ : ℝ≥0} (hL : 0 < ν (Set.Iic ℓ)) (Φ : World U Λ → ℝ)
    (hΦm : Measurable[worldMeasurableSpace U Λ] Φ) :
    letI := worldMeasurableSpace U Λ
    Measurable (defect emb ν bHi ℓ Φ) := by
  let := worldMeasurableSpace U Λ
  have := isProbabilityMeasure_lowLaw ν hL
  change Measurable (fun w : World U Λ => ∑ i : ι, Set.indicator {w : World U Λ | bHi < w.1 (emb i)}
    (fun w => (∫ u, Φ (setW emb w i u) ∂(lowLaw ν ℓ)) - Φ w) w)
  refine Finset.measurable_sum _ fun i _ => ?_
  refine Measurable.indicator ?_
    (measurableSet_lt measurable_const ((measurable_pi_apply (emb i)).comp measurable_fst))
  have : Measurable (fun w : World U Λ => ∫ u, Φ (setW emb w i u) ∂(lowLaw ν ℓ)) :=
    (StronglyMeasurable.integral_prod_right' (ν := lowLaw ν ℓ)
      (hΦm.comp (measurable_setW hemb i)).stronglyMeasurable).measurable
  exact this.sub hΦm

/-- The gain of resampling the high weights of the family has mean at most `B √(|ι| (p_H +
p_H²/p_L))`.
-/
theorem integral_defect_le (P : Measure Config) [IsProbabilityMeasure P] (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] (hPF : IsIIDWeights P F) (hemb : Function.Injective emb) (bHi ℓ : ℝ≥0)
    (hℓ : ℓ < bHi) (hL : 0 < F (Set.Iic ℓ)) (B : ℝ) (Φ : World U Λ → ℝ)
    (hΦm : Measurable[worldMeasurableSpace U Λ] Φ) (hΦ0 : ∀ w, 0 ≤ Φ w) (hΦB : ∀ w, Φ w ≤ B) :
    letI := worldMeasurableSpace U Λ
    ∫ w, defect emb F bHi ℓ Φ w ∂(worldLaw P U Λ) ≤
      B * Real.sqrt ((Fintype.card ι : ℝ) *
        ((F (Set.Ioi bHi)).toReal + (F (Set.Ioi bHi)).toReal ^ 2 / (F (Set.Iic ℓ)).toReal)) := by
  let := worldMeasurableSpace U Λ
  have : IsProbabilityMeasure (worldLaw P U Λ) := WorldLawIndep.isProbabilityMeasure_worldLaw P U Λ
  have : IsProbabilityMeasure (lowLaw F ℓ) := isProbabilityMeasure_lowLaw F hL
  set Γ : ℝ := B * Real.sqrt ((Fintype.card ι : ℝ) *
        ((F (Set.Ioi bHi)).toReal + (F (Set.Ioi bHi)).toReal ^ 2 / (F (Set.Iic ℓ)).toReal)) with hΓ
  have hne : Nonempty (World U Λ) := by
    by_contra h
    have := measure_univ (μ := worldLaw P U Λ)
    rw [Set.univ_eq_empty_iff.mpr (not_nonempty_iff.mp h)] at this
    simp at this
  have hB0 : 0 ≤ B := by
    obtain ⟨w⟩ := hne
    exact (hΦ0 w).trans (hΦB w)
  set A : Set (Site U Λ) := {c | ∃ i, c = Sum.inl (emb i)} with hA
  have hmp := measurePreserving_mixWorld P F hPF U A
  have hdm : Measurable (defect emb F bHi ℓ Φ) := measurable_defect hemb hL Φ hΦm
  -- step 1: pass to the product of two independent worlds
  have h1 : ∫ w, defect emb F bHi ℓ Φ w ∂(worldLaw P U Λ) =
      ∫ z, defect emb F bHi ℓ Φ (mixWorld A z.1 z.2) ∂((worldLaw P U Λ).prod (worldLaw P U Λ)) := by
    conv_lhs => rw [← hmp.map_eq]
    exact integral_map hmp.aemeasurable hdm.aestronglyMeasurable
  have hint : Integrable (fun z : World U Λ × World U Λ => defect emb F bHi ℓ Φ (mixWorld A z.1
    z.2))
      ((worldLaw P U Λ).prod (worldLaw P U Λ)) :=
    Integrable.of_bound (hdm.comp (measurable_mixWorld A)).aestronglyMeasurable
      ((Fintype.card ι : ℝ) * B) (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs]; exact abs_defect_le hL Φ hΦ0 hΦB _)
  rw [h1, MeasureTheory.integral_prod_symm _ hint]
  -- step 2: for each fixed `x`, the weights of the family are iid
  have key : ∀ x : World U Λ, ∫ x', defect emb F bHi ℓ Φ (mixWorld A x' x) ∂(worldLaw P U Λ) ≤ Γ :=
    by
    intro x
    set fn : (ι → ℝ≥0) → ℝ := fun τ => Φ (updWorld emb x τ) with hfn
    have hfm : Measurable fn := hΦm.comp (measurable_updWorld_param hemb x)
    have hres := resampling_variance_bound (ι := ι) F bHi ℓ hℓ hL B fn hfm (fun τ => hΦ0 _) (fun τ
      => hΦB _)
    set H : (ι → ℝ≥0) → ℝ := fun τ => ∑ i : ι, Set.indicator {τ : ι → ℝ≥0 | bHi < τ i}
      (fun τ => (∫ u, fn (Function.update τ i u) ∂(lowLaw F ℓ)) - fn τ) τ with hH
    have hpt : ∀ x' : World U Λ, defect emb F bHi ℓ Φ (mixWorld A x' x) = H (tau emb x') := by
      intro x'
      rw [mixWorld_eq_updWorld hemb, defect_updWorld hemb]
    have hupd : Measurable (fun p : (ι → ℝ≥0) × ℝ≥0 => (p.1, p.2)) := measurable_id
    -- measurability of the pieces
    have hmu : ∀ i : ι, Measurable (fun p : (ι → ℝ≥0) × ℝ≥0 => Function.update p.1 i p.2) := by
      intro i
      refine measurable_pi_iff.mpr fun k => ?_
      by_cases h : k = i
      · subst h
        have e : (fun p : (ι → ℝ≥0) × ℝ≥0 => Function.update p.1 k p.2 k) = fun p => p.2 := by
          funext p; simp
        rw [e]; exact measurable_snd
      · have e : (fun p : (ι → ℝ≥0) × ℝ≥0 => Function.update p.1 i p.2 k) = fun p => p.1 k := by
          funext p; simp [Function.update_of_ne h]
        rw [e]; exact (measurable_pi_apply k).comp measurable_fst
    have hgm : ∀ i : ι, Measurable (fun τ : ι → ℝ≥0 =>
        (∫ u, fn (Function.update τ i u) ∂(lowLaw F ℓ)) - fn τ) := by
      intro i
      have : Measurable (fun τ : ι → ℝ≥0 => ∫ u, fn (Function.update τ i u) ∂(lowLaw F ℓ)) :=
        (StronglyMeasurable.integral_prod_right' (ν := lowLaw F ℓ)
          (hfm.comp (hmu i)).stronglyMeasurable).measurable
      exact this.sub hfm
    have hgb : ∀ (i : ι) (τ : ι → ℝ≥0), |(∫ u, fn (Function.update τ i u) ∂(lowLaw F ℓ)) - fn τ| ≤
      B := by
      intro i τ
      have := integral_lowLaw_mem hL (fun (τ : ι → ℝ≥0) u => fn (Function.update τ i u)) τ
        (fun u => hΦ0 _) (fun u => hΦB _)
      have h0 := hΦ0 (updWorld emb x τ)
      have h1 := hΦB (updWorld emb x τ)
      rw [abs_le]; constructor <;> linarith [this.1, this.2]
    have hind : ∀ i ∈ (Finset.univ : Finset ι), Integrable (Set.indicator {τ : ι → ℝ≥0 | bHi < τ i}
        (fun τ => (∫ u, fn (Function.update τ i u) ∂(lowLaw F ℓ)) - fn τ)) (Measure.pi fun _ : ι =>
          F) := by
      intro i _
      have hms : MeasurableSet {τ : ι → ℝ≥0 | bHi < τ i} :=
        measurableSet_lt measurable_const (measurable_pi_apply i)
      refine Integrable.of_bound ((hgm i).indicator hms).aestronglyMeasurable B (ae_of_all _ fun τ
        => ?_)
      rw [Real.norm_eq_abs]
      by_cases h : τ ∈ {τ : ι → ℝ≥0 | bHi < τ i}
      · rw [Set.indicator_of_mem h]; exact hgb i τ
      · rw [Set.indicator_of_notMem h]; simpa using hB0
    calc ∫ x', defect emb F bHi ℓ Φ (mixWorld A x' x) ∂(worldLaw P U Λ)
        = ∫ x', H (tau emb x') ∂(worldLaw P U Λ) := by simp only [hpt]
      _ = ∫ τ, H τ ∂(Measure.pi fun _ : ι => F) := by
          rw [← map_tau P F hPF hemb]
          exact (integral_map (measurable_tau).aemeasurable (by
            refine (Finset.measurable_sum _ fun i _ => ?_).aestronglyMeasurable
            exact (hgm i).indicator (measurableSet_lt measurable_const (measurable_pi_apply
              i)))).symm
      _ = ∑ i : ι, ∫ τ, Set.indicator {τ : ι → ℝ≥0 | bHi < τ i}
            (fun τ => (∫ u, fn (Function.update τ i u) ∂(lowLaw F ℓ)) - fn τ) τ ∂(Measure.pi fun _
              : ι => F) :=
          integral_finsetSum _ hind
      _ ≤ Γ := hres
  by_cases hI : Integrable (fun x : World U Λ => ∫ x', defect emb F bHi ℓ Φ (mixWorld A x' x)
    ∂(worldLaw P U Λ))
      (worldLaw P U Λ)
  · calc ∫ x, ∫ x', defect emb F bHi ℓ Φ (mixWorld A x' x) ∂(worldLaw P U Λ) ∂(worldLaw P U Λ)
        ≤ ∫ _x, Γ ∂(worldLaw P U Λ) := integral_mono hI (integrable_const Γ) key
      _ = Γ := by simp
  · rw [integral_undef hI]
    exact mul_nonneg hB0 (Real.sqrt_nonneg _)

end AhlbergHoffman.Strict.Improvement.PriceDifferenceSmallAux
