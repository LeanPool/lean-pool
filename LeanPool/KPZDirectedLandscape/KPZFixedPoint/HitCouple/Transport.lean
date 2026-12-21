/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-! A normalized product couples the common mass, with a cemetery coordinate for each remainder. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

variable {X : Type*} [MeasurableSpace X]

local notation "E" => Unit ⊕ X
local notation "dagger" => (Sum.inl () : Unit ⊕ X)
local notation "realPart" => range (Sum.inr : X → Unit ⊕ X)

private noncomputable def hitLift (μ : Measure X) : Measure E :=
  if μ univ = 0 then Measure.dirac dagger else (μ univ)⁻¹ • μ.map Sum.inr

private instance hitLift_probability (μ : Measure X) [IsFiniteMeasure μ] :
    IsProbabilityMeasure (hitLift μ) := by
  constructor
  by_cases h : μ univ = 0
  · simp [hitLift, h]
  · simp [hitLift, h, smul_apply, Measure.map_apply_of_aemeasurable
      measurable_inr.aemeasurable MeasurableSet.univ, ENNReal.inv_mul_cancel h (measure_ne_top μ _)]

private theorem hitLift_unscale (μ : Measure X) [IsFiniteMeasure μ] :
    μ univ • hitLift μ = μ.map Sum.inr := by
  by_cases h : μ univ = 0
  · have hm : μ = 0 := Measure.measure_univ_eq_zero.mp h
    simp [hm]
  · rw [hitLift, ite_eq_right h, smul_smul, ENNReal.mul_inv_cancel h (measure_ne_top μ _), one_smul]

private theorem hitLift_ae {μ : Measure X} (hμ : μ univ ≠ 0) {U : Set X}
    (hU : MeasurableSet U) (ha : ∀ᵐ x ∂μ, x ∈ U) :
    ∀ᵐ x ∂hitLift μ, x ∈ Sum.inr '' U := by
  rw [hitLift, ite_eq_right hμ]
  refine Measure.ae_smul_measure ?_ _
  rw [ae_map_iff (p := fun x : E => x ∈ Sum.inr '' U) measurable_inr.aemeasurable
    (by simpa only [ofPred_mem_eq] using hU.inr_image)]
  filter_upwards [ha] with x hx using mem_image_of_mem _ hx

private theorem hitBounded_integral {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    (σ : Measure Y) (τ : Measure Z) [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
    (f : Y × Z → ℝ) (hf : Measurable f)
    {w : ℝ≥0∞} (hw : w ≠ ∞) {b : ℝ}
    (h : w ≠ 0 → ∀ᵐ p ∂σ.prod τ, 0 ≤ f p ∧ f p ≤ b) :
    Integrable f (w • σ.prod τ) ∧ (∫ p, f p ∂(w • σ.prod τ)) ≤ w.toReal * b := by
  by_cases hz : w = 0
  · simp [hz]
  have hb := h hz
  have hi : Integrable f (σ.prod τ) :=
    (integrable_const b).mono' hf.aestronglyMeasurable
      (hb.mono fun _ hp => by simpa only [Real.norm_eq_abs, abs_of_nonneg hp.1] using hp.2)
  refine ⟨(integrable_smul_measure hz hw).2 hi, ?_⟩
  rw [integral_smul_measure, smul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
  calc
    (∫ p, f p ∂σ.prod τ) ≤ ∫ _ : Y × Z, b ∂σ.prod τ :=
      integral_mono_ae hi (integrable_const b) (hb.mono fun _ hp => hp.2)
    _ = b := by
      rw [integral_prod _ (integrable_const b)]
      simp only [integral_const, probReal_univ, one_smul]

private theorem hitLift_map_restrict (μ : Measure X) :
    (μ.map Sum.inr).restrict realPart = μ.map Sum.inr := by
  ext S hS
  rw [Measure.restrict_apply hS,
    Measure.map_apply_of_aemeasurable measurable_inr.aemeasurable (hS.inter
      measurableSet_range_inr),
    Measure.map_apply_of_aemeasurable measurable_inr.aemeasurable hS]
  simp [preimage_inter]

private theorem hitLift_dirac_restrict :
    (Measure.dirac dagger).restrict realPart = 0 := by
  rw [Measure.restrict_eq_zero]
  rw [Measure.dirac_apply' _ measurableSet_range_inr]
  simp

/-- On one cell, the two real marginals are exact. The cost is bounded by the
cost of the paired mass plus the absolute discrepancy times the cemetery cost. -/
theorem hitCouple_transport_cell (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {U V : Set X} (hU : MeasurableSet U) (hV : MeasurableSet V)
    (hμ : ∀ᵐ x ∂μ, x ∈ U) (hν : ∀ᵐ x ∂ν, x ∈ V)
    (f : E × E → ℝ) (hf : Measurable f) (hn : ∀ p, 0 ≤ f p) (e M : ℝ)
    (hm : ∀ x ∈ U, ∀ y ∈ V, f (Sum.inr x, Sum.inr y) ≤ e)
    (hl : ∀ x ∈ U, f (Sum.inr x, dagger) ≤ M)
    (hr : ∀ y ∈ V, f (dagger, Sum.inr y) ≤ M) :
    ∃ κ : Measure (E × E), IsFiniteMeasure κ ∧
      (κ.map Prod.fst).restrict realPart = μ.map Sum.inr ∧
      (κ.map Prod.snd).restrict realPart = ν.map Sum.inr ∧ Integrable f κ ∧
      (∫ p, f p ∂κ) ≤ e * min (μ.real univ) (ν.real univ) +
        M * |μ.real univ - ν.real univ| := by
  let a := μ univ
  let b := ν univ
  let w := min a b
  let L := hitLift μ
  let R := hitLift ν
  let D : Measure E := Measure.dirac dagger
  let P := w • L.prod R
  let Q := (a - w) • L.prod D
  let T := (b - w) • D.prod R
  let κ := P + Q + T
  have ha : a ≠ ∞ := measure_ne_top μ _
  have hb : b ≠ ∞ := measure_ne_top ν _
  have hwa : w ≤ a := min_le_left _ _
  have hwb : w ≤ b := min_le_right _ _
  have hw : w ≠ ∞ := ne_top_of_le_ne_top ha hwa
  have hqa : a - w ≠ ∞ := ne_top_of_le_ne_top ha tsub_le_self
  have htb : b - w ≠ ∞ := ne_top_of_le_ne_top hb tsub_le_self
  let _ : IsProbabilityMeasure L := hitLift_probability μ
  let _ : IsProbabilityMeasure R := hitLift_probability ν
  let _ : IsProbabilityMeasure D := by dsimp [D]; infer_instance
  let _ : IsFiniteMeasure P := Measure.smul_finite _ hw
  let _ : IsFiniteMeasure Q := Measure.smul_finite _ hqa
  let _ : IsFiniteMeasure T := Measure.smul_finite _ htb
  have hD : D.restrict realPart = 0 := hitLift_dirac_restrict
  have hleft : w + (a - w) = a := add_tsub_cancel_of_le hwa
  have hright : w + (b - w) = b := add_tsub_cancel_of_le hwb
  have hprojL : κ.map Prod.fst = a • L + (b - w) • D := by
    simp only [κ, P, Q, T, Measure.map_add _ _ measurable_fst, Measure.map_smul _
      measurable_fst.aemeasurable,
      Measure.map_fst_prod, measure_univ, one_smul, ← add_smul, hleft]
  have hprojR : κ.map Prod.snd = b • R + (a - w) • D := by
    simp only [κ, P, Q, T, Measure.map_add _ _ measurable_snd, Measure.map_smul _
      measurable_snd.aemeasurable,
      Measure.map_snd_prod, measure_univ, one_smul]
    rw [add_right_comm, ← add_smul, hright]
  refine ⟨κ, inferInstance, ?_, ?_, ?_⟩
  · rw [hprojL, Measure.restrict_add, hitLift_unscale, hitLift_map_restrict,
      Measure.restrict_smul, hD, smul_zero, add_zero]
  · rw [hprojR, Measure.restrict_add, hitLift_unscale, hitLift_map_restrict,
      Measure.restrict_smul, hD, smul_zero, add_zero]
  have hsingleton : MeasurableSet ({dagger} : Set E) := by
    simpa only [image_singleton] using
      (measurableSet_singleton ()).inl_image (β := X)
  have hcem : ∀ᵐ z ∂D, z ∈ ({dagger} : Set E) :=
    (mem_ae_dirac_iff hsingleton).2 (mem_singleton _)
  have hU' : MeasurableSet ((Sum.inr : X → E) '' U) := hU.inr_image
  have hV' : MeasurableSet ((Sum.inr : X → E) '' V) := hV.inr_image
  have bounds {σ τ : Measure E} [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
      {S W : Set E} (hS : MeasurableSet S) (hW : MeasurableSet W)
      {c : ℝ≥0∞} (hc : c ≠ ∞) {v : ℝ}
      (hs : c ≠ 0 → ∀ᵐ x ∂σ, x ∈ S) (ht : c ≠ 0 → ∀ᵐ y ∂τ, y ∈ W)
      (hf' : ∀ x ∈ S, ∀ y ∈ W, f (x, y) ≤ v) :
      Integrable f (c • σ.prod τ) ∧ (∫ p, f p ∂(c • σ.prod τ)) ≤ c.toReal * v := by
    apply hitBounded_integral σ τ f hf hc
    intro hz
    have := (Measure.ae_prod_mem_iff_ae_ae_mem (hS.prod hW)).2 <| (hs hz).mono fun _ hx =>
      (ht hz).mono fun _ hy => ⟨hx, hy⟩
    exact this.mono fun p hp => ⟨hn p, hf' _ hp.1 _ hp.2⟩
  have hP := bounds (σ := L) (τ := R) hU' hV' hw
    (fun hz => hitLift_ae (fun h => hz (nonpos_iff_eq_zero.mp (hwa.trans_eq h))) hU hμ)
    (fun hz => hitLift_ae (fun h => hz (nonpos_iff_eq_zero.mp (hwb.trans_eq h))) hV hν)
    (by rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩; exact hm x hx y hy)
  have hQ := bounds (σ := L) (τ := D) hU' hsingleton hqa
    (fun hz => hitLift_ae (μ := μ) (fun h => hz (show a - w = 0 by rw [show a = 0 from h,
      zero_tsub])) hU hμ) (fun _ => hcem)
    (by rintro _ ⟨x, hx, rfl⟩ y hy; rw [mem_singleton_iff.mp hy]; exact hl x hx)
  have hT := bounds (σ := D) (τ := R) hsingleton hV' htb
    (fun _ => hcem) (fun hz => hitLift_ae (μ := ν) (fun h => hz (show b - w = 0 by rw [show b
      = 0 from h, zero_tsub])) hV hν)
    (by rintro x hx _ ⟨y, hy, rfl⟩; rw [mem_singleton_iff.mp hx]; exact hr y hy)
  refine ⟨(hP.1.add_measure hQ.1).add_measure hT.1, ?_⟩
  rw [integral_add_measure (hP.1.add_measure hQ.1) hT.1, integral_add_measure hP.1 hQ.1]
  apply (add_le_add (add_le_add hP.2 hQ.2) hT.2).trans
  change w.toReal * e + (a - w).toReal * M + (b - w).toReal * M ≤
    e * min a.toReal b.toReal + M * |a.toReal - b.toReal|
  rw [ENNReal.toReal_sub_of_le hwa ha, ENNReal.toReal_sub_of_le hwb hb]
  rcases le_total a b with h | h
  · rw [show w = a from min_eq_left h, min_eq_left (ENNReal.toReal_mono hb h),
      abs_of_nonpos (sub_nonpos.mpr (ENNReal.toReal_mono hb h))]
    ring_nf
    exact le_rfl
  · rw [show w = b from min_eq_right h, min_eq_right (ENNReal.toReal_mono ha h),
      abs_of_nonneg (sub_nonneg.mpr (ENNReal.toReal_mono ha h))]
    ring_nf
    exact le_rfl

end KPZDirectedLandscape.KPZFixedPoint
