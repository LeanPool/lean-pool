/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowTransfer
import LeanPool.FPPFluctuations.Lattice.PowTransfer.Measurable
import LeanPool.FPPFluctuations.Lattice.PowRare.Weight
import LeanPool.FPPFluctuations.Lattice.StripCompare.Boxes
import Mathlib.MeasureTheory.Measure.Prod

/-! Splitting the integrated loss into large charges, irregular contacts,
and contacts on the exceptional event (power.tex, lines 381–387). -/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace FPPLattice

open CurvatureVariance

theorem powTransfer_contact_mono (C : StripCompetition) {ω : Config 1}
    {lag s t : ℝ} {x : Vertex 1} (hst : s ≤ t) (h : C.IsContact ω lag s x) :
    C.IsContact ω lag t x := by
  obtain ⟨hb, ⟨u, hu, h₁⟩, ⟨v, hv, h₂⟩⟩ := h
  exact ⟨hb.trans (add_le_add le_rfl (EReal.coe_le_coe_iff.mpr hst)),
    ⟨u, hu.trans (ENNReal.ofReal_le_ofReal hst), h₁⟩,
    ⟨v, hv.trans (ENNReal.ofReal_le_ofReal hst), h₂⟩⟩

/-- Integrated expected contact count on the site-dependent event `B x`. -/
@[expose] noncomputable def powTransferRestrictedMass (P : Measure (Config 1))
    (C : StripCompetition) (h : ℝ) (B : Vertex 1 → Set (Config 1)) : ℝ≥0∞ :=
  ∫⁻ lag : ℝ, ∑' x : Vertex 1, P {ω | C.IsContact ω lag h x ∧ ω ∈ B x}

private noncomputable def powTransferCount (C : StripCompetition) (h : ℝ)
    (B : Vertex 1 → Set (Config 1)) (z : ℝ × Config 1) : ℝ≥0∞ :=
  ∑' x : Vertex 1, @ite ℝ≥0∞ (C.IsContact z.2 z.1 h x ∧ z.2 ∈ B x) (Classical.propDecidable _) 1 0

private theorem powTransfer_product_contactMass (P : Measure (Config 1)) [SFinite P]
    (C : StripCompetition) (H : ℝ) (B : Vertex 1 → Set (Config 1))
    (hB : ∀ x, MeasurableSet (B x)) :
    Measurable (powTransferCount C H B) ∧
      (∫⁻ z, powTransferCount C H B z ∂volume.prod P) = powTransferRestrictedMass P C H B := by
  classical
  unfold powTransferCount
  let E (x : Vertex 1) : Set (ℝ × Config 1) := {z | C.IsContact z.2 z.1 H x ∧ z.2 ∈ B x}
  have hm (x : Vertex 1) : MeasurableSet (E x) :=
    (powTransfer_measurableSet_contact C _ measurable_const x).inter (measurable_snd (hB x))
  have hN : Measurable (fun z : ℝ × Config 1 =>
      ∑' x : Vertex 1, (E x).indicator (fun _ => (1 : ℝ≥0∞)) z) :=
    Measurable.tsum fun x => measurable_const.indicator (hm x)
  rw [show (fun z : ℝ × Config 1 => ∑' x : Vertex 1,
      @ite ℝ≥0∞ (C.IsContact z.2 z.1 H x ∧ z.2 ∈ B x) (Classical.propDecidable _) 1 0) =
      (fun z => ∑' x : Vertex 1, (E x).indicator (fun _ => 1) z) by
    funext z
    exact tsum_congr fun x => by
      by_cases hz : C.IsContact z.2 z.1 H x ∧ z.2 ∈ B x <;> simp [E, hz]]
  refine ⟨hN, ?_⟩
  rw [lintegral_prod _ hN.aemeasurable]
  refine lintegral_congr fun lag => ?_
  let D (x : Vertex 1) : Set (Config 1) := {ω | C.IsContact ω lag H x ∧ ω ∈ B x}
  have hD (x : Vertex 1) : MeasurableSet (D x) := measurable_prodMk_left (hm x)
  change (∫⁻ ω, ∑' x : Vertex 1, (D x).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂P) = _
  rw [lintegral_tsum (fun x => (measurable_const.indicator (hD x)).aemeasurable)]
  exact tsum_congr fun x => (lintegral_indicator_const (hD x) 1).trans (one_mul _)

theorem powTransfer_restrictedMass_eq (P : Measure (Config 1)) [SFinite P]
    (C : StripCompetition) (H : ℝ) (E : Set (Config 1)) (_hE : MeasurableSet E) :
    powTransferRestrictedMass P C H (fun _ => E) =
      ∫⁻ ω in E, ∑' x : Vertex 1, volume {lag : ℝ | C.IsContact ω lag H x} ∂P := by
  classical
  have heq : powTransferRestrictedMass P C H (fun _ => E) = C.contactMass (P.restrict E) H := by
    refine lintegral_congr fun lag => tsum_congr fun x => ?_
    have hc : MeasurableSet {ω | C.IsContact ω lag H x} :=
      measurable_prodMk_left (powTransfer_measurableSet_contact C _ measurable_const x)
    exact (Measure.restrict_apply hc).symm
  rw [heq]
  obtain ⟨hm, hi⟩ := powTransfer_product_contactMass (P.restrict E) C H (fun _ => univ)
    (fun _ => MeasurableSet.univ)
  have he : powTransferRestrictedMass (P.restrict E) C H (fun _ => univ) =
      C.contactMass (P.restrict E) H := by
    simp only [powTransferRestrictedMass, mem_univ, and_true, StripCompetition.contactMass]
  rw [← he, ← hi, lintegral_prod_symm _ hm.aemeasurable]
  refine lintegral_congr fun ω => ?_
  have hc (x : Vertex 1) : MeasurableSet {lag : ℝ | C.IsContact ω lag H x} :=
    measurable_prodMk_right (powTransfer_measurableSet_contact C _ measurable_const x)
  calc
    _ = ∫⁻ lag : ℝ, ∑' x : Vertex 1, {t : ℝ | C.IsContact ω t H x}.indicator (fun _ => 1) lag := by
      refine lintegral_congr fun lag => ?_
      unfold powTransferCount
      refine tsum_congr fun x => ?_
      by_cases h : C.IsContact ω lag H x <;> simp [h]
    _ = _ := by
      rw [lintegral_tsum (fun x => (measurable_const.indicator (hc x)).aemeasurable)]
      exact tsum_congr fun x => (lintegral_indicator_const (hc x) 1).trans (one_mul _)

private theorem powTransfer_measurable_large (n m : ℕ) (C : StripCompetition) (H : ℝ) :
    open scoped Classical in
    Measurable (fun z : ℝ × Config 1 => ∑' x : Vertex 1,
      if H < powMoveCharge n m x z.2 ∧ C.IsContact z.2 z.1 (powMoveCharge n m x z.2) x then
        ENNReal.ofReal (powMoveCharge n m x z.2) else 0) := by
  classical
  refine Measurable.tsum fun x => ?_
  have hw : Measurable (fun z : ℝ × Config 1 => powMoveCharge n m x z.2) :=
    (powRare_measurable_moveCharge n m x).comp measurable_snd
  exact hw.ennreal_ofReal.ite
    ((measurableSet_lt measurable_const hw).inter (powTransfer_measurableSet_contact C _ hw x))
    measurable_const

private theorem powTransfer_lossCharge_split
    (μ : PtNorm 1) (n m K : ℕ) (A a : ℝ)
    (I J : Finset ℤ) (g₁ g₂ f : ℤ → ℝ) (G : Set (Config 1))
    (H W : ℝ) (hHW : H ≤ W) (z : ℝ × Config 1) :
    let C := powCompetition n I J g₁ g₂ f
    let B₀ (x : Vertex 1) : Set (Config 1) :=
      {ω | ∃ y ∈ stripCompareBox x 1, ¬ PowRegularFrom μ n y K A a ((m : ℝ) / 100) ω}
    open scoped Classical in
    let X (z : ℝ × Config 1) := ∑' x : Vertex 1,
      if H < powMoveCharge n m x z.2 ∧ C.IsContact z.2 z.1 (powMoveCharge n m x z.2) x then
        ENNReal.ofReal (powMoveCharge n m x z.2) else 0
    let Y := powTransferCount C W B₀
    let Z := powTransferCount C W (fun _ => Gᶜ)
    powLossCharge μ n m K A a I J g₁ g₂ f G z.1 z.2 ≤
      4 * X z + 2 * ENNReal.ofReal H * (Y z + Z z) := by
  classical
  intro C B₀ X Y Z
  let h (x : Vertex 1) := powMoveCharge n m x z.2
  have hpt (x : Vertex 1) :
      (if C.IsContact z.2 z.1 (h x) x then ENNReal.ofReal (h x) *
        ((if PowRegularFrom μ n x K A a ((m : ℝ) / 100) z.2 then 0 else 1) +
          (if z.2 ∈ G then 0 else 1)) else 0 : ℝ≥0∞) ≤
      2 * (if H < h x ∧ C.IsContact z.2 z.1 (h x) x then ENNReal.ofReal (h x) else 0) +
      ENNReal.ofReal H * ((@ite ℝ≥0∞ (C.IsContact z.2 z.1 W x ∧
        z.2 ∈ B₀ x) (Classical.propDecidable _) 1 0) +
        (@ite ℝ≥0∞ (C.IsContact z.2 z.1 W x ∧ z.2 ∈ Gᶜ) (Classical.propDecidable _) 1 0)) := by
    by_cases hc : C.IsContact z.2 z.1 (h x) x
    · rw [ite_eq_left hc]
      by_cases hl : H < h x
      · have hb : H < h x ∧ C.IsContact z.2 z.1 (h x) x := ⟨hl, hc⟩
        rw [ite_eq_left hb]
        refine le_trans ?_ (le_self_add (a := 2 * ENNReal.ofReal (h x)))
        rw [mul_comm 2]
        exact mul_le_mul_right (by split_ifs <;> norm_num) _
      · have hw := powTransfer_contact_mono C ((le_of_not_gt hl).trans hHW) hc
        have hr : ¬ PowRegularFrom μ n x K A a ((m : ℝ) / 100) z.2 → z.2 ∈ B₀ x :=
          fun hx => ⟨x, stripCompare_mem_box (by simp), hx⟩
        rw [ite_eq_right (not_and_of_not_left _ hl), mul_zero, zero_add]
        apply mul_le_mul' (ENNReal.ofReal_le_ofReal (le_of_not_gt hl))
        apply add_le_add
        · split_ifs with ha hb hb
          · exact zero_le
          · exact zero_le
          · exact le_rfl
          · exact (hb ⟨hw, hr ha⟩).elim
        · by_cases hg : z.2 ∈ G
          · simp only [hg, ite_true, zero_le]
          · have hb : C.IsContact z.2 z.1 W x ∧ z.2 ∈ Gᶜ := ⟨hw, hg⟩
            rw [ite_eq_right hg, ite_eq_left hb]
    · rw [ite_eq_right hc]
      exact zero_le
  refine mul_le_mul_right (tsum_le_tsum hpt) _ |>.trans_eq ?_
  simp only [tsum_add, ENNReal.tsum_mul_left, X, Y, Z, powTransferCount, h, mul_add,
    mul_assoc]
  rw [← mul_assoc (2 : ℝ≥0∞) 2, show (2 : ℝ≥0∞) * 2 = 4 from by norm_num]

private theorem powTransfer_integrate_split (P : Measure (Config 1)) [SFinite P]
    (L X Y Z : ℝ × Config 1 → ℝ≥0∞) (hL : Measurable L) (hX : Measurable X)
    (hY : Measurable Y) (hZ : Measurable Z) (H B D E : ℝ≥0∞)
    (hp : ∀ z, L z ≤ 4 * X z + H * (Y z + Z z))
    (hXi : (∫⁻ z, X z ∂volume.prod P) ≤ B)
    (hYi : (∫⁻ z, Y z ∂volume.prod P) ≤ D)
    (hZi : (∫⁻ z, Z z ∂volume.prod P) ≤ E) :
    (∫⁻ lag : ℝ, ∫⁻ ω, L (lag, ω) ∂P) ≤ 4 * B + H * (D + E) := by
  rw [← lintegral_prod _ hL.aemeasurable]
  refine (lintegral_mono hp).trans ?_
  have h4X : Measurable (fun z => 4 * X z) := measurable_const.mul hX
  have hYZ : Measurable (fun z => Y z + Z z) := hY.add hZ
  calc
    _ = (∫⁻ z, 4 * X z ∂volume.prod P) +
        (∫⁻ z, H * (Y z + Z z) ∂volume.prod P) := lintegral_add_left h4X _
    _ = 4 * (∫⁻ z, X z ∂volume.prod P) +
        H * ((∫⁻ z, Y z ∂volume.prod P) + (∫⁻ z, Z z ∂volume.prod P)) := by
      rw [lintegral_const_mul 4 hX, lintegral_const_mul H hYZ, lintegral_add_left hY]
    _ ≤ _ := add_le_add (mul_le_mul_right hXi _) (mul_le_mul_right (add_le_add hYi hZi) _)

theorem powTransfer_lintegral_lossCharge_le
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (μ : PtNorm 1) (n m K : ℕ) (A a : ℝ)
    (I J : Finset ℤ) (g₁ g₂ f : ℤ → ℝ) (G : Set (Config 1)) (hG : MeasurableSet G)
    (H W B D : ℝ) (hHW : H ≤ W)
    (hlarge : open scoped Classical in (∫⁻ lag : ℝ, ∫⁻ ω, ∑' x : Vertex 1,
      if H < powMoveCharge n m x ω ∧
        (powCompetition n I J g₁ g₂ f).IsContact ω lag (powMoveCharge n m x ω) x then
        ENNReal.ofReal (powMoveCharge n m x ω) else 0 ∂P) ≤ ENNReal.ofReal B)
    (hbad : (∫⁻ lag : ℝ, ∑' x : Vertex 1, P {ω |
      (powCompetition n I J g₁ g₂ f).IsContact ω lag W x ∧
      ∃ y ∈ stripCompareBox x 1, ¬ PowRegularFrom μ n y K A a ((m : ℝ) / 100) ω}) ≤
      ENNReal.ofReal D) :
    (∫⁻ lag : ℝ, ∫⁻ ω, powLossCharge μ n m K A a I J g₁ g₂ f G lag ω ∂P) ≤
      4 * ENNReal.ofReal B + 2 * ENNReal.ofReal H *
        (ENNReal.ofReal D + powTransferRestrictedMass P (powCompetition n I J g₁ g₂ f) W
          (fun _ => Gᶜ)) := by
  classical
  let C := powCompetition n I J g₁ g₂ f
  let B₀ (x : Vertex 1) : Set (Config 1) :=
    {ω | ∃ y ∈ stripCompareBox x 1, ¬ PowRegularFrom μ n y K A a ((m : ℝ) / 100) ω}
  have hB (x : Vertex 1) : MeasurableSet (B₀ x) := by
    rw [show B₀ x = ⋃ y : Vertex 1, ⋃ _ : y ∈ stripCompareBox x 1,
      {ω | ¬ PowRegularFrom μ n y K A a ((m : ℝ) / 100) ω} by
      ext ω
      simp only [B₀, mem_iUnion, mem_ofPred_eq, exists_prop]]
    exact MeasurableSet.iUnion fun y => MeasurableSet.iUnion fun _ =>
        (powTransfer_measurableSet_regular μ n y K A a ((m : ℝ) / 100)).compl
  let X (z : ℝ × Config 1) := ∑' x : Vertex 1,
    if H < powMoveCharge n m x z.2 ∧ C.IsContact z.2 z.1 (powMoveCharge n m x z.2) x then
      ENNReal.ofReal (powMoveCharge n m x z.2) else 0
  let Y := powTransferCount C W B₀
  let Z := powTransferCount C W (fun _ => Gᶜ)
  have hX : Measurable X := powTransfer_measurable_large n m C H
  obtain ⟨hY, hYi⟩ := powTransfer_product_contactMass P C W B₀ hB
  obtain ⟨hZ, hZi⟩ := powTransfer_product_contactMass P C W (fun _ => Gᶜ) (fun _ => hG.compl)
  have hYle : (∫⁻ z, Y z ∂volume.prod P) ≤ ENNReal.ofReal D := hYi.le.trans hbad
  have hXle : (∫⁻ z, X z ∂volume.prod P) ≤ ENNReal.ofReal B := by
    rw [lintegral_prod _ hX.aemeasurable]
    exact hlarge
  let L : ℝ × Config 1 → ℝ≥0∞ := fun z => powLossCharge μ n m K A a I J g₁ g₂ f G z.1 z.2
  have hp : ∀ z, L z ≤ 4 * X z + (2 * ENNReal.ofReal H) * (Y z + Z z) :=
    powTransfer_lossCharge_split μ n m K A a I J g₁ g₂ f G H W hHW
  have hm : Measurable L := powTransfer_measurable_lossCharge μ n m K A a I J g₁ g₂ f G hG
  have hex : (∫⁻ z, Z z ∂volume.prod P) ≤ powTransferRestrictedMass P C W (fun _ => Gᶜ) := hZi.le
  change _ ≤ 4 * ENNReal.ofReal B + 2 * ENNReal.ofReal H *
    (ENNReal.ofReal D + powTransferRestrictedMass P C W (fun _ => Gᶜ))
  exact powTransfer_integrate_split P L X Y Z hm hX hY hZ (2 * ENNReal.ofReal H)
    (ENNReal.ofReal B) (ENNReal.ofReal D) (powTransferRestrictedMass P C W (fun _ => Gᶜ))
    hp hXle hYle hex

end FPPLattice
