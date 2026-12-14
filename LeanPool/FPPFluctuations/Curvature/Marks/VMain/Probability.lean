/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Marks.Defs.Boxes
public import Mathlib.MeasureTheory.Measure.Prod
import LeanPool.FPPFluctuations.Curvature.Marks.Glue.LocalChange
import LeanPool.FPPFluctuations.Curvature.Found.Change.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! Marginal estimates for the simultaneous success event and the passing test (pl:4499–4501). -/

public section

namespace FPPCurvature

open MeasureTheory Set
open scoped ENNReal NNReal BigOperators

/-- The probability of a finite union of failures is bounded by the sum of their bounds. -/
theorem vmain_measure_forall_compl_le {X ι : Type*} [MeasurableSpace X] (P : Measure X)
    (I : Finset ι) (G : ι → Set X) (β : ℝ≥0∞) (hb : ∀ i ∈ I, P (G i)ᶜ ≤ β) :
    P {x | ∀ i ∈ I, x ∈ G i}ᶜ ≤ I.card * β := by
  classical
  have he : {x | ∀ i ∈ I, x ∈ G i}ᶜ = ⋃ i ∈ I, (G i)ᶜ := by
    ext x
    simp only [mem_compl_iff, mem_ofPred_eq, mem_iUnion, not_forall, exists_prop]
  rw [he]
  refine (measure_biUnion_finset_le I _).trans ?_
  calc
    _ ≤ ∑ _ ∈ I, β := Finset.sum_le_sum hb
    _ = _ := by simp

/-- Allocating a fixed stream per candidate preserves its individual law. -/
theorem vmain_freshSlice_preserving {ι : Type*} [Encodable ι] (i : ι) :
    MeasurePreserving (freshSlice (Encodable.encode i)) freshLaw freshLaw := by
  let I : Finset ι := {i}
  let j : I := ⟨i, Finset.mem_singleton_self i⟩
  exact (measurePreserving_eval (fun _ : I => freshLaw) j).comp
    (measurePreserving_freshSlice_pi I)

/-- Failure after one candidate change, using its conditioned law and density bound. -/
theorem vmain_candidate_failure {X : Type*} [MeasurableSpace X] (P : Measure X)
    {Z : (X × Fresh) → X} (hZ : Measurable Z)
    {G B : Set X} (hG : MeasurableSet G) (hB : MeasurableSet B)
    (hlaw : (P.prod freshLaw).map Z = (P G)⁻¹ • P.restrict G)
    (hdom : (P.prod freshLaw).map Z ≤ (P G)⁻¹ • P) :
    P.prod freshLaw (Z ⁻¹' (G ∩ B))ᶜ ≤ (P G)⁻¹ * P Bᶜ := by
  have hgzero : P.prod freshLaw (Z ⁻¹' Gᶜ) = 0 := by
    rw [← Measure.map_apply hZ hG.compl, hlaw, smul_apply, smul_eq_mul,
      Measure.restrict_apply hG.compl, compl_inter_self, measure_empty, mul_zero]
  have hb : P.prod freshLaw (Z ⁻¹' Bᶜ) ≤ (P G)⁻¹ * P Bᶜ := by
    rw [← Measure.map_apply hZ hB.compl]
    exact hdom Bᶜ
  rw [← preimage_compl, compl_inter, preimage_union]
  exact (measure_union_le _ _).trans (by rw [hgzero, zero_add]; exact hb)

/-- A bad conditional success probability costs at most twice the joint failure probability. -/
theorem vmain_measure_low_section_le {X : Type*} [MeasurableSpace X] (P : Measure X)
    {E : Set (X × Fresh)} (hE : MeasurableSet E) :
    P {x | ¬ (1 / 2 : ℝ≥0∞) ≤ freshLaw {u | (x, u) ∈ E}} ≤
      2 * P.prod freshLaw Eᶜ := by
  let φ (x : X) := freshLaw (Prod.mk x ⁻¹' Eᶜ)
  have hφ : Measurable φ := measurable_measure_prodMk_left hE.compl
  have hs : {x | ¬ (1 / 2 : ℝ≥0∞) ≤ freshLaw {u | (x, u) ∈ E}} ⊆ {x | 1 / 2 ≤ φ x} := by
    intro x hx
    have hg : MeasurableSet (Prod.mk x ⁻¹' E) := measurable_prodMk_left hE
    have he : freshLaw (Prod.mk x ⁻¹' E) + φ x = 1 := by
      dsimp only [φ]
      rw [preimage_compl, measure_add_measure_compl hg, measure_univ]
    have hhalf : (1 / 2 : ℝ≥0∞) + 1 / 2 = 1 := ENNReal.add_halves 1
    change ¬ (1 / 2 : ℝ≥0∞) ≤ freshLaw (Prod.mk x ⁻¹' E) at hx
    change (1 / 2 : ℝ≥0∞) ≤ φ x
    contrapose! hx
    exact le_of_not_gt fun hh => by
      have hlt := ENNReal.add_lt_add hh hx
      rw [he, hhalf] at hlt
      exact (lt_irrefl _ hlt)
  have hm := mul_meas_ge_le_lintegral (μ := P) hφ (1 / 2)
  change (1 / 2 : ℝ≥0∞) * P {x | 1 / 2 ≤ φ x} ≤
    ∫⁻ x, freshLaw (Prod.mk x ⁻¹' Eᶜ) ∂P at hm
  rw [← Measure.prod_apply hE.compl] at hm
  have hmul := mul_le_mul' (le_refl (2 : ℝ≥0∞)) hm
  rw [← mul_assoc, show (2 : ℝ≥0∞) * (1 / 2) = 1 by
    rw [one_div, ENNReal.mul_inv_cancel (by norm_num) ENNReal.ofNat_ne_top], one_mul] at hmul
  exact (measure_mono hs).trans hmul

/-- The joint passing test uses only the marginal laws. -/
theorem vmain_pass_failure {X : Type*} [MeasurableSpace X] (P : Measure X)
    {m : ℕ} (Pm : Measure (Fin m → X)) [IsProbabilityMeasure Pm]
    (hmarg : ∀ κ, Pm.map (fun x => x κ) = P)
    {Old : Set X} {Good : Set (X × Fresh)} (hOld : MeasurableSet Old) (hGood : MeasurableSet Good)
    {τ β : ℝ≥0∞} (hτ : P Oldᶜ ≤ τ) (hβ : P.prod freshLaw Goodᶜ ≤ β) :
    let E : Set ((Fin m → X) × Fresh) := {q | ∀ κ, (q.1 κ, q.2) ∈ Good}
    let Pass : Set (Fin m → X) :=
      {x | (∀ κ, x κ ∈ Old) ∧ (1 / 2 : ℝ≥0∞) ≤ freshLaw {u | (x, u) ∈ E}}
    MeasurableSet E ∧ MeasurableSet Pass ∧ Pm Passᶜ ≤ (m : ℝ≥0∞) * τ + 2 * ((m : ℝ≥0∞) * β) := by
  classical
  let E : Set ((Fin m → X) × Fresh) := {q | ∀ κ, (q.1 κ, q.2) ∈ Good}
  let AllOld : Set (Fin m → X) := {x | ∀ κ, x κ ∈ Old}
  let Low : Set (Fin m → X) := {x | (1 / 2 : ℝ≥0∞) ≤ freshLaw {u | (x, u) ∈ E}}
  let p (κ : Fin m) (q : (Fin m → X) × Fresh) := (q.1 κ, q.2)
  have hp (κ : Fin m) : MeasurePreserving (p κ) (Pm.prod freshLaw) (P.prod freshLaw) :=
    (show MeasurePreserving (fun x => x κ) Pm P from ⟨measurable_pi_apply κ, hmarg κ⟩).prod
      (MeasurePreserving.id freshLaw)
  have hE : MeasurableSet E := by
    rw [show E = ⋂ κ : Fin m, p κ ⁻¹' Good by ext q; simp only [E, mem_ofPred_eq, mem_iInter,
      mem_preimage, p]]
    exact MeasurableSet.iInter fun κ => (hp κ).measurable hGood
  have hA : MeasurableSet AllOld := by
    rw [show AllOld = ⋂ κ : Fin m, (fun x : Fin m → X => x κ) ⁻¹' Old by
      ext q
      simp only [AllOld, mem_ofPred_eq, mem_iInter, mem_preimage]]
    exact MeasurableSet.iInter fun κ => measurable_pi_apply κ hOld
  have hL : MeasurableSet Low := measurableSet_le measurable_const (measurable_measure_prodMk_left
    hE)
  have hAF : Pm AllOldᶜ ≤ (m : ℝ≥0∞) * τ := by
    simpa only [AllOld, mem_preimage, Finset.mem_univ, true_implies, Finset.card_univ,
      Fintype.card_fin] using
      vmain_measure_forall_compl_le Pm (Finset.univ : Finset (Fin m))
        (fun κ => (fun x : Fin m → X => x κ) ⁻¹' Old) τ (fun κ _ => by
          rw [← preimage_compl, ← Measure.map_apply (measurable_pi_apply κ) hOld.compl, hmarg κ]
          exact hτ)
  have hEF : Pm.prod freshLaw Eᶜ ≤ (m : ℝ≥0∞) * β := by
    simpa only [E, p, mem_preimage, Finset.mem_univ, true_implies, Finset.card_univ,
      Fintype.card_fin] using
      vmain_measure_forall_compl_le (Pm.prod freshLaw) (Finset.univ : Finset (Fin m))
        (fun κ => p κ ⁻¹' Good) β (fun κ _ => by
          rw [← preimage_compl, (hp κ).measure_preimage hGood.compl.nullMeasurableSet]
          exact hβ)
  change MeasurableSet E ∧ MeasurableSet (AllOld ∩ Low) ∧ _
  refine ⟨hE, hA.inter hL, ?_⟩
  change Pm (AllOld ∩ Low)ᶜ ≤ _
  rw [compl_inter]
  exact (measure_union_le _ _).trans (add_le_add hAF
    ((vmain_measure_low_section_le Pm hE).trans (mul_le_mul' le_rfl hEF)))

end FPPCurvature
