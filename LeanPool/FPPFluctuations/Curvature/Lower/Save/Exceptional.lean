/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Lower.Defs.Defs
public import LeanPool.FPPFluctuations.Lattice.PowSave.Exceptional
import LeanPool.FPPFluctuations.Lattice.PowSave.Measurable
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Integrated exceptions at switches (pl:1429–1432, 1446). The large-scale
exception is charged using the length of the lag interval. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace FPPCurvature

open CurvatureVariance FPPLattice

private theorem planarSave_lag_subset (u v : EReal) :
    {c : ℝ | u + 1 < v + (c : EReal) ∧ v + (c : EReal) < u + 2} ⊆
      Ioo (u.toReal - v.toReal + 1) (u.toReal - v.toReal + 2) := by
  intro c hc
  change _ ∧ _ at hc
  induction u using EReal.rec with
  | bot => exact (not_lt_bot (by simpa only [EReal.bot_add] using hc.2)).elim
  | top => exact (not_top_lt (by simpa only [EReal.top_add_of_ne_bot (by decide : (1 : EReal) ≠ ⊥)]
      using hc.1)).elim
  | coe u =>
    induction v using EReal.rec with
    | bot => exact (not_lt_bot (by simpa only [EReal.bot_add] using hc.1)).elim
    | top => exact (not_top_lt (by simpa only [EReal.top_add_of_ne_bot (EReal.coe_ne_bot c)]
        using hc.2)).elim
    | coe v =>
      change ((u : EReal) + ((1 : ℝ) : EReal) < (v : EReal) + (c : EReal)) ∧
        ((v : EReal) + (c : EReal) < (u : EReal) + ((2 : ℝ) : EReal)) at hc
      simp only [← EReal.coe_add, EReal.coe_lt_coe_iff] at hc
      simp only [mem_Ioo, EReal.toReal_coe]
      constructor <;> linarith only [hc.1, hc.2]

/-- Restricting the complement of the direction event to switches costs at most its probability. -/
theorem planarSave_switch_bad_mass (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (n : ℕ) (sep : ℝ) (I J : Finset ℤ) (g₁ g₂ f : ℤ → ℝ)
    (G : Set (Config 1)) (hG : MeasurableSet G) :
    let W := {z : ℝ × Config 1 | PowSwitch n sep z.2 I J g₁ g₂ f z.1 ∧ z.2 ∉ G}
    MeasurableSet W ∧ (volume.prod P) W ≤ P Gᶜ := by
  classical
  intro W
  have hW : MeasurableSet W :=
    (powSave_measurableSet_switch n sep I J g₁ g₂ f).inter (measurable_snd hG.compl)
  refine ⟨hW, ?_⟩
  have hmass : (∫⁻ ω, Gᶜ.indicator (fun _ => (1 : ℝ≥0∞)) ω ∂P) = P Gᶜ := by
    rw [lintegral_indicator_const hG.compl, one_mul]
  rw [Measure.prod_apply_symm hW, ← hmass]
  apply lintegral_mono
  intro ω
  dsimp only
  by_cases h : ω ∈ G
  · rw [indicator_of_notMem (show ω ∉ Gᶜ from not_not_intro h)]
    have he : (Prod.mk · ω) ⁻¹' W = ∅ := by
      ext c
      simp only [W, mem_preimage, mem_ofPred_eq, h, not_true_eq_false, and_false, notMem_empty]
    rw [he, measure_empty]
  · rw [indicator_of_mem (show ω ∈ Gᶜ from h)]
    let u := famMin n ω I g₁ f
    let v := famMin n ω J g₂ f
    have hsubset : (Prod.mk · ω) ⁻¹' W ⊆
        Ioo (u.toReal - v.toReal + 1) (u.toReal - v.toReal + 2) :=
      fun _ hc => planarSave_lag_subset u v ⟨hc.1.1, hc.1.2.1⟩
    refine (measure_mono hsubset).trans_eq ?_
    rw [Real.volume_Ioo, show u.toReal - v.toReal + 2 - (u.toReal - v.toReal + 1) = 1 by ring,
      ENNReal.ofReal_one]

open scoped Classical in
/-- For the local exception the direction event can be taken to be the entire space. -/
theorem planarSave_local_exception (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (μ : PtNorm 1) (n K : ℕ) (A a l H : ℝ) (hH : 1 ≤ H) (C : StripCompetition) :
    let B := powSaveExceptional μ n K A a l H C univ
    MeasurableSet B ∧
    (volume.prod P) B ≤
      (∫⁻ lag : ℝ, ∫⁻ ω, ∑' x : Vertex 1,
        if H < powMoveCharge n 1 x ω ∧ C.IsContact ω lag (powMoveCharge n 1 x ω) x then
          ENNReal.ofReal (powMoveCharge n 1 x ω) else 0 ∂P) +
      (∫⁻ lag : ℝ, ∑' x : Vertex 1,
        P {ω | C.IsContact ω lag H x ∧
          ∃ y ∈ stripCompareBox x 1, ¬ PowRegularFrom μ n y K A a l ω}) := by
  simpa only [powTransferRestrictedMass, compl_univ, mem_empty_iff_false, and_false, ofPred_false,
    measure_empty, tsum_zero, lintegral_zero, add_zero] using
    powSave_exceptional_bound P μ n K A a l H hH C univ MeasurableSet.univ

end FPPCurvature
