/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Layer cake for a supremum of products with a deterministic admissibility condition. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace FPPCurvature

/-- Positive layer-cake levels strictly below an extended nonnegative value. -/
@[expose] def posLemSlice (a : ℝ≥0∞) : Set ℝ := {u | 0 < u ∧ ENNReal.ofReal u < a}

private theorem posLem_slice_measurable (a : ℝ≥0∞) : MeasurableSet (posLemSlice a) :=
  measurableSet_Ioi.inter (measurableSet_lt ENNReal.measurable_ofReal measurable_const)

private theorem posLem_volume_slice (a : ℝ≥0∞) : volume (posLemSlice a) = a := by
  by_cases ht : a = ⊤
  · subst a
    have heq : posLemSlice ⊤ = Ioi 0 := by
      ext u
      simp only [posLemSlice, ENNReal.ofReal_lt_top, and_true, mem_ofPred_eq, mem_Ioi]
    rw [heq, Real.volume_Ioi]
  rw [← ENNReal.ofReal_toReal ht]
  have heq : posLemSlice (ENNReal.ofReal a.toReal) = Ioo 0 a.toReal := by
    ext u
    constructor
    · rintro ⟨hu, h⟩
      exact ⟨hu, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hu.le).1 h⟩
    · rintro ⟨hu, h⟩
      exact ⟨hu, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hu.le).2 h⟩
  rw [heq, Real.volume_Ioo, sub_zero]

private theorem posLem_lintegral_pi_prod {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [SigmaFinite ν] {n : ℕ} (f : Fin n → α → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : Fin n → α, ∏ i, f i (x i) ∂Measure.pi (fun _ => ν) =
      ∏ i, ∫⁻ z, f i z ∂ν := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [(measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν) 0).symm.lintegral_map_equiv
      (fun x => ∏ i, f i (x i)) (MeasurableEquiv.piFinSuccAbove (fun _ => α) 0).symm]
    simp only [Fin.prod_univ_succ]
    let k (x : Fin n → α) := ∏ i, f i.succ (x i)
    have hk : Measurable k :=
      Finset.measurable_prod Finset.univ fun i _ => (hf i.succ).comp (measurable_pi_apply i)
    change (∫⁻ z : α × (Fin n → α), f 0 z.1 * k z.2
        ∂ν.prod (Measure.pi fun _ => ν)) = _
    rw [lintegral_prod_mul (hf 0).aemeasurable hk.aemeasurable]
    rw [show (∫⁻ x, k x ∂Measure.pi (fun _ => ν)) = _ from
      ih (fun i => f i.succ) fun i => hf i.succ]

private theorem posLem_lintegral_slice {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [SigmaFinite P] (g : Ω → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ u : ℝ, P {ω | u ∈ posLemSlice (g ω)} = ∫⁻ ω, g ω ∂P := by
  classical
  let S : Set (Ω × ℝ) := {z | z.2 ∈ posLemSlice (g z.1)}
  have hS : MeasurableSet S := (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd) (hg.comp measurable_fst))
  let I := S.indicator (fun _ => (1 : ℝ≥0∞))
  have hI : Measurable I := measurable_const.indicator hS
  have h₁ u : ∫⁻ ω, I (ω, u) ∂P = P {ω | u ∈ posLemSlice (g ω)} := by
    have hs : MeasurableSet {ω | u ∈ posLemSlice (g ω)} :=
      hS.preimage (measurable_id.prodMk measurable_const)
    exact lintegral_indicator_one hs
  have h₂ ω : ∫⁻ u, I (ω, u) = g ω := by
    exact (lintegral_indicator_one (posLem_slice_measurable (g ω))).trans (posLem_volume_slice _)
  simp_rw [← h₁, ← h₂]
  exact (lintegral_lintegral_swap (f := fun ω u => I (ω, u)) hI.aemeasurable).symm

/-- Coordinatewise layer cake converts a disjoint level-set bound to an integral bound. -/
theorem posLem_lintegral_iSup_prod {Ω τ : Type*} [MeasurableSpace Ω] [Countable τ]
    (P : Measure Ω) [SigmaFinite P] {q : ℕ} (R : Set (Fin q → τ))
    (f : Fin q → τ → Ω → ℝ≥0∞) (hf : ∀ i p, Measurable (f i p))
    (g : Fin q → Ω → ℝ≥0∞) (hg : ∀ i, Measurable (g i))
    (hlevel : ∀ u : Fin q → ℝ,
      P {ω | ∃ p ∈ R, ∀ i, u i ∈ posLemSlice (f i (p i) ω)} ≤
        ∏ i, P {ω | u i ∈ posLemSlice (g i ω)}) :
    (∫⁻ ω, ⨆ p, ⨆ (_ : p ∈ R), ∏ i, f i (p i) ω ∂P) ≤
      ∏ i, ∫⁻ ω, g i ω ∂P := by
  classical
  let ν := Measure.pi fun _ : Fin q => (volume : Measure ℝ)
  let S : Set (Ω × (Fin q → ℝ)) :=
    {z | ∃ p ∈ R, ∀ i, z.2 i ∈ posLemSlice (f i (p i) z.1)}
  have hm (p : Fin q → τ) (i : Fin q) :
      MeasurableSet {z : Ω × (Fin q → ℝ) | z.2 i ∈ posLemSlice (f i (p i) z.1)} :=
    (measurableSet_lt measurable_const ((measurable_pi_apply i).comp measurable_snd)).inter
      (measurableSet_lt (ENNReal.measurable_ofReal.comp ((measurable_pi_apply i).comp
        measurable_snd))
        ((hf i (p i)).comp measurable_fst))
  have hS : MeasurableSet S := by
    have heq : S = ⋃ p, ⋃ (_ : p ∈ R), ⋂ i,
        {z : Ω × (Fin q → ℝ) | z.2 i ∈ posLemSlice (f i (p i) z.1)} := by
      ext z
      simp only [S, mem_ofPred_eq, mem_iUnion, mem_iInter]
      exact ⟨fun ⟨p, hp, hz⟩ => ⟨p, hp, hz⟩, fun ⟨p, hp, hz⟩ => ⟨p, hp, hz⟩⟩
    rw [heq]
    exact MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun _ =>
      MeasurableSet.iInter (hm p)
  let I := S.indicator (fun _ => (1 : ℝ≥0∞))
  have hI : Measurable I := measurable_const.indicator hS
  have hleft ω : (⨆ p, ⨆ (_ : p ∈ R), ∏ i, f i (p i) ω) ≤ ∫⁻ u, I (ω, u) ∂ν := by
    refine iSup_le fun p => iSup_le fun hp => ?_
    let B := univ.pi fun i => posLemSlice (f i (p i) ω)
    have hB : MeasurableSet B := MeasurableSet.univ_pi fun _ => posLem_slice_measurable _
    have hνB : ν B = ∏ i, f i (p i) ω := by
      change Measure.pi (fun _ => volume) (univ.pi fun i => posLemSlice (f i (p i) ω)) = _
      rw [Measure.pi_pi]
      simp_rw [posLem_volume_slice]
    rw [← hνB, ← lintegral_indicator_one hB]
    apply lintegral_mono
    intro u
    change B.indicator 1 u ≤ I (ω, u)
    by_cases hu : u ∈ B
    · have hSu : (ω, u) ∈ S := ⟨p, hp, fun i => hu i (mem_univ _)⟩
      rw [indicator_of_mem hu, show I (ω, u) = 1 from indicator_of_mem hSu _]
      exact le_rfl
    · rw [indicator_of_notMem hu]
      exact zero_le
  have hright u : (∫⁻ ω, I (ω, u) ∂P) =
      P {ω | ∃ p ∈ R, ∀ i, u i ∈ posLemSlice (f i (p i) ω)} := by
    change (∫⁻ ω, ((fun x : Ω => (x, u)) ⁻¹' S).indicator 1 ω ∂P) =
      P ((fun x : Ω => (x, u)) ⁻¹' S)
    exact lintegral_indicator_one (hS.preimage (measurable_id.prodMk measurable_const))
  have hg' i : Measurable (fun u => P {ω | u ∈ posLemSlice (g i ω)}) := by
    let T : Set (ℝ × Ω) := {z | z.1 ∈ posLemSlice (g i z.2)}
    have hT : MeasurableSet T := (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_fst) ((hg i).comp
        measurable_snd))
    exact measurable_measure_prodMk_left hT
  calc (∫⁻ ω, ⨆ p, ⨆ (_ : p ∈ R), ∏ i, f i (p i) ω ∂P)
      ≤ ∫⁻ ω, ∫⁻ u, I (ω, u) ∂ν ∂P := lintegral_mono hleft
    _ = ∫⁻ u, ∫⁻ ω, I (ω, u) ∂P ∂ν :=
      lintegral_lintegral_swap (f := fun ω u => I (ω, u)) hI.aemeasurable
    _ ≤ ∫⁻ u : Fin q → ℝ, ∏ i, P {ω | u i ∈ posLemSlice (g i ω)} ∂ν :=
      lintegral_mono fun u => (hright u).trans_le (hlevel u)
    _ = ∏ i, ∫⁻ ω, g i ω ∂P := by
      rw [posLem_lintegral_pi_prod _ _ hg']
      simp_rw [posLem_lintegral_slice P _ (hg _)]

end FPPCurvature
