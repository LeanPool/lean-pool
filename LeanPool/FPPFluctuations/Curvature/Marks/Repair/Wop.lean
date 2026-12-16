/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Found.Defs.Predicates
import LeanPool.FPPFluctuations.Curvature.Found.Predicates.Probability
import Mathlib.MeasureTheory.Measure.NullMeasurable

/-! Measurable witness events for overwhelming probability in the repair estimates. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace FPPCurvature

/-- A possibly nonmeasurable good set has a measurable subset with the same bound on its complement.
-/
theorem repair_measurableWitness {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {E : Set Ω} {r : ℝ≥0∞} (h : P Eᶜ ≤ r) :
    ∃ G : Set Ω, MeasurableSet G ∧ P Gᶜ ≤ r ∧ G ⊆ E := by
  refine ⟨(toMeasurable P Eᶜ)ᶜ, (measurableSet_toMeasurable P _).compl, ?_, ?_⟩
  · rw [compl_compl, measure_toMeasurable]
    exact h
  · exact compl_subset_comm.mp (subset_toMeasurable P Eᶜ)

/-- Almost-sure predicates hold everywhere on a measurable set with null complement. -/
theorem repair_measurableWitness_of_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : Ω → Prop} (hp : ∀ᵐ ω ∂P, p ω) :
    ∃ G : Set Ω, MeasurableSet G ∧ P Gᶜ = 0 ∧ ∀ ω ∈ G, p ω := by
  obtain ⟨G, hG, hnull, hsub⟩ :=
    repair_measurableWitness P (r := 0) (ae_iff.mp hp).le
  exact ⟨G, hG, le_antisymm hnull bot_le, fun ω hω => hsub hω⟩

/-- Convert a FOUND overwhelming-probability bound to measurable witnesses. -/
theorem repair_measurableWitness_of_holdsWOP {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {len : ι → ℕ} {E : ι → Set Ω} (h : HoldsWOP P len E)
    (D : ℝ) (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧ ∀ i : ι, ∃ G : Set Ω, MeasurableSet G ∧
      P Gᶜ ≤ ENNReal.ofReal (C * (len i : ℝ) ^ (-D)) ∧ G ⊆ E i := by
  obtain ⟨C, hC, hi⟩ := h D hD
  exact ⟨C, hC, fun i => repair_measurableWitness P (hi i)⟩

/-- The good events may depend on the index, with a common tail constant at each exponent. -/
theorem repair_measurableWitness_biInter_finset {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {S : Finset ι} {E : ι → Set Ω} {n C₀ A C D : ℝ}
    (hn : 0 < n) (hC : 0 ≤ C) (hcard : (S.card : ℝ) ≤ C₀ * n ^ A)
    (h : ∀ i ∈ S, P (E i)ᶜ ≤ ENNReal.ofReal (C * n ^ (-(D + A)))) :
    ∃ G : Set Ω, MeasurableSet G ∧ P Gᶜ ≤ ENNReal.ofReal (C₀ * C * n ^ (-D)) ∧
      ∀ ω ∈ G, ∀ i ∈ S, ω ∈ E i := by
  have hbound : P (⋂ i ∈ S, E i)ᶜ ≤ ENNReal.ofReal (C₀ * C * n ^ (-D)) := by
    calc
      P (⋂ i ∈ S, E i)ᶜ = P (⋃ i ∈ S, (E i)ᶜ) := by rw [compl_iInter₂]
      _ ≤ ∑ i ∈ S, P (E i)ᶜ := measure_biUnion_finset_le _ _
      _ ≤ ∑ _i ∈ S, ENNReal.ofReal (C * n ^ (-(D + A))) := Finset.sum_le_sum h
      _ = ENNReal.ofReal ((S.card : ℝ) * (C * n ^ (-(D + A)))) := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
        simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ENNReal.ofReal ((C₀ * n ^ A) * (C * n ^ (-(D + A)))) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcard (by positivity))
      _ = ENNReal.ofReal (C₀ * C * n ^ (-D)) := by
        rw [mul_mul_mul_comm C₀, ← Real.rpow_add hn]
        congr 3
        ring
  obtain ⟨G, hG, htail, hsub⟩ := repair_measurableWitness P hbound
  exact ⟨G, hG, htail, fun ω hω i hi => Set.mem_iInter₂.mp (hsub hω) i hi⟩

/-- Intersect two witness events at a shared exponent, adding their tail constants. -/
theorem repair_measurableWitness_inter {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {G H : Set Ω} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hG : MeasurableSet G) (hH : MeasurableSet H)
    (h : P Gᶜ ≤ ENNReal.ofReal a) (h' : P Hᶜ ≤ ENNReal.ofReal b) :
    MeasurableSet (G ∩ H) ∧ P (G ∩ H)ᶜ ≤ ENNReal.ofReal (a + b) := by
  refine ⟨hG.inter hH, ?_⟩
  rw [compl_inter, ENNReal.ofReal_add ha hb]
  exact (measure_union_le _ _).trans (add_le_add h h')

end FPPCurvature
