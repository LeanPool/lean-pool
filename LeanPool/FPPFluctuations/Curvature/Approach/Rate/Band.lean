/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Approach.Rate.Translate
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.WalksAPI
import Mathlib.Tactic.Linarith

/-! The regional span bound on the wider band, its cover by translates of the narrow
band, and the geometric implications for the good event (pl:3879–3896). -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal BigOperators

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

/-- An exceptional walk of reduced cost below the regional span estimate. -/
@[expose] def approachSpanBadEvent (μ : PtNorm 1) (t : ℝ) (R : Set (Vertex 1))
    (c Q A : ℝ) : Set (Config 1) :=
  {ω | ∃ (u v : Vertex 1) (p : (latticeGraph 1).Walk u v), (∀ z ∈ p.support, z ∈ R) ∧
    reducedCost μ t (deriv (slopeCost μ) t) ω p < c * transverseSpan t p / Q - A}

private theorem rate_cost_of_not_spanBad {μ : PtNorm 1} {t : ℝ} {R : Set (Vertex 1)} {c Q A : ℝ}
    {ω : Config 1} (hω : ω ∉ approachSpanBadEvent μ t R c Q A)
    {u v : Vertex 1} (p : (latticeGraph 1).Walk u v) (hp : ∀ z ∈ p.support, z ∈ R) :
    c * transverseSpan t p / Q - A ≤ reducedCost μ t (deriv (slopeCost μ) t) ω p :=
  le_of_not_gt fun h => hω ⟨u, v, p, hp, h⟩

private theorem rate_band_subset {μ : PtNorm 1} {t : ℝ} {L ρ b : ℕ} {κ y : ℤ}
    (hW : 0 ≤ scaleW μ ((ρ : ℝ) * L) t) :
    bandRegion μ t L ρ b κ y 1 ⊆ bandRegion μ t L ρ b κ y 3 := by
  rintro z ⟨h₁, h₂, h₃⟩
  refine ⟨h₁, h₂, h₃.trans ?_⟩
  change 1 * scaleW μ ((ρ : ℝ) * L) t ≤ 3 * scaleW μ ((ρ : ℝ) * L) t
  linarith only [hW]

/-- Enclose the wider band in the rectangle for the regional span estimate. -/
theorem approachSpanBadEvent_subset_rectangle (μ : PtNorm 1) (t : ℝ) {L ρ b : ℕ} (κ y : ℤ)
    {s K D : ℝ} (hlen : (b : ℝ) * L = K * s)
    (hwidth : scaleW μ ((ρ : ℝ) * L) t ≤ 2 * D * K * scaleW μ s t) (c A : ℝ) :
    let a := ((κ * (L : ℤ) : ℤ) : ℝ)
    let d := lineOffset t 0 (cutSite L κ y) - 3 * scaleW μ ((ρ : ℝ) * L) t
    approachSpanBadEvent μ t (bandRegion μ t L ρ b κ y 3) c (scaleR μ s t) A ⊆
      {ω | ∃ (x y : Vertex 1) (p : (latticeGraph 1).Walk x y),
        (∀ z ∈ p.support, a ≤ z.1 ∧ (z.1 : ℝ) ≤ a + K * s ∧
          d ≤ lineOffset t 0 z ∧ lineOffset t 0 z ≤ d + (12 * D) * K * scaleW μ s t) ∧
        reducedCost μ t (deriv (slopeCost μ) t) ω p < c * transverseSpan t p / scaleR μ s t - A} :=
          by
  dsimp only
  rintro ω ⟨u, v, p, hp, hbad⟩
  refine ⟨u, v, p, fun z hz => ?_, hbad⟩
  have hb := hp z hz
  change κ * (L : ℤ) ≤ z.1 ∧ z.1 ≤ (κ + (b : ℤ)) * L ∧
    |lineOffset t 0 (z - cutSite L κ y)| ≤ 3 * scaleW μ ((ρ : ℝ) * L) t at hb
  have hcols : (z.1 : ℝ) ≤ (((κ + (b : ℤ)) * L : ℤ) : ℝ) := by exact_mod_cast hb.2.1
  push_cast at hcols
  rw [add_mul, hlen] at hcols
  have ht := hb.2.2
  rw [← lineOffset_sub] at ht
  exact ⟨by exact_mod_cast hb.1, by push_cast; exact hcols,
    by linarith only [(abs_le.mp ht).1],
    by linarith only [(abs_le.mp ht).2, hwidth]⟩

/-- Savings in the narrow band above the zero-span cost penalty imply a regional exception. -/
theorem segmentSavingEvent_subset_approachSpanBadEvent {μ : PtNorm 1} {t : ℝ} {L ρ b : ℕ}
    (κ y : ℤ) {c Q A h : ℝ} (hc : 0 ≤ c) (hQ : 0 ≤ Q)
    (hW : 0 ≤ scaleW μ ((ρ : ℝ) * L) t) (hA : A < h) :
    segmentSavingEvent μ t L κ (κ + b) (bandRegion μ t L ρ b κ y 1) h ⊆
      approachSpanBadEvent μ t (bandRegion μ t L ρ b κ y 3) c Q A := by
  rintro ω ⟨u, v, p, hp, hs⟩
  have hspan := div_nonneg (mul_nonneg hc (transverseSpan_nonneg t p)) hQ
  exact ⟨u, v, p, fun z hz => rate_band_subset hW (hp.2 z hz),
    by linarith only [hspan, hs, hA]⟩

/-- If the width is large enough, the span term makes every long-span segment
outside the regional exception have cost at least the prescribed excursion cost. -/
theorem approach_cost_of_long_span {μ : PtNorm 1} {t : ℝ} {L ρ b : ℕ} {κ y : ℤ}
    {c Q A E : ℝ} (hc : 0 ≤ c) (hQ : 0 < Q)
    (hE : E ≤ c * (scaleW μ ((ρ : ℝ) * L) t / 2) / Q - A)
    {ω : Config 1} (hω : ω ∉ approachSpanBadEvent μ t (bandRegion μ t L ρ b κ y 3) c Q A)
    {u v : Vertex 1} (p : (latticeGraph 1).Walk u v)
    (hp : IsSegmentIn L κ (κ + b) (bandRegion μ t L ρ b κ y 3) p)
    (hspan : scaleW μ ((ρ : ℝ) * L) t / 2 ≤ transverseSpan t p) :
    E ≤ reducedCost μ t (deriv (slopeCost μ) t) ω p := by
  exact hE.trans ((sub_le_sub_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hspan hc) hQ.le) _).trans
    (rate_cost_of_not_spanBad hω p hp.2))

/-- The probability in the wider band is bounded by the 25 narrow-band translates
and the exceptional span event. -/
theorem measure_segmentSavingEvent_wider_band_le {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {P : Measure (Config 1)} (hP : IsIIDWeights P F) (μ : PtNorm 1) (t : ℝ) {L ρ b : ℕ}
    (hL : 1 ≤ L) (κ y : ℤ) {c Q A h : ℝ} (hc : 0 ≤ c) (hQ : 0 < Q) (hh : 0 ≤ h)
    (hW : 4 ≤ scaleW μ ((ρ : ℝ) * L) t)
    (hspanCost : 0 < c * (scaleW μ ((ρ : ℝ) * L) t / 2) / Q - A) :
    P (segmentSavingEvent μ t L κ (κ + b) (bandRegion μ t L ρ b κ y 3) h) ≤
      25 * P (segmentSavingEvent μ t L 0 b (bandRegion μ t L ρ b 0 0 1) h) +
        P (approachSpanBadEvent μ t (bandRegion μ t L ρ b κ y 3) c Q A) := by
  let E := approachSpanBadEvent μ t (bandRegion μ t L ρ b κ y 3) c Q A
  let d : ℤ := ⌊scaleW μ ((ρ : ℝ) * L) t / 2⌋
  let S (i : Fin 25) :=
    segmentSavingEvent μ t L κ (κ + b) (bandRegion μ t L ρ b κ (y + ((i : ℕ) - (12 : ℤ)) * d) 1) h
  have hsub : segmentSavingEvent μ t L κ (κ + b) (bandRegion μ t L ρ b κ y 3) h ⊆
      (⋃ i, S i) ∪ E := by
    rintro ω ⟨u, v, p, hp, hs⟩
    by_cases hω : ω ∈ E
    · exact Or.inr hω
    · have hsmall : transverseSpan t p ≤ scaleW μ ((ρ : ℝ) * L) t / 2 := by
        by_contra! hbig
        have hcost := approach_cost_of_long_span hc hQ le_rfl hω p hp hbig.le
        linarith only [hcost, hspanCost, hh, hs]
      obtain ⟨i, hi⟩ := segmentIn_narrow_band_of_short_span hW hp hsmall
      exact Or.inl (mem_iUnion.mpr ⟨i, u, v, p, hi, hs⟩)
  have heq (i : Fin 25) :
      P (S i) = P (segmentSavingEvent μ t L 0 b (bandRegion μ t L ρ b 0 0 1) h) :=
    measure_segmentSavingEvent_band_translate hP μ t hL ρ b κ _ 1 h
  calc P (segmentSavingEvent μ t L κ (κ + b) (bandRegion μ t L ρ b κ y 3) h)
    _ ≤ P ((⋃ i, S i) ∪ E) := measure_mono hsub
    _ ≤ P (⋃ i, S i) + P E := measure_union_le _ _
    _ ≤ (∑ i, P (S i)) + P E := add_le_add (measure_iUnion_fintype_le _ _) le_rfl
    _ = _ := by
      simp only [E, heq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat]

private theorem rate_boundary_span {μ : PtNorm 1} {t : ℝ} {L ρ b : ℕ} {κ y : ℤ}
    (hW : 4 ≤ scaleW μ ((ρ : ℝ) * L) t) {u v : Vertex 1} (p : (latticeGraph 1).Walk u v)
    (hu : u ∈ bandRegion μ t L ρ b κ y 1)
    (hv : 3 * scaleW μ ((ρ : ℝ) * L) t - 2 ≤ |lineOffset t 0 (v - cutSite L κ y)|) :
    scaleW μ ((ρ : ℝ) * L) t / 2 ≤ transverseSpan t p := by
  let z := cutSite L κ y
  have h := abs_sub_abs_le_abs_sub (lineOffset t 0 (v - z)) (lineOffset t 0 (u - z))
  rw [lineOffset_sub t 0 (u - z) (v - z), sub_sub_sub_cancel_right, ← lineOffset_sub t 0 u v] at h
  have hs := le_transverseSpan t p p.end_mem_support p.start_mem_support
  have hu' : |lineOffset t 0 (u - z)| ≤ scaleW μ ((ρ : ℝ) * L) t := by
    simpa only [one_mul] using hu.2.2
  dsimp only [z] at h hu'
  linarith only [h, hs, hu', hv, hW]

/-- On the narrow-band event, failure of the good event is covered by the regional exception
and disjoint occurrence at the saving threshold in its second condition. -/
theorem approach_makeGood_failure_subset (μ : PtNorm 1) (t : ℝ) (L ρ b : ℕ) (κ y : ℤ)
    {c Q A h Hmax M₀ : ℝ} (hc : 0 ≤ c) (hQ : 0 < Q)
    (hW : 4 ≤ scaleW μ ((ρ : ℝ) * L) t)
    (hcost : A ≤ Hmax * scaleR μ ((ρ : ℝ) * L) t)
    (hspan : 4 * Hmax * scaleR μ ((ρ : ℝ) * L) t ≤
      c * (scaleW μ ((ρ : ℝ) * L) t / 2) / Q - A) :
    segmentSavingEvent μ t L κ (κ + b) (bandRegion μ t L ρ b κ y 1) h ∩
        {ω | ¬ MakeGood μ t L ρ b κ y h Hmax M₀ ω} ⊆
      approachSpanBadEvent μ t (bandRegion μ t L ρ b κ y 3) c Q A ∪
        disjointSegmentSavingEvent μ t L κ (κ + b) (bandRegion μ t L ρ b κ y 3)
          (h - M₀ * scaleR μ ((ρ : ℝ) * L) t) := by
  rintro ω ⟨hs, hbad⟩
  by_contra hfail
  have hω := not_or.mp hfail
  apply hbad
  refine ⟨⟨hs, ?_⟩, hω.2, ?_⟩
  · intro u v p hp
    have hh := rate_cost_of_not_spanBad hω.1 p hp.2
    have hn := div_nonneg (mul_nonneg hc (transverseSpan_nonneg t p)) hQ.le
    simpa only [Nat.cast_mul] using
      (show -reducedCost μ t (deriv (slopeCost μ) t) ω p ≤ Hmax * scaleR μ ((ρ : ℝ) * L) t by
        linarith only [hh, hn, hcost])
  · rintro u v p hp (⟨hu, hv⟩ | ⟨hv, hu⟩)
    · simpa only [Nat.cast_mul] using
        approach_cost_of_long_span hc hQ hspan hω.1 p hp (rate_boundary_span hW p hu (by
          simpa only [Nat.cast_mul] using hv))
    · have h := abs_sub_abs_le_abs_sub (lineOffset t 0 (u - cutSite L κ y))
        (lineOffset t 0 (v - cutSite L κ y))
      rw [lineOffset_sub t 0 (v - cutSite L κ y) (u - cutSite L κ y),
        sub_sub_sub_cancel_right, ← lineOffset_sub t 0 v u] at h
      have hh := le_transverseSpan t p p.start_mem_support p.end_mem_support
      have hv' : |lineOffset t 0 (v - cutSite L κ y)| ≤ scaleW μ ((ρ : ℝ) * L) t := by
        simpa only [one_mul] using hv.2.2
      have hu' : 3 * scaleW μ ((ρ : ℝ) * L) t - 2 ≤
          |lineOffset t 0 (u - cutSite L κ y)| := by simpa only [Nat.cast_mul] using hu
      have hlong : scaleW μ ((ρ : ℝ) * L) t / 2 ≤ transverseSpan t p :=
        by linarith only [h, hh, hv', hu', hW]
      simpa only [Nat.cast_mul] using approach_cost_of_long_span hc hQ hspan hω.1 p hp hlong

end FPPCurvature
