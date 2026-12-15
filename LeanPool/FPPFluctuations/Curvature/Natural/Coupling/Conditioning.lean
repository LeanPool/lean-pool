/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Natural.Coupling.Local
import LeanPool.FPPFluctuations.Lattice.IntCondition.Quantile

/-! Downward conditioning on a decreasing event in a finite hole (pl:2203–2205). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

open CurvatureVariance FPPLattice

private theorem coupling_event_density {α : Type*} [MeasurableSpace α] [Preorder α]
    (μ : Measure α) [IsFiniteMeasure μ] {G : Set α} (hG : MeasurableSet G)
    (hdec : IsLowerSet G) (hpos : 0 < μ G) :
    let g : α → ℝ≥0∞ := (μ G)⁻¹ • G.indicator 1
    Measurable g ∧ Antitone g ∧ (∫⁻ ω, g ω ∂μ) = 1 ∧
      (∀ ω, g ω ≤ (μ G)⁻¹) ∧ μ.withDensity g = (μ G)⁻¹ • μ.restrict G := by
  classical
  let c := (μ G)⁻¹
  let g : α → ℝ≥0∞ := c • G.indicator 1
  have hind : Measurable (G.indicator (1 : α → ℝ≥0∞)) := measurable_const.indicator hG
  change Measurable g ∧ Antitone g ∧ (∫⁻ ω, g ω ∂μ) = 1 ∧
    (∀ ω, g ω ≤ c) ∧ μ.withDensity g = c • μ.restrict G
  have hap (ω : α) : g ω = if ω ∈ G then c else 0 := by
    simp only [g, Pi.smul_apply, smul_eq_mul, indicator, Pi.one_apply, mul_ite, mul_one, mul_zero]
  refine ⟨measurable_const.mul hind, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    rw [hap, hap]
    by_cases hy : y ∈ G
    · rw [ite_eq_left hy, ite_eq_left (hdec hxy hy)]
    · rw [ite_eq_right hy]
      exact zero_le
  · change (∫⁻ ω, c * G.indicator 1 ω ∂μ) = 1
    rw [lintegral_const_mul _ hind, lintegral_indicator_one hG]
    exact ENNReal.inv_mul_cancel hpos.ne' (measure_ne_top μ _)
  · intro ω
    rw [hap]
    split_ifs
    · exact le_rfl
    · exact zero_le
  · rw [show g = c • G.indicator 1 from rfl, withDensity_smul _ hind,
      withDensity_indicator_one hG]

private theorem coupling_indicator_congr {α : Type*} {G : Set α} (c : ℝ≥0∞)
    {x y : α} (h : x ∈ G ↔ y ∈ G) :
    (c • G.indicator 1 : α → ℝ≥0∞) x = (c • G.indicator 1 : α → ℝ≥0∞) y := by
  by_cases hx : x ∈ G
  · rw [Pi.smul_apply, Pi.smul_apply, indicator_of_mem hx, indicator_of_mem (h.mp hx),
      Pi.one_apply, Pi.one_apply]
  · have hy : y ∉ G := fun hmem => hx (h.mpr hmem)
    rw [Pi.smul_apply, Pi.smul_apply, indicator_of_notMem hx, indicator_of_notMem hy]

/-- X10. Conditioning on a decreasing event `G` determined by the weights in `S` (pl:2203): the
output
law is `P(· | G)`, with density bound `1/P(G)` (pl:3898). -/
theorem exists_decreasing_localChange_cond (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (S : Finset (Edge 1)) (G : Set (Config 1)) (hG : MeasurableSet G)
    (hGS : IsDeterminedOutside (↑S : Set (Edge 1))ᶜ G) (hdec : IsLowerSet G)
    (hpos : 0 < (Measure.infinitePi fun _ : Edge 1 => F) G) :
    ∃ T : LocalChange (fun _ : Edge 1 => F) (↑S : Set (Edge 1))
        ((Measure.infinitePi fun _ : Edge 1 => F) G)⁻¹,
      T.IsDecreasing ∧ T.ReadsOutside (↑S : Set (Edge 1))ᶜ ∧
      ((Measure.infinitePi fun _ : Edge 1 => F).prod freshLaw).map T.toFun =
        ((Measure.infinitePi fun _ : Edge 1 => F) G)⁻¹ •
          (Measure.infinitePi fun _ : Edge 1 => F).restrict G := by
  let μ : Measure (Config 1) := Measure.infinitePi fun _ : Edge 1 => F
  let C := (μ G)⁻¹
  let g : Config 1 → ℝ≥0∞ := C • G.indicator 1
  obtain ⟨hg, ha, hn, hb, hcond⟩ := coupling_event_density μ hG hdec hpos
  have hgS (ω ω' : Config 1) (hw : ∀ i ∈ S, ω i = ω' i) : g ω = g ω' :=
    coupling_indicator_congr C (hGS ω ω' (fun i hi => hw i (not_not.mp hi)))
  obtain ⟨T, hd, hr, _, hmap⟩ :=
    exists_decreasing_localChange_withDensity F S g hg hgS ha hn C hb
  exact ⟨T, hd, hr, hmap.trans hcond⟩

end FPPCurvature
