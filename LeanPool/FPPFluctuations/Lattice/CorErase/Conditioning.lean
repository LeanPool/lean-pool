/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.CorChart.Refill
import Mathlib.MeasureTheory.Measure.Prod

/-! Conditional comparison on the interior coordinates of a fixed refill. -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance

private theorem corErase_measure_refill_section_eq (P : Measure (Config 1))
    (A : Set (Edge 1)) {D : Set (Config 1)} (hD : MeasurableSet D)
    (hloc : ∀ ω ξ : Config 1, (∀ e ∈ A, ω e = ξ e) → (ω ∈ D ↔ ξ ∈ D))
    (ω : Config 1) :
    P ((corRefill A ω) ⁻¹' D) = P D := by
  classical
  let restrict : Config 1 → (A → ℝ≥0) := fun ξ i => ξ i
  let sectionMap : (A → ℝ≥0) → Config 1 :=
    fun u e => if he : e ∈ A then u ⟨e, he⟩ else ω e
  have hm : Measurable sectionMap := by
    apply measurable_pi_iff.mpr
    intro e
    by_cases he : e ∈ A
    · simpa only [sectionMap, dite_eq_left he] using (measurable_pi_apply (⟨e, he⟩ : A))
    · simpa only [sectionMap, dite_eq_right he] using
        (measurable_const : Measurable fun _ : A → ℝ≥0 => ω e)
  have hr : Measurable restrict := measurable_pi_iff.mpr fun i => measurable_pi_apply (i : Edge 1)
  have hsection (ξ : Config 1) : sectionMap (restrict ξ) = corRefill A ω ξ := by
    ext e
    by_cases he : e ∈ A
    · rw [corRefill_apply_mem _ _ he]
      simp only [sectionMap, restrict, dite_eq_left he]
    · rw [corRefill_apply_notMem _ _ he]
      simp only [sectionMap, dite_eq_right he]
  let D' := sectionMap ⁻¹' D
  have hD' : MeasurableSet D' := hm hD
  have hpre : restrict ⁻¹' D' = D := by
    ext ξ
    change sectionMap (restrict ξ) ∈ D ↔ ξ ∈ D
    exact hloc _ _ (fun e he => by simp only [sectionMap, restrict, dite_eq_left he])
  have heq : (corRefill A ω) ⁻¹' D = restrict ⁻¹' D' := by
    ext ξ
    change _ ↔ sectionMap (restrict ξ) ∈ D
    rw [hsection]
    rfl
  calc
    _ = (P.map restrict) D' := by rw [heq, Measure.map_apply hr hD']
    _ = P D := by rw [Measure.map_apply hr hD', hpre]

/-- On each exterior with an old realization, every good fresh fill produces the new
event. Integrating the two section probabilities charges at most twice the local mass. -/
theorem corErase_measure_inter_le (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (A : Set (Edge 1)) {D E E' Q : Set (Config 1)} (hD : MeasurableSet D)
    (hE : MeasurableSet E) (hE' : MeasurableSet E')
    (hloc : ∀ ω ξ : Config 1, (∀ e ∈ A, ω e = ξ e) → (ω ∈ D ↔ ξ ∈ D))
    (hQ : (1 / 2 : ℝ≥0∞) ≤ P Q) {δ : ℝ≥0∞} (hδ : P D ≤ δ)
    {good : Config 1 → Prop} (hgood : ∀ᵐ ω ∂P, good ω)
    (hreplace : ∀ old ∈ E, good old → ∀ fresh ∈ Q, corRefill A old fresh ∈ E') :
    P (E ∩ D) ≤ (2 * δ) * P E' := by
  let G := (toMeasurable P {ω | ¬ good ω})ᶜ
  have hG : MeasurableSet G := (measurableSet_toMeasurable _ _).compl
  have hGgood : ∀ ω ∈ G, good ω := by
    intro ω hω
    by_contra hb
    exact hω (subset_toMeasurable _ _ hb)
  have hGae : ∀ᵐ ω ∂P, ω ∈ G := by
    apply ae_iff.mpr
    change P Gᶜ = 0
    rw [show Gᶜ = toMeasurable P {ω | ¬ good ω} from compl_compl _,
      measure_toMeasurable]
    exact ae_iff.mp hgood
  let B := (E ∩ D) ∩ G
  have hB : MeasurableSet B := (hE.inter hD).inter hG
  have hBE : P (E ∩ D) = P B := by
    apply measure_congr
    filter_upwards [hGae] with ω hω
    exact ⟨fun h => ⟨h, hω⟩, fun h => h.1⟩
  obtain ⟨hfill, hfmap⟩ := corRefill_map_prod F P hP A
  have hdis (L : Set (Config 1)) (hL : MeasurableSet L) :
      P L = ∫⁻ ω, P ((corRefill A ω) ⁻¹' L) ∂P := by
    calc
      P L = (P.prod P) ((fun z : Config 1 × Config 1 => corRefill A z.1 z.2) ⁻¹' L) := by
        rw [← Measure.map_apply hfill hL, hfmap]
      _ = _ := Measure.prod_apply (hfill hL)
  have hpoint (ω : Config 1) :
      P ((corRefill A ω) ⁻¹' B) ≤ (2 * δ) * P ((corRefill A ω) ⁻¹' E') := by
    by_cases hn : ((corRefill A ω) ⁻¹' B).Nonempty
    · obtain ⟨ξ, hξ⟩ := hn
      have hξB : corRefill A ω ξ ∈ B := hξ
      have hQsub : Q ⊆ (corRefill A ω) ⁻¹' E' := by
        intro fresh hfresh
        have hmem := hreplace _ hξB.1.1 (hGgood _ hξB.2) fresh hfresh
        have heq : corRefill A (corRefill A ω ξ) fresh = corRefill A ω fresh := by
          funext e
          by_cases he : e ∈ A
          · rw [corRefill_apply_mem _ _ he, corRefill_apply_mem _ _ he]
          · rw [corRefill_apply_notMem _ _ he, corRefill_apply_notMem _ _ he,
              corRefill_apply_notMem _ _ he]
        rw [heq] at hmem
        exact hmem
      have hhalf := hQ.trans (measure_mono hQsub)
      calc
        _ ≤ P ((corRefill A ω) ⁻¹' D) := by
          apply measure_mono
          intro _ h
          exact h.1.2
        _ = P D := corErase_measure_refill_section_eq P A hD hloc ω
        _ ≤ δ := hδ
        _ = (2 * δ) * (1 / 2 : ℝ≥0∞) := by
          have htwo : (2 : ℝ≥0∞) * (1 / 2) = 1 := by
            rw [one_div]
            exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
          rw [mul_comm 2, mul_assoc, htwo, mul_one]
        _ ≤ _ := mul_le_mul_right hhalf _
    · rw [Set.not_nonempty_iff_eq_empty.mp hn, measure_empty]
      exact zero_le
  rw [hBE, hdis B hB, hdis E' hE', ← lintegral_const_mul]
  · exact lintegral_mono hpoint
  · exact measurable_measure_prodMk_left (hfill hE')

end FPPLattice
