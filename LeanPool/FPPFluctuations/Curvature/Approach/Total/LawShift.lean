/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Encounter
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Curvature.Approach.Total.CountShift
import LeanPool.FPPFluctuations.Curvature.Approach.Total.Rare
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Measurable
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-! The law of the translated count and preservation of almost sure finiteness. -/

public section

open MeasureTheory Filter
open scoped NNReal ENNReal

namespace FPPCurvature

open CurvatureVariance FPPLattice CurvatureVariance.Infra.FPP

theorem encounter_moment_translate_le (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (t : ℝ) (n : ℕ) {L : ℕ} (hL : 0 < L)
    (a b : ℤ) (f g : Fin 2 → ℤ → EReal) (Pstar Rstar : ℝ) (j : ℕ) :
    (∫⁻ ω, ((encounterSet μ t n L a b f g Pstar Rstar ω).card : ℝ≥0∞) ^ j ∂P) ≤
      ∫⁻ ω, ((encounterSet μ t n L 0 (b - a) f g Pstar Rstar ω).card : ℝ≥0∞) ^ j ∂P := by
  let V := fun ω => ((encounterSet μ t n L 0 (b - a) f g Pstar Rstar ω).card : ℝ≥0∞) ^ j
  have hm : Measurable V := (measurable_encounterSet_card μ t n L 0 (b - a) f g Pstar
    Rstar).pow_const _
  have hmp := IsIIDWeights.measurePreserving_translate hP (vtx (a * L) 0)
  rw [← hmp.lintegral_comp hm]
  apply lintegral_mono
  intro ω
  dsimp only [V]
  apply pow_le_pow_left' _ j
  exact_mod_cast (encounterSet_card_le_translate μ t n hL a b f g Pstar Rstar ω)

theorem encounter_finite_translate (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (t : ℝ) {L : ℕ} (hL : 0 < L) (a b : ℤ) (f g : ℤ → EReal)
    (hf : ∀ᵐ ω ∂P, layeredValue μ t L a b f g ω ≠ ⊤ ∧ layeredValue μ t L a b f g ω ≠ ⊥) :
    ∀ᵐ ω ∂P, layeredValue μ t L 0 (b - a) f g ω ≠ ⊤ ∧ layeredValue μ t L 0 (b - a) f g ω ≠ ⊥ := by
  have hmp := IsIIDWeights.measurePreserving_translate hP (vtx (a * L) 0)
  rw [← hmp.map_eq]
  have hm := measurable_layeredValue μ t L 0 (b - a) f g
  apply (ae_map_iff hmp.measurable.aemeasurable (((measurableSet_eq_fun hm
    measurable_const).compl).inter
    ((measurableSet_eq_fun hm measurable_const).compl))).2
  filter_upwards [hf] with ω hω
  change layeredValue μ t L 0 (b - a) f g (translate (vtx (a * L) 0) ω) ≠ ⊤ ∧
    layeredValue μ t L 0 (b - a) f g (translate (vtx (a * L) 0) ω) ≠ ⊥
  rw [← encounter_layeredValue_translate μ t hL, zero_add, sub_add_cancel]
  exact hω

end FPPCurvature
