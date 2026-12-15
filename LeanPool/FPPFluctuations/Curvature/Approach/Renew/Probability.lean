/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Found.Defs.Cond
import LeanPool.FPPFluctuations.Curvature.Found.Cond.Outside
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-! Conditional probabilities for a test read entirely within the resampled set. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace FPPCurvature

variable {ι : Type*} (ν : ι → Measure ℝ≥0) [∀ e, IsProbabilityMeasure (ν e)]

omit [∀ e, IsProbabilityMeasure (ν e)] in
theorem renew_condOutside_eq_measure {S B : Set ι} (hBS : B ⊆ S)
    {A : Set (ι → ℝ≥0)} (hA : IsDeterminedOutside Bᶜ A) (x : ι → ℝ≥0) :
    condOutside ν S A x = Measure.infinitePi ν A := by
  unfold condOutside
  congr 1
  ext ξ
  exact hA _ _ (by
    intro e he
    exact refill_apply_of_mem _ _ (hBS (not_not.mp he)))

theorem renew_half_le_condOutside_of_two_tests (S : Set ι)
    {A B C : Set (ι → ℝ≥0)} (hB : MeasurableSet B) (x : ι → ℝ≥0)
    (hA : ENNReal.ofReal (9 / 10) ≤ condOutside ν S A x)
    (hprobB : ENNReal.ofReal (9 / 10) ≤ condOutside ν S B x)
    (hAC : refill S x ⁻¹' (A ∩ B) ⊆ refill S x ⁻¹' C) :
    (1 / 2 : ℝ≥0∞) ≤ condOutside ν S C x := by
  let M := Measure.infinitePi ν
  let R := refill S x
  let A' := R ⁻¹' A
  let B' := R ⁻¹' B
  have hmB : MeasurableSet B' := ((measurable_refill S).comp measurable_prodMk_left) hB
  have ha : ENNReal.ofReal (9 / 10) ≤ M A' := hA
  have hb : ENNReal.ofReal (9 / 10) ≤ M B' := hprobB
  have hcompl := prob_compl_le_one_sub_of_le_prob hb hmB
  have h₁ := measure_inter_add_sdiff (μ := M) A' hmB
  have h₂ : M (A' \ B') ≤ M B'ᶜ := measure_mono fun _ h => h.2
  have h₃ : M A' ≤ M (A' ∩ B') + (1 - ENNReal.ofReal (9 / 10)) :=
    h₁.ge.trans (add_le_add_right (h₂.trans hcompl) _)
  have hc : ENNReal.ofReal (9 / 10) - (1 - ENNReal.ofReal (9 / 10)) ≤ M (A' ∩ B') :=
    tsub_le_iff_right.mpr (ha.trans h₃)
  apply le_trans _ (measure_mono (μ := M) hAC)
  change (1 / 2 : ℝ≥0∞) ≤ M (A' ∩ B')
  apply le_trans _ hc
  calc
    (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
      norm_num
    _ ≤ ENNReal.ofReal (9 / 10) - (1 - ENNReal.ofReal (9 / 10)) := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num : (0 : ℝ) ≤ 9 / 10),
        ← ENNReal.ofReal_sub _ (by norm_num : (0 : ℝ) ≤ 1 - 9 / 10)]
      exact ENNReal.ofReal_le_ofReal (by norm_num)

end FPPCurvature
