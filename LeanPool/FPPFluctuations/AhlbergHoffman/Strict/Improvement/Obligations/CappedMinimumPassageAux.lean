/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CappedMinimumPassageAuxBasic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Integration lemmas for `cappedMinimum_passage`

Source: Part V, Section 2 (proof of Proposition 2.3). The expected positive part `E (F - T)₊` is at
most the sup of `F`
times the probability of an event containing `{T < F}`; and if both expected positive parts `E (F -
T)₊` and
`E (T - F)₊` are at most `ε`, with `E T` finite, then the real means of `F` and `T` differ by at
most `ε`
(the subtraction in `ℝ≥0∞` is the positive part).
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement.CappedMinimumPassage

/-- The expected positive part is at most the bound on `f` times the probability of an event
containing `{g < f}`.
-/
theorem lintegral_sub_le_of_subset {P : Measure Config} (f g : Config → ℝ≥0∞) (c : ℝ≥0∞)
    (hf : ∀ ω, f ω ≤ c) {A : Set Config} (hA : {ω | g ω < f ω} ⊆ A) :
    ∫⁻ ω, (f ω - g ω) ∂P ≤ c * P A := by
  refine le_trans (lintegral_mono fun ω => ?_) (lintegral_indicator_const_le A c)
  by_cases h : ω ∈ A
  · rw [Set.indicator_of_mem h]
    exact tsub_le_self.trans (hf ω)
  · have hfg : f ω ≤ g ω := not_lt.1 fun hlt => h (hA hlt)
    rw [Set.indicator_of_notMem h, tsub_eq_zero_of_le hfg]

/-- If both expected positive parts are at most `ε` and `E g` is finite, the real means differ by at
most `ε`.
-/
theorem abs_integral_toReal_sub_le {P : Measure Config} {f g : Config → ℝ≥0∞} (hf : Measurable f)
    (hg : Measurable g) (hgfin : ∫⁻ ω, g ω ∂P ≠ ⊤) {ε : ℝ} (hε : 0 ≤ ε)
    (h1 : ∫⁻ ω, (f ω - g ω) ∂P ≤ ENNReal.ofReal ε) (h2 : ∫⁻ ω, (g ω - f ω) ∂P ≤ ENNReal.ofReal ε) :
    |(∫ ω, (f ω).toReal ∂P) - (∫⁻ ω, g ω ∂P).toReal| ≤ ε := by
  have hfg : ∫⁻ ω, f ω ∂P ≤ ∫⁻ ω, g ω ∂P + ENNReal.ofReal ε :=
    calc ∫⁻ ω, f ω ∂P ≤ ∫⁻ ω, (g ω + (f ω - g ω)) ∂P := lintegral_mono fun ω => le_add_tsub
      _ = ∫⁻ ω, g ω ∂P + ∫⁻ ω, (f ω - g ω) ∂P := lintegral_add_left hg _
      _ ≤ ∫⁻ ω, g ω ∂P + ENNReal.ofReal ε := add_le_add le_rfl h1
  have hgf : ∫⁻ ω, g ω ∂P ≤ ∫⁻ ω, f ω ∂P + ENNReal.ofReal ε :=
    calc ∫⁻ ω, g ω ∂P ≤ ∫⁻ ω, (f ω + (g ω - f ω)) ∂P := lintegral_mono fun ω => le_add_tsub
      _ = ∫⁻ ω, f ω ∂P + ∫⁻ ω, (g ω - f ω) ∂P := lintegral_add_left hf _
      _ ≤ ∫⁻ ω, f ω ∂P + ENNReal.ofReal ε := add_le_add le_rfl h2
  have hffin : ∫⁻ ω, f ω ∂P ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hgfin, ENNReal.ofReal_ne_top⟩) hfg
  rw [integral_toReal hf.aemeasurable (ae_lt_top hf hffin)]
  have a1 : (∫⁻ ω, f ω ∂P).toReal ≤ (∫⁻ ω, g ω ∂P).toReal + ε := by
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hgfin, ENNReal.ofReal_ne_top⟩) hfg
    rwa [ENNReal.toReal_add hgfin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε] at this
  have a2 : (∫⁻ ω, g ω ∂P).toReal ≤ (∫⁻ ω, f ω ∂P).toReal + ε := by
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hffin, ENNReal.ofReal_ne_top⟩) hgf
    rwa [ENNReal.toReal_add hffin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε] at this
  rw [abs_le]
  constructor <;> linarith

end AhlbergHoffman.Strict.Improvement.CappedMinimumPassage
