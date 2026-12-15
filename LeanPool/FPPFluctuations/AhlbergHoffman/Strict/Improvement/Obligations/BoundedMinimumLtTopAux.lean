/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsIIDWeights
public import LeanPool.FPPLimitShape.AhlbergHoffman.Infra.Shape.Cylinder
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.PathMinimum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Helpers for `boundedMinimum_lt_top`

Source: Part V, Section 1, Proposition 2.3 and (2.3). A fixed walk has finite expected cost when the
one-edge law has a finite first
moment, and a finite moment of order `p > 1` gives the finite first moment (`t ≤ 1 + t ^ p`).

* `lintegral_id_lt_top`: `∫⁻ t, t ∂F < ∞` from the moment of order `p > 1`.
* `lintegral_weight_lt_top`: the weight of a fixed edge has finite expected value.
* `lintegral_walkCost_lt_top`: the cost of a fixed walk has finite expected value.
* `lintegral_boundedMinimum_lt_top`: the bounded-length minimum has finite expected value when some
simple path of
  at most `L` steps joins the two points.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement.BoundedMinimumLtTopAux

/-- A finite moment of order `p > 1` gives a finite first moment. -/
theorem lintegral_id_lt_top (F : Measure ℝ≥0) [IsProbabilityMeasure F] (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞) : ∫⁻ t, (t : ℝ≥0∞) ∂F < ∞ := by
  have hle : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ 1 + (t : ℝ≥0∞) ^ p := fun t => by
    rcases le_total (t : ℝ≥0∞) 1 with h | h
    · exact h.trans le_self_add
    · calc (t : ℝ≥0∞) = (t : ℝ≥0∞) ^ (1 : ℝ) := (ENNReal.rpow_one _).symm
        _ ≤ (t : ℝ≥0∞) ^ p := ENNReal.rpow_le_rpow_of_exponent_le h hp.le
        _ ≤ 1 + (t : ℝ≥0∞) ^ p := le_add_self
  refine lt_of_le_of_lt (lintegral_mono hle) ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
  exact ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, hMoment⟩

/-- The weight of a fixed edge has finite expected value. -/
theorem lintegral_weight_lt_top {P : Measure Config} {F : Measure ℝ≥0} (hPF : IsIIDWeights P F)
    (hF : ∫⁻ t, (t : ℝ≥0∞) ∂F < ∞) (e : Edge) : ∫⁻ ω, ((ω e : ℝ≥0) : ℝ≥0∞) ∂P < ∞ := by
  have h := (hPF.2 e).lintegral_comp (f := fun t : ℝ≥0 =>
    (t : ℝ≥0∞)) measurable_id.coe_nnreal_ennreal.aemeasurable
  exact h ▸ hF

/-- The cost of a fixed walk has finite expected value. -/
theorem lintegral_walkCost_lt_top {P : Measure Config} {F : Measure ℝ≥0} (hPF : IsIIDWeights P F)
    (hF : ∫⁻ t, (t : ℝ≥0∞) ∂F < ∞) {u v : ℤ × ℤ} (γ : grid.Walk u v) :
    ∫⁻ ω, ((walkCost ω γ : ℝ≥0) : ℝ≥0∞) ∂P < ∞ := by
  induction γ with
  | nil => simp [AhlbergHoffman.Shape.walkCost_nil]
  | @cons u v w h p ih =>
    simp only [AhlbergHoffman.Shape.walkCost_cons, ENNReal.coe_add]
    rw [lintegral_add_left (measurable_pi_apply (⟨s(u, v), h⟩ : Edge)).coe_nnreal_ennreal]
    exact ENNReal.add_lt_top.2 ⟨lintegral_weight_lt_top hPF hF _, ih⟩

/-- The bounded-length minimum has finite expected value when some simple path of at most `L` steps
joins the
two points: it is at most the cost of that path, a fixed finite sum of weights. -/
theorem lintegral_boundedMinimum_lt_top {P : Measure Config} {F : Measure ℝ≥0} (hPF : IsIIDWeights P
F)
    (hF : ∫⁻ t, (t : ℝ≥0∞) ∂F < ∞) {x y : ℤ × ℤ} {L : ℕ}
    (hne : (boundedPaths x y L).Nonempty) : ∫⁻ ω, boundedMinimum ω x y L ∂P < ∞ := by
  obtain ⟨γ, hγ⟩ := hne
  exact lt_of_le_of_lt (lintegral_mono fun ω => boundedMinimum_le_walkCost ω hγ)
    (lintegral_walkCost_lt_top hPF hF γ)

end AhlbergHoffman.Strict.Improvement.BoundedMinimumLtTopAux
