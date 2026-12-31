/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Calibration.Factor
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Statements.Roads.FlatFace

/-! # The calibration lemma under a moment hypothesis

Whole-box finite potentials give the conclusion for every dominated linear form, and hence for
the support form of the flat face. No atomlessness or shape smoothness is assumed.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Calibration

theorem minEdge_sq_integral_lt_top {P : Measure Config} [IsProbabilityMeasure P]
    {F : Measure ℝ≥0} (hPF : IsIIDWeights P F)
    (p : ℝ) (hp : 1 < p) (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞) :
    ∫⁻ ω, (Shape.minEdge ω : ℝ≥0∞) ^ 2 ∂P < ∞ := by
  apply (Providers.StageA.lintegral_sq_minEdge_le_moment P F hPF p hp).trans_lt
  have hden : ENNReal.ofReal (4 * p - 2) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by linarith only [hp])).ne'
  have hnum : 2 * (∫⁻ t, (t : ℝ≥0∞) ^ p ∂F) ^ 4 < ∞ :=
    ENNReal.mul_lt_top (by norm_num) (ENNReal.pow_lt_top hMoment)
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, ENNReal.div_lt_top hnum.ne hden⟩

/-- **The calibration**: a dominated cocycle with prescribed mean, with all countable identities
simultaneous and the actual shape norm retained. The whole-box construction also covers dominated
  forms which
do not touch the norm ball. -/
theorem exists_calibration_of_moment {P : Measure Config} [IsProbabilityMeasure P]
    {F : Measure ℝ≥0} [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    (p : ℝ) (hp : 1 < p) (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ)
    (h : Plane →L[ℝ] ℝ) (hdom : ∀ x, h x ≤ μ.val x) :
    ∃ B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ, IsCalibration P h B :=
  exists_calibration hPF (minEdge_sq_integral_lt_top hPF p hp hMoment) hμ h hdom

theorem exists_flatFace_calibration {P : Measure Config} [IsProbabilityMeasure P]
    {F : Measure ℝ≥0} [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    (p : ℝ) (hp : 1 < p) (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) (f : FlatFace μ) :
    ∃ B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ, IsCalibration P f.h B :=
  exists_calibration_of_moment hPF p hp hMoment hμ f.h f.dominated

end AhlbergHoffman.Strict.Calibration
