/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality

/-!
# The smooth critical Sobolev inequality

This file proves `PLaplace.smooth_sobolev_eLpNorm`, the Gagliardo–Nirenberg–Sobolev inequality
for compactly supported `C¹` real functions on `Fin n → ℝ` (sup norm, Lebesgue measure), with
Mathlib's constant `MeasureTheory.SNormLESNormFDerivOfEqConst` and the operator norm of `fderiv`.
It is the direct specialization of Mathlib's `MeasureTheory.eLpNorm_le_eLpNorm_fderiv_of_eq`
at `E = Fin n → ℝ`, `F = ℝ`, `μ = volume`.
-/

public section

open MeasureTheory

namespace PLaplace

/-- Gagliardo–Nirenberg–Sobolev for compactly supported `C¹` real functions on coordinate space,
with Mathlib's constant and the operator norm of `fderiv` (Mathlib
`MeasureTheory.eLpNorm_le_eLpNorm_fderiv_of_eq`). -/
theorem smooth_sobolev_eLpNorm {n : ℕ} {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) {a b : NNReal} (ha : 1 ≤ a)
    (hn : 0 < Module.finrank ℝ (Fin n → ℝ))
    (hab : (b : ℝ)⁻¹ = (a : ℝ)⁻¹ - (Module.finrank ℝ (Fin n → ℝ) : ℝ)⁻¹) :
    eLpNorm φ (b : ENNReal) volume ≤
      (SNormLESNormFDerivOfEqConst ℝ (volume : Measure (Fin n → ℝ)) (a : ℝ) : ENNReal) *
        eLpNorm (fderiv ℝ φ) (a : ENNReal) volume := by
  exact eLpNorm_le_eLpNorm_fderiv_of_eq (μ := volume) hφ hc ha hn hab

end PLaplace

end
