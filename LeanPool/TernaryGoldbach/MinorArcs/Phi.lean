/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Helfgott.Defs
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! # Integrability of the Gaussian weight `φ(w) = w² e^{-w²/2}` -/

@[expose] public section

open Real MeasureTheory

namespace TernaryGoldbach.MinorArcs

open TernaryGoldbach.Helfgott (phi)

theorem integrable_phi : Integrable phi := by
  have := integrable_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num) (s := 2) (by norm_num)
  refine this.congr (Filter.Eventually.of_forall fun t => ?_)
  simp only [phi, Real.rpow_two]
  ring_nf

theorem phi_nonneg (t : ℝ) : 0 ≤ phi t := by unfold phi; positivity

end TernaryGoldbach.MinorArcs
