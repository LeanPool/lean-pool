/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FixedTargetFourierLimits.SmoothingInterface
public import LeanPool.FixedTargetFourierLimits.TVSecondDifference

/-! Solution Smoothing for the selected C153 scope. -/

@[expose] public section

noncomputable section
namespace C153VenueSmoothing

theorem binMass_second_score_identity (n j : ℕ) (p : ℝ) :
    (n+2 : ℝ)*(n+1)*(p*(1-p))^2 * secondDiff n p j =
      binMass (n+2) p j * secondScore (n+2) p j := by
  exact CXS61Lean3.TV.binMass_second_score_identity n j p

theorem secondDiffL1_bound (n : ℕ) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    secondDiffL1 n p ≤ Real.sqrt 2 / ((n+1 : ℝ)*p*(1-p)) := by
  exact CXS61Lean3.TV.secondDiffL1_bound n hp hp1

end C153VenueSmoothing
