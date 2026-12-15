/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FixedTargetFourierLimits.TVSecondDifference

/-!
Binomial smoothing definitions used in C153 v0.11, Appendix D.1, Eq. (D2), printed page 10.
-/

@[expose] public section

noncomputable section
namespace C153VenueSmoothing

/-- Actual binomial mass, extended by zero outside `0,...,n`. -/
abbrev binMass (n : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  CXS61Lean3.TV.binMass n p k

/-- Backward shift of a nonnegative-lattice mass; negative positions have zero mass. -/
abbrev backShift (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => CXS61Lean3.TV.backShift f 0
  | j+1 => CXS61Lean3.TV.backShift f (j+1)

/-- The numerator of the DRE22 second-difference score, with `n=k+2`. -/
abbrev secondScore (n : ℕ) (p : ℝ) (j : ℕ) : ℝ :=
  CXS61Lean3.TV.secondScore n p j

/-- The actual second finite difference, with the boundary convention explicit. -/
abbrev secondDiff (n : ℕ) (p : ℝ) (j : ℕ) : ℝ :=
  CXS61Lean3.TV.secondDiff n p j

/-- The complete L1 norm of the actual second difference; its support is 0,...,n+2. -/
abbrev secondDiffL1 (n : ℕ) (p : ℝ) : ℝ :=
  CXS61Lean3.TV.secondDiffL1 n p

end C153VenueSmoothing
