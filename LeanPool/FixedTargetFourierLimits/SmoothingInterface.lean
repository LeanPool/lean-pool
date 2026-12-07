/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Choose.Sum

/-!
C153 v0.11, Appendix D.1, Eq. (D2), printed page 10.
The first statement is the cross-multiplied score identity for a zero-extended
binomial mass. The second gives the full second-difference L¹ bound for
an interior Bernoulli parameter.
-/

@[expose] public section

noncomputable section
open scoped BigOperators
namespace C153VenueSmoothing

/-- Actual binomial mass, extended by zero outside `0,...,n`. -/
def binMass (n : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n-k)

/-- Backward shift of a nonnegative-lattice mass; negative positions have zero mass. -/
def backShift (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | j+1 => f j

/-- The numerator of the DRE22 second-difference score, with `n=k+2`. -/
def secondScore (n : ℕ) (p : ℝ) (j : ℕ) : ℝ :=
  ((n : ℝ)*p-j)^2 + (1-2*p)*((n : ℝ)*p-j) - n*p*(1-p)

/-- The actual second finite difference, with the boundary convention explicit. -/
def secondDiff (n : ℕ) (p : ℝ) (j : ℕ) : ℝ :=
  binMass n p j - 2*backShift (binMass n p) j + backShift (backShift (binMass n p)) j

/-- The complete L1 norm of the actual second difference; its support is 0,...,n+2. -/
def secondDiffL1 (n : ℕ) (p : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n+3), |secondDiff n p j|

end C153VenueSmoothing
