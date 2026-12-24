/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! The finite Newton formula for the signed Poisson moment. -/

@[expose] public section

open scoped BigOperators

namespace KPZDirectedLandscape.TASEP

/-- Poisson moment of the degree-at-most-d Newton interpolating polynomial
of f at x, x+1, ..., x+d. The parameter is signed. -/
noncomputable def newtonPoisson (d : ℕ) (t : ℝ) (f : ℤ → ℝ) (x : ℤ) : ℝ :=
  ∑ j ∈ Finset.range (d + 1), (t ^ j / (j.factorial : ℝ)) *
    (∑ i ∈ Finset.range (j + 1),
      (-1 : ℝ) ^ (j - i) * (j.choose i : ℝ) * f (x + i))

end KPZDirectedLandscape.TASEP
