/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Factorial.Basic

/-! The signed Poisson coefficient and the falling-product binomial coefficient. -/

@[expose] public section

open scoped BigOperators

namespace KPZDirectedLandscape.TASEP

/-- One-sided exponential coefficient, including the zero coefficient at negative indices. -/
noncomputable def poissonCoeff (t : ℝ) (d : ℤ) : ℝ :=
  if 0 ≤ d then Real.exp (-t) * t ^ d.toNat / (d.toNat.factorial : ℝ) else 0

/-- Polynomial binomial coefficient at an arbitrary integer, with falling factorial convention. -/
noncomputable def polyChoose (d : ℤ) (j : ℕ) : ℝ :=
  (∏ i ∈ Finset.range j, ((d : ℝ) - i)) / (j.factorial : ℝ)

end KPZDirectedLandscape.TASEP
