/-
Copyright (c) 2026 Peter Burton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Burton
-/
module

public import Mathlib.Analysis.Fourier.AddCircle

/-!
# The definitions of the two statement files, for the two solution files

The same block as in `InteriorChallenge.lean` and `UnionChallenge.lean`, in the same namespace. This
file has the same single import as they have. That matters: with all of Mathlib loaded, Lean finds
the topology of `ℂ` by another path, and the definition is then no longer literally the same term.
-/

@[expose] public section

namespace SetsOfUniqueness

open Filter Topology

/-- The circle `ℝ / 2πℤ`. -/
abbrev 𝕋 : Type := AddCircle (2 * Real.pi)

/-- The `N`-th symmetric partial sum `∑_{|n| ≤ N} c n * exp (i n x)` of the trigonometric series
with the coefficients `c`. -/
noncomputable def partialSum (c : ℤ → ℂ) (N : ℕ) (x : 𝕋) : ℂ :=
  ∑ n ∈ Finset.Icc (-(N : ℤ)) N, c n * AddCircle.fourier n x

/-- `P` is a *set of uniqueness*: a trigonometric series whose symmetric partial sums converge to
`0` at every point outside `P` has only zero coefficients. -/
def IsSetOfUniqueness (P : Set 𝕋) : Prop :=
  ∀ c : ℤ → ℂ, (∀ x ∉ P, Tendsto (fun N : ℕ => partialSum c N x) atTop (𝓝 0)) → c = 0

end SetsOfUniqueness
