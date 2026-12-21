/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
public import Mathlib.Probability.HasLaw
public import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Scale
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Statements.Roads.WalkPoint
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Statements.Roads.CutParameter
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.WalkCost
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Roads.Interpolation

/-!
# Tilted excess of walk portions

Source: Part V, Section 3.1 and (3.2) (`eq:fb-defect`) and Part V, Section 4 (signed trips). For a
physical walk `γ : x → y`,
`Q_n(γ) = τ(γ) - n λ_n h(y - x)` with `x, y` in scaled space; in microscopic coordinates this is
`τ(γ) - λ_n h(y - x)`. On a parametrized walk the portion between occurrence coordinates `a ≤ b`
pays the occurrence
fractions of its edges (`fractionalOccurrenceCost`, which charges repeated and partial traversals
separately; the same
formula as `Roads.fractionalOccurrenceCost`, restated here so that Core does not import the old road
stack).
A signed portion with `a > b` has the negated excess of `[b, a]` ("reversing the arguments negates
the signed cost",
Part V, Section 8.1).
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement

/-- The raw cost of the portion of `p` between occurrence coordinates `a ≤ b`: the edge occurrence
`k` (from `p.1.1 k`
to `p.1.1 (k + 1)`, with occurrence label `p.2.1 k`) pays its weight times the length of `[a,
  b] ∩ [k, k + 1]`
(Part V, (3.2), with the fractional occurrence convention of the frozen period cost). The formula
  is that of
`Roads.fractionalOccurrenceCost`. -/
noncomputable def fractionalOccurrenceCost (ω : Config) (p : ParametrizedWalk) (a b : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc ⌊a⌋ ⌈b⌉, Roads.occurrenceOverlap a b k *
    (ω ⟨s(p.val.1 k, p.val.1 (k + 1)), p.property.1 k⟩ : ℝ)

/-- `Q_n` of the portion of `p` between occurrence coordinates `a ≤ b` (Part V, (3.2)). -/
noncomputable def forwardExcess (h : Plane →L[ℝ] ℝ) (n : ℕ+) (ω : Config) (p : ParametrizedWalk)
    (a b : ℝ) : ℝ :=
  fractionalOccurrenceCost ω p a b - tilt n * h (walkPoint p b - walkPoint p a)

/-- The signed excess between occurrence coordinates `a` and `b` in either order (Part V, Sections 4
and 8.1).
-/
noncomputable def signedExcess (h : Plane →L[ℝ] ℝ) (n : ℕ+) (ω : Config) (p : ParametrizedWalk)
    (a b : ℝ) : ℝ :=
  if a ≤ b then forwardExcess h n ω p a b else -forwardExcess h n ω p b a

/-- `Q_n(γ[i, i+1])`: the excess of the period between the first cuts at levels `i` and `i + 1`
(Part V, Definition 3.2 and Lemma 3.3).
-/
noncomputable def periodExcess (h : Plane →L[ℝ] ℝ) (n : ℕ+) (ω : Config) (p : ParametrizedWalk)
    (i : ℤ) : ℝ :=
  forwardExcess h n ω p (cutParameter p i) (cutParameter p (i + 1))

/-- `Q_n(γ)` of a finite lattice walk `γ : x → y` (Part V, (3.2)). -/
noncomputable def walkExcess (h : Plane →L[ℝ] ℝ) (n : ℕ+) (ω : Config) {x y : ℤ × ℤ}
    (γ : grid.Walk x y) : ℝ :=
  (walkCost ω γ : ℝ) - tilt n * h (toPlane y - toPlane x)

end AhlbergHoffman.Strict.Improvement
