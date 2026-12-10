/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.CardinalityTransfers
public import LeanPool.TopologyByExample.Theorems.RealCardinalities
public import LeanPool.TopologyByExample.Spaces.AlexandroffSquare
public import LeanPool.TopologyByExample.Spaces.LexicographicSquare
public import LeanPool.TopologyByExample.Spaces.CofiniteLeftRayOmegaOne
public import LeanPool.TopologyByExample.Spaces.LeftRay
public import LeanPool.TopologyByExample.Spaces.InterlockingInterval

/-!
# Upper cardinal bounds for retopologized ordinal and real spaces

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
open Cardinal Topology
namespace TopologyByExample.CardinalityBoundCoverage

/-- A subtype of the real line has cardinality at most continuum. -/
theorem real_subtype (s : Set ℝ) : CardinalityAtMostTwoToContinuum s := by
  exact ((mk_set_le s).trans_eq mk_real).trans (cantor 𝔠).le

/-- The Alexandroff square has continuum cardinality. -/
theorem alexandroffSquare : CardinalityContinuum AlexandroffSquare := by
  change #(unitInterval × unitInterval) = 𝔠
  rw [mk_prod, lift_id, mk_unitInterval, continuum_mul_self]

/-- The lexicographic square has continuum cardinality. -/
theorem lexicographicSquare : CardinalityContinuum LexicographicSquare := by
  change #(unitInterval × unitInterval) = 𝔠
  rw [mk_prod, lift_id, mk_unitInterval, continuum_mul_self]

/-- The cofinite left-ray topology has ordinal cardinality. -/
theorem cofiniteLeftRay : CardinalityAtMostTwoToContinuum CofiniteLeftRayOmegaOne :=
  omegaOne_cardinalityAtMostTwoToContinuum

/-- The left-ray topology has ordinal cardinality. -/
theorem leftRay : CardinalityAtMostTwoToContinuum LeftRay := by
  change #(WithLowerSet OmegaOne) ≤ 2 ^ 𝔠
  exact omegaOne_cardinalityAtMostTwoToContinuum

/-- The interlocking-interval carrier is a subset of the real line. -/
theorem interlockingInterval : CardinalityAtMostTwoToContinuum InterlockingInterval :=
  real_subtype {x : ℝ | 0 < x ∧ ∀ n : ℤ, x ≠ n}

/-- The right-order ordinal topology has ordinal cardinality. -/
theorem rightOrderOmegaOne : CardinalityAtMostTwoToContinuum (WithUpper OmegaOne) :=
  omegaOne_cardinalityAtMostTwoToContinuum

/-- The closed-ray ordinal topology has ordinal cardinality. -/
theorem closedRayOmegaOne : CardinalityAtMostTwoToContinuum (WithUpperSet OmegaOne) :=
  omegaOne_cardinalityAtMostTwoToContinuum

end TopologyByExample.CardinalityBoundCoverage
