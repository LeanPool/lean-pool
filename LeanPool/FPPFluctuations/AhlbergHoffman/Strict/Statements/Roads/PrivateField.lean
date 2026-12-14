/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
public import Mathlib.Probability.HasLaw
public import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.ToPlane
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# `PrivateField`

Author-approved statement surface (S2); theorem goals remain unproved.
Source: proof.md:270; R415 roads-and-gauges.tex:139-160 (private product inputs).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict

/-- A countable private product field with spatial locations and covariant type labels.
The sample space and all coordinate laws are data; no uniform-law restriction is imposed. -/
structure PrivateField where
  /-- Sites indexing the auxiliary independent samples. -/
  Index : Type
  /-- Space in which one auxiliary sample takes values. -/
  Sample : Type
  countable_index : Countable Index
  /-- Measurable structure on the auxiliary sample space. -/
  sampleMeasurable : MeasurableSpace Sample
  /-- Distribution of the auxiliary sample at each index. -/
  law : Index → @Measure Sample sampleMeasurable
  probability : ∀ i, @IsProbabilityMeasure Sample sampleMeasurable (law i)
  /-- Planar location assigned to each auxiliary index. -/
  location : Index → Plane
  /-- Permutation of the indices induced by lattice translation. -/
  shift : (ℤ × ℤ) → Equiv.Perm Index
  shift_zero : shift 0 = Equiv.refl Index
  shift_add : ∀ z w i, shift (z + w) i = shift z (shift w i)
  location_shift : ∀ z i, location (shift z i) = location i + toPlane z
  law_shift : ∀ z i, law (shift z i) = law i

-- FROZEN_ANCHOR_SUFFIX_BEGIN
end AhlbergHoffman.Strict
-- FROZEN_ANCHOR_SUFFIX_END
