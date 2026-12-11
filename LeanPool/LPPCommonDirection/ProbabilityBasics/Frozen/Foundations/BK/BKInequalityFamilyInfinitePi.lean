/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.ProbabilityBasics.Full.Foundations.BKInequalityFamilyInfinitePi
public import LeanPool.LPPCommonDirection.ProbabilityBasics.Frozen.Foundations.BK.DisjointOccurrence
public import Mathlib.Order.UpperLower.Basic
public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Order.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

/-! # BK inequality family infinite pi -/

@[expose] public section

open MeasureTheory

namespace ProbabilityBasics.BK

variable {ι : Type*} {E : ι → Type*}
  [∀ i, MeasurableSpace (E i)] [∀ i, LinearOrder (E i)] [∀ i, TopologicalSpace (E i)]
  [∀ i, OrderTopology (E i)] [∀ i, SecondCountableTopology (E i)] [∀ i, BorelSpace (E i)]
  (μ : ∀ i, Measure (E i)) [∀ i, IsProbabilityMeasure (μ i)]

/-- **BK inequality for a finite family, countably many coordinates.** -/
theorem bk_inequality_family_infinitePi [Countable ι] {J : Type*} [Fintype J]
    {A : J → Set (∀ i, E i)}
    (hAm : ∀ j, MeasurableSet (A j)) (hA : ∀ j, IsUpperSet (A j)) :
    Measure.infinitePi μ (disjointOccurrence A) ≤ ∏ j, Measure.infinitePi μ (A j) := by
  exact ProbabilityBasics.Full.bk_inequality_family_infinitePi hAm hA

end ProbabilityBasics.BK
