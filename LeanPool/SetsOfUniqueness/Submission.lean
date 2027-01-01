/-
Copyright (c) 2026 Peter Burton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Burton
-/
module

public import LeanPool.SetsOfUniqueness.InteriorSolution
public import LeanPool.SetsOfUniqueness.UnionSolution
meta import LeanPoolLinters.Challenge

/-! # The Interior and Union Problems for sets of uniqueness -/

challenge_pair

open SetsOfUniqueness MeasureTheory

/-- A set is a set of uniqueness if all its closed subsets are. -/
public theorem isSetOfUniqueness_of_forall_isClosed_subset :
    ∀ (P : Set 𝕋), (∀ F : Set 𝕋, IsClosed F → F ⊆ P → IsSetOfUniqueness F) →
      IsSetOfUniqueness P :=
  SetsOfUniqueness.isSetOfUniqueness_of_forall_isClosed_subset

/-- Countable unions of Borel sets of uniqueness are sets of uniqueness. -/
public theorem isSetOfUniqueness_iUnion_of_borel :
    ∀ (E : ℕ → Set 𝕋), (∀ n, MeasurableSet[borel 𝕋] (E n)) →
      (∀ n, IsSetOfUniqueness (E n)) → IsSetOfUniqueness (⋃ n, E n) :=
  SetsOfUniqueness.isSetOfUniqueness_iUnion_of_borel

/-- An arbitrary set of uniqueness can be adjoined to the Borel union. -/
public theorem isSetOfUniqueness_union_iUnion_of_borel :
    ∀ (E₀ : Set Uniq.𝕋), Uniq.IsSetOfUniqueness E₀ →
      ∀ (E : ℕ → Set Uniq.𝕋), (∀ n, MeasurableSet[borel Uniq.𝕋] (E n)) →
      (∀ n, Uniq.IsSetOfUniqueness (E n)) → Uniq.IsSetOfUniqueness (E₀ ∪ ⋃ n, E n) :=
  Uniq.isSetOfUniqueness_union_iUnion_of_borel
