/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.ProbabilityBasics.Frozen.Foundations.BK.IsWitnessSet
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Disjoint

/-!
# Disjoint occurrence

Disjoint occurrence of a family `A j`: pairwise disjoint finite sets of coordinates witness the
events `A j` respectively.
-/

@[expose] public section

namespace ProbabilityBasics.BK

variable {ι : Type*} {E : ι → Type*}

/-- Disjoint occurrence of a family `A j`: pairwise disjoint finite sets of
coordinates witness the events `A j` respectively. -/
def disjointOccurrence {J : Type*} (A : J → Set (∀ i, E i)) : Set (∀ i, E i) :=
  {ω | ∃ K : J → Finset ι, Pairwise (fun j l => Disjoint (K j) (K l)) ∧
    ∀ j, IsWitnessSet (A j) (K j : Set ι) ω}

end ProbabilityBasics.BK
