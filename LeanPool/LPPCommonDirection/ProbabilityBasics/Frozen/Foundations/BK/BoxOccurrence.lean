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
# Box occurrence

Disjoint occurrence `A □ B`: two disjoint finite sets of coordinates witness `A` and `B`
respectively.
-/

@[expose] public section

namespace ProbabilityBasics.BK

variable {ι : Type*} {E : ι → Type*}

/-- Disjoint occurrence `A □ B`: two disjoint finite sets of coordinates
witness `A` and `B` respectively. -/
def boxOccurrence (A B : Set (∀ i, E i)) : Set (∀ i, E i) :=
  {ω | ∃ K L : Finset ι, Disjoint K L ∧
    IsWitnessSet A (K : Set ι) ω ∧ IsWitnessSet B (L : Set ι) ω}

end ProbabilityBasics.BK
