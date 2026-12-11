/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.ProbabilityBasics.Frozen.Foundations.BK.AgreementCylinder
public import Mathlib.Data.Set.Defs

/-!
# Is witness set

The coordinates in `K` witness the event `A` at `ω`: every configuration that agrees with `ω`
on `K` lies in `A`.
-/

@[expose] public section

namespace ProbabilityBasics.BK

variable {ι : Type*} {E : ι → Type*}

/-- The coordinates in `K` witness the event `A` at `ω`: every configuration
that agrees with `ω` on `K` lies in `A`. -/
def IsWitnessSet (A : Set (∀ i, E i)) (K : Set ι) (ω : ∀ i, E i) : Prop :=
  agreementCylinder K ω ⊆ A

end ProbabilityBasics.BK
