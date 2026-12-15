/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import Mathlib.Data.Set.Defs

/-!
# Agreement cylinder

van den Berg–Kesten's cylinder `C(K, ω)`: the configurations that agree with `ω` at every
coordinate in `K`.
-/

@[expose] public section

namespace ProbabilityBasics.BK

variable {ι : Type*} {E : ι → Type*}

/-- van den Berg–Kesten's cylinder `C(K, ω)`: the configurations that agree
with `ω` at every coordinate in `K`. -/
def agreementCylinder (K : Set ι) (ω : ∀ i, E i) : Set (∀ i, E i) :=
  {ω' | ∀ i ∈ K, ω' i = ω i}

end ProbabilityBasics.BK
