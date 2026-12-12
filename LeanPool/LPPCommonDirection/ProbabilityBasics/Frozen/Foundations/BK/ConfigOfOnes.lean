/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import Mathlib.Data.Fintype.Basic

/-!
# Config of ones

The configuration `ω'` determined by `K(ω') = K`.
-/

@[expose] public section

namespace ProbabilityBasics.BK

variable {n : ℕ}

/-- The configuration `ω'` determined by `K(ω') = K`. -/
def configOfOnes (K : Finset (Fin n)) : Fin n → Bool :=
  fun i => decide (i ∈ K)

end ProbabilityBasics.BK
