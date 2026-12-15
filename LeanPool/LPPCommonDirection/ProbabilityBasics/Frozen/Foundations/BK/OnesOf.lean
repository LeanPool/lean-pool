/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import Mathlib.Data.Fintype.Basic

/-!
# Ones of

`K(ω)`: the coordinates where `ω` equals `1` (here `true`).
-/

@[expose] public section

namespace ProbabilityBasics.BK

variable {n : ℕ}

/-- `K(ω)`: the coordinates where `ω` equals `1` (here `true`). -/
def onesOf (ω : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i => ω i = true

end ProbabilityBasics.BK
