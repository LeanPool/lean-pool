/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
module

public import Mathlib.Basic.Real.Basic

/-!
# Lattice

Integer sites, with coordinatewise addition and order.
-/

@[expose] public section

namespace LPPDifferentiability

/-- Integer sites, with coordinatewise addition and order. -/
abbrev Lattice := ℤ × ℤ

end LPPDifferentiability
