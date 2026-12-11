/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.LPP_Foundations.Frozen.Model.Lattice
public import Mathlib.Data.Finset.Basic

/-!
# Outside lower orthants

Sites outside every lower orthant rooted at a site of `V`.
-/

@[expose] public section

open LPPDifferentiability

namespace LPP.Busemann

/-- Sites outside every lower orthant rooted at a site of `V`. -/
def outsideLowerOrthants (V : Finset Lattice) : Set Lattice :=
  {y | ∀ x ∈ V, ¬ y ≤ x}

end LPP.Busemann
