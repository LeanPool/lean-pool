/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.LPP_Foundations.Frozen.Model.Path

/-!
# Is prefix

`σ` is the initial segment of `π`, Section 6.2: all prefix vertices agree.
-/

@[expose] public section

open LPPDifferentiability

namespace LPP.NoThreeGeodesics

/-- `σ` is the initial segment of `π`, Section 6.2: all prefix vertices agree. -/
def IsPrefix {u : Lattice} {d : ℕ × ℕ} (σ : Path u d) (π : ℕ → Lattice) : Prop :=
  ∀ k : Fin (d.1 + d.2 + 1), π k.val = σ.vertex k

end LPP.NoThreeGeodesics
