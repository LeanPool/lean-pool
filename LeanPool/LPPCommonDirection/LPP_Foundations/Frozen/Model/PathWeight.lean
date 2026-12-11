/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.LPP_Foundations.Frozen.Model.Environment
public import LeanPool.LPPCommonDirection.LPP_Foundations.Frozen.Model.Path
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Path weight

Collect every vertex except the terminal vertex.
-/

@[expose] public section

open scoped BigOperators

namespace LPPDifferentiability

/-- Collect every vertex except the terminal vertex. -/
noncomputable def pathWeight (ω : Environment) {u : Lattice} {d : ℕ × ℕ}
    (p : Path u d) : ℝ := ∑ i : Fin (d.1 + d.2), ω (p.vertex i.castSucc)

end LPPDifferentiability
