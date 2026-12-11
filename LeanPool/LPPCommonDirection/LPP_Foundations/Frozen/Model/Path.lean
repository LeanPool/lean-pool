/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.LPP_Foundations.Frozen.Model.Lattice

/-!
# Path

A finite up-right path from u to u + d.
-/

@[expose] public section

namespace LPPDifferentiability

/-- A finite up-right path from u to u + d. Local time k has absolute level level(u) + k. -/
structure Path (u : Lattice) (d : ℕ × ℕ) where
  /-- The indexed vertices of the path, in their order of traversal. -/
  vertex : Fin (d.1 + d.2 + 1) → Lattice
  start : vertex 0 = u
  finish : vertex (Fin.last (d.1 + d.2)) = u + ((d.1 : ℤ), (d.2 : ℤ))
  step : ∀ i : Fin (d.1 + d.2),
    vertex i.succ = vertex i.castSucc + (1, 0) ∨
    vertex i.succ = vertex i.castSucc + (0, 1)

end LPPDifferentiability
