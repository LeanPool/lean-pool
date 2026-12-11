/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.FiniteBusemannEdge
public import LeanPool.LPPCommonDirection.LPP_Foundations.Frozen.Model.Environment

/-!
# Finite Busemann array at shared horizon

Every coordinate uses the same one-based horizon selected by the single Fin input.
-/

@[expose] public section

open LPPDifferentiability

namespace LPP.Busemann

/-- Every coordinate uses the same one-based horizon selected by the single Fin input. -/
noncomputable def finiteBusemannArrayAtSharedHorizon (n : ℕ)
    (h : ℕ → ℝ × ℝ) (p : Environment × Fin (n + 1)) :
    ℕ → Lattice → Fin 2 → ℝ :=
  fun j x i => finiteBusemannEdge p.1 (h j) x ((p.2.val + 1 : ℕ) : ℤ) i

end LPP.Busemann
