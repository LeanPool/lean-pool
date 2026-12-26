/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.OrderedPassage
public import LeanPool.LPPCommonDirection.LPP_Foundations.Frozen.Model.Environment
public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.LatticeEndpoint
public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.FiniteEdgeStep

/-!
# Passage difference on tail

The finite passage difference on a tail where both source passages are defined.
-/

@[expose] public section

open LPPDifferentiability

namespace LPP.Busemann

/-- The finite passage difference on a tail where both source passages are defined. -/
noncomputable def passageDifferenceOnTail
    (ω : Environment) (x : Lattice) (i : Fin 2) (v : ℕ → ℕ × ℕ)
    (N : ℕ)
    (hreach : ∀ n : ℕ, N ≤ n →
      x ≤ latticeEndpoint (v n) ∧ x + finiteEdgeStep i ≤ latticeEndpoint (v n)) :
    {n : ℕ // N ≤ n} → ℝ :=
  fun n =>
    orderedPassage ω
      ⟨(x, latticeEndpoint (v n.val)), (hreach n.val n.property).1⟩ -
    orderedPassage ω
      ⟨(x + finiteEdgeStep i, latticeEndpoint (v n.val)), (hreach n.val n.property).2⟩

end LPP.Busemann
