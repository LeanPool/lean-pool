/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.LPP_Foundations.Frozen.Model.Environment
public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.FiniteEdgeStep
public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.OutsideIndex

/-!
# Outside weights and cocycle increments

The outside weights and cocycle unit increments, in a single array.
-/

@[expose] public section

open LPPDifferentiability

namespace LPP.Busemann

/-- The outside weights and cocycle unit increments, in a single array. -/
def outsideWeightsAndCocycleIncrements {Ω : Type*} (weights : Ω → Environment)
    (B : Lattice → Lattice → Ω → ℝ) (V : Finset Lattice) :
    Ω → (OutsideIndex V → ℝ) :=
  fun ω j => match j with
    | .inl x => weights ω x.val
    | .inr (y, i) => B y.val (y.val + finiteEdgeStep i) ω

end LPP.Busemann
