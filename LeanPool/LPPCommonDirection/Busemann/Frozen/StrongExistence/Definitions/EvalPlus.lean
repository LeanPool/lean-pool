/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.Frozen.StrongExistence.Definitions.EvalMinus

/-!
# Eval plus

Read the plus trace at a time in the domain.
-/

@[expose] public section
open MeasureTheory Filter LPPDifferentiability LPP.Busemann
open scoped ENNReal Topology
namespace LPP.Busemann

/-- Read the plus trace at a time in the domain. -/
def evalPlus {S : Set ℝ} {J : Type*} (f : PairedSkorokhodPath S J)
    (t : {u : ℝ // u ∈ S}) : J → ℝ :=
  f.val.2 t

end LPP.Busemann
