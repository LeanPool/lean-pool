/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.Frozen.StrongExistence.Definitions.EvalPlus

/-!
# Time set

The times obtained by subtracting the second tilt coordinate from the first on H.
-/

@[expose] public section
open MeasureTheory Filter LPPDifferentiability LPP.Busemann
open scoped ENNReal Topology
namespace LPP.Busemann

/-- The times obtained by subtracting the second tilt coordinate from the first on H. -/
def timeSet (μ : Measure ℝ) : Set ℝ :=
  {t | ∃ h : CoalescingTilt μ, t = h.val.1 - h.val.2}

end LPP.Busemann
