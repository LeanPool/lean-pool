/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.Frozen.StrongExistence.Definitions.TimeSet

/-!
# Time index

Index the fixed-domain path by the time associated with a source tilt.
-/

@[expose] public section
open MeasureTheory Filter LPPDifferentiability LPP.Busemann
open scoped ENNReal Topology
namespace LPP.Busemann

/-- Index the fixed-domain path by the time associated with a source tilt. -/
def timeIndex (μ : Measure ℝ)
    (h : CoalescingTilt μ) : {t : ℝ // t ∈ timeSet μ} :=
  ⟨h.val.1 - h.val.2, ⟨h, rfl⟩⟩

end LPP.Busemann
