/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.ForwardMeasurable

/-!
# Strong field

The full two-branch process field indexed by the source tilt set.
-/

@[expose] public section
open MeasureTheory Filter LPPDifferentiability LPP.Busemann
open scoped ENNReal Topology
namespace LPP.Busemann

/-- The full two-branch process field indexed by the source tilt set. -/
abbrev StrongField (μ : Measure ℝ) :=
  CoalescingTilt μ → Lattice → Lattice → Environment → ℝ

end LPP.Busemann
