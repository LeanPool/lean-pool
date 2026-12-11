/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.Frozen.StrongExistence.Definitions.StrongField

/-!
# Branch agreement

For each tilt, the two branches agree almost surely at every pair of lattice points; source
lines 631–635.
-/

@[expose] public section
open MeasureTheory Filter LPPDifferentiability LPP.Busemann
open scoped ENNReal Topology
namespace LPP.Busemann

/-- For each tilt, the two branches agree almost surely at every pair of lattice points; source
lines 631–635. -/
def BranchAgreement (μ : Measure ℝ)
    (Bm Bp : StrongField μ) : Prop :=
  ∀ h : CoalescingTilt μ, ∀ᵐ ω ∂environmentLaw μ, ∀ x y, Bm h x y ω = Bp h x y ω

end LPP.Busemann
