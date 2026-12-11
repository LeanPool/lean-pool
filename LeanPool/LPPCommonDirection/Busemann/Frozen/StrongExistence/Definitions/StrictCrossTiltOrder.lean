/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.Frozen.StrongExistence.Definitions.WithinTiltOrder

/-! # Strict cross tilt order -/

@[expose] public section
open MeasureTheory Filter LPPDifferentiability LPP.Busemann
open scoped ENNReal Topology
namespace LPP.Busemann

/-- For strictly increasing first tilt coordinates, compare the adjacent branches along each
coordinate edge; source lines 638–645, with the author correction. -/
def StrictCrossTiltOrder (μ : Measure ℝ)
    (Bm Bp : StrongField μ) : Prop :=
  ∀ h h' : CoalescingTilt μ, h.val.1 < h'.val.1 → ∀ x, ∀ᵐ ω ∂environmentLaw μ,
    Bm h' x (x + (1, 0)) ω ≤ Bp h x (x + (1, 0)) ω ∧
    Bp h x (x + (0, 1)) ω ≤ Bm h' x (x + (0, 1)) ω

end LPP.Busemann
