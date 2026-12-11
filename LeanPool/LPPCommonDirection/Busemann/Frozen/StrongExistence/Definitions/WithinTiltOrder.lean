/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.Frozen.StrongExistence.Definitions.MeanTilt

/-!
# Within tilt order

At each tilt, order the two branches along each coordinate edge; source lines 638–645, with the
author correction.
-/

@[expose] public section
open MeasureTheory Filter LPPDifferentiability LPP.Busemann
open scoped ENNReal Topology
namespace LPP.Busemann

/-- At each tilt, order the two branches along each coordinate edge; source lines 638–645, with the
author correction. -/
def WithinTiltOrder (μ : Measure ℝ)
    (Bm Bp : StrongField μ) : Prop :=
  ∀ (h : CoalescingTilt μ) (x : Lattice), ∀ᵐ ω ∂environmentLaw μ,
    Bp h x (x + (1, 0)) ω ≤ Bm h x (x + (1, 0)) ω ∧
    Bm h x (x + (0, 1)) ω ≤ Bp h x (x + (0, 1)) ω

end LPP.Busemann
