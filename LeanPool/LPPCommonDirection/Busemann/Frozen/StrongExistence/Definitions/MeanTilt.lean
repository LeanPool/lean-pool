/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.Frozen.StrongExistence.Definitions.ForwardCoalescingClass

/-!
# Mean tilt

The two origin edge means equal the negatives of the corresponding tilt coordinates; source
line 637.
-/

@[expose] public section
open MeasureTheory Filter LPPDifferentiability LPP.Busemann
open scoped ENNReal Topology
namespace LPP.Busemann

/-- The two origin edge means equal the negatives of the corresponding tilt coordinates; source line
637. -/
def MeanTilt (μ : Measure ℝ) (Bm : StrongField μ) : Prop :=
  ∀ h : CoalescingTilt μ, (∫ ω, Bm h 0 (1, 0) ω ∂environmentLaw μ) = -h.val.1 ∧
    (∫ ω, Bm h 0 (0, 1) ω ∂environmentLaw μ) = -h.val.2

end LPP.Busemann
