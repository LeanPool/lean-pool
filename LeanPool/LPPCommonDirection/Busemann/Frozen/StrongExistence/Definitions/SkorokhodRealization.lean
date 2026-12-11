/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.Frozen.StrongExistence.Definitions.TimeIndex

/-!
# Skorokhod realization

The same two fields admit a measurable paired path on one full-measure event.
-/

@[expose] public section
open MeasureTheory Filter LPPDifferentiability LPP.Busemann
open scoped ENNReal Topology
namespace LPP.Busemann

/-- The same two fields admit a measurable paired path on one full-measure event. -/
def SkorokhodRealization (μ : Measure ℝ)
    (Bm Bp : StrongField μ) : Prop :=
  IsClosed (timeSet μ) ∧
    ∃ Φ : Environment → PairedSkorokhodPath (timeSet μ) (Lattice × Lattice),
          @Measurable Environment
            (PairedSkorokhodPath (timeSet μ) (Lattice × Lattice))
            (inferInstance : MeasurableSpace Environment)
            (pairedSkorokhodPathBorel (timeSet μ) (Lattice × Lattice)) Φ ∧
      ∀ᵐ ω ∂environmentLaw μ,
        ∀ h : CoalescingTilt μ, ∀ x y : Lattice,
          evalMinus (Φ ω) (timeIndex μ h) (x, y) = Bm h x y ω ∧
          evalPlus (Φ ω) (timeIndex μ h) (x, y) = Bp h x y ω

-- The proposed full conclusion keeps the six paper components as the uniqueness

end LPP.Busemann
