/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.CoalescingRightmostPaths

/-!
# Generalized Busemann

The class Khat: measurable covariant recovering cocycles, integrable for every pair of lattice
points.
-/

@[expose] public section
open MeasureTheory LPPDifferentiability

namespace LPP.Busemann

/-- The class Khat: measurable covariant recovering cocycles, integrable for every pair
of lattice points. Strong Existence, accepted source, lines 328–349. -/
def IsGeneralizedBusemann {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (T : Lattice → Ω → Ω) (weights : Ω → Environment)
    (B : Lattice → Lattice → Ω → ℝ) : Prop :=
  isShiftCovariantCocycle P T B ∧
  recoversWeightMapAE P weights B ∧
  ∀ x y : Lattice, Integrable (B x y) P

end LPP.Busemann
