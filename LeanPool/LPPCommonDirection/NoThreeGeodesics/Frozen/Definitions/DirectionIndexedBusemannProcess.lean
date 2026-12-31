/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.Process.TiltIndexedBusemannProcess
public import Mathlib.MeasureTheory.MeasurableSpace.Pi
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.WeightEnvironment
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.Direction
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.LatticeField
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.ShiftEnvironment
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.WeightLaw
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.DifferentiableShape
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.DirectionTilt

/-!
# Direction indexed Busemann process

The direction-indexed fields `B^{ξ±}` and their common event `Ω₁` from Theorem 3.5(a) and
`eq:app-dirindex`.
-/

@[expose] public section

open LPPDifferentiability MeasureTheory LPP.Busemann

namespace LPP.NoThreeGeodesics

/-- The direction-indexed fields `B^{ξ±}` and their common event `Ω₁` from
Theorem 3.5(a) and `eq:app-dirindex`. The fields are jointly measurable in direction,
environment and lattice sites. On `Ω₁` they agree with the canonical tilt-indexed
fields at `h_ξ`, recover the weights and commute with translations. -/
structure DirectionIndexedBusemannProcess (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (g : DifferentiableShape) where
  /-- The canonical minus field underlying `B^{ξ-}`, Theorem 3.5. -/
  minusTiltField : StrongField μ
  /-- The canonical plus field underlying `B^{ξ+}`, Theorem 3.5. -/
  plusTiltField : StrongField μ
  /-- The canonical properties of those two fields, Theorem 3.5. -/
  canonical : IsCanonicalBusemannProcess μ minusTiltField plusTiltField
  /-- The negative gradient tilt `h_ξ`, `eq:face`. -/
  tilt : Direction → CoalescingTilt μ
  /-- The coordinates of `h_ξ` are given by `eq:face`. -/
  tilt_eq : ∀ ξ : Direction, (tilt ξ).val = directionTilt g ξ
  /-- Total Borel representative `B^{ξ-}`, Theorem 3.5. -/
  minus : Direction → WeightEnvironment → LatticeField
  /-- Total Borel representative `B^{ξ+}`, Theorem 3.5. -/
  plus : Direction → WeightEnvironment → LatticeField
  /-- Joint measurability of `B^{ξ-}` in every displayed variable, Theorem 3.5. -/
  measurable_minus : Measurable
    (fun p : Direction × WeightEnvironment × Lattice × Lattice =>
      let (ξ, ω, x, y) := p
      minus ξ ω x y)
  /-- Joint measurability of `B^{ξ+}`, Theorem 3.5. -/
  measurable_plus : Measurable
    (fun p : Direction × WeightEnvironment × Lattice × Lattice =>
      let (ξ, ω, x, y) := p
      plus ξ ω x y)
  /-- `Ω₁`, shared by all directions, Theorem 3.5. -/
  event : Set WeightEnvironment
  /-- Measurability of `Ω₁`, Theorem 3.5. -/
  measurable_event : MeasurableSet event
  /-- `ℙ(Ω₁) = 1`, Theorem 3.5. -/
  full_event : weightLaw μ event = 1
  /-- Shift invariance of `Ω₁`, Theorem 3.5. -/
  invariant_event : ∀ (z : Lattice) (ω : WeightEnvironment),
    shiftEnvironment z ω ∈ event ↔ ω ∈ event
  /-- `eq:app-dirindex`: identify `B^{ξ±}` with the same canonical tilt-indexed
  branches at `h_ξ` on `Ω₁`, as used in Theorem 3.5. -/
  canonical_on_event : ∀ ω ∈ event, ∀ (ξ : Direction) (x y : Lattice),
    minus ξ ω x y = minusTiltField (tilt ξ) x y ω ∧
    plus ξ ω x y = plusTiltField (tilt ξ) x y ω
  /-- Additivity and recovery of `B^{ξ±}` on `Ω₁`, Theorem 3.5(a). -/
  cocycles_on_event : ∀ ω ∈ event, ∀ ξ : Direction,
    isAdditive (minus ξ ω) ∧ recoversEnvironment ω (minus ξ ω) ∧
    isAdditive (plus ξ ω) ∧ recoversEnvironment ω (plus ξ ω)
  /-- Spatial covariance of `B^{ξ±}` on `Ω₁`, Theorem 3.5(a). -/
  covariance_on_event : ∀ ω ∈ event, ∀ (ξ : Direction) (x y z : Lattice),
    minus ξ ω (x + z) (y + z) = minus ξ (shiftEnvironment z ω) x y ∧
    plus ξ ω (x + z) (y + z) = plus ξ (shiftEnvironment z ω) x y

end LPP.NoThreeGeodesics
