/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.GeodesicGeometry.Frozen.Definitions.IsDirectedInto
public import LeanPool.LPPCommonDirection.GeodesicGeometry.Frozen.Definitions.DirectionFaceInterval
public import LeanPool.LPPCommonDirection.GeodesicGeometry.Frozen.Definitions.SelectedGeodesic
public import LeanPool.LPPCommonDirection.LPP_Foundations.Probability.SplitWeightMoments
public import LeanPool.LPPCommonDirection.Busemann.Probability.AtomlessFutureLevelNoTies
import Mathlib.Tactic
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.WeightEnvironment
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.Direction
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.LatticeField
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.DifferentiableShape
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.DirectionIndexedBusemannProcess
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.ShiftEnvironment
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.WeightLaw
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.MultiplicityConclusions

/-!
# Multiplicity event

The measurable, shift-invariant event `Ω₃ ⊆ Ω₂` of probability one in Theorem 4.2, on which all
four conclusions hold.
-/

@[expose] public section

open MeasureTheory Filter Set
open LPPDifferentiability LPPStatements LPP.Busemann
open scoped Topology NNReal LPP.NoThreeGeodesics

namespace LPP.NoThreeGeodesics

/-- The measurable, shift-invariant event `Ω₃ ⊆ Ω₂` of probability one
in Theorem 4.2, on which all four conclusions hold. The parameter `mainEvent` is `Ω₂`. -/
structure MultiplicityEvent
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : DifferentiableShape}
    (P : DirectionIndexedBusemannProcess μ g)
    (mainEvent : Set WeightEnvironment) where
  /-- `Ω₃`, Theorem 4.2. -/
  event : Set WeightEnvironment
  /-- Measurability of `Ω₃`, Theorem 4.2. -/
  measurable_event : MeasurableSet event
  /-- Full probability of `Ω₃`, Theorem 4.2. -/
  full_event : weightLaw μ event = 1
  /-- `Ω₃ ⊆ Ω₂`, Theorem 4.2. -/
  subset_main_event : event ⊆ mainEvent
  /-- The inclusion `Ω₃ ⊆ Ω₁`, Theorem 4.2. -/
  subset_process_event : event ⊆ P.event
  /-- Shift invariance of `Ω₃`, Theorem 4.2. -/
  invariant_event : ∀ (z : Lattice) (ω : WeightEnvironment),
    shiftEnvironment z ω ∈ event ↔ ω ∈ event
  /-- All four clauses of Theorem 4.2, simultaneously on `Ω₃`. -/
  conclusions : ∀ ω ∈ event, MultiplicityConclusions P ω

end LPP.NoThreeGeodesics
