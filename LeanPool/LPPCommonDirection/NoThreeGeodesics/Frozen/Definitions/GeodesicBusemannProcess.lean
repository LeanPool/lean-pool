/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.Geometry.CocycleSoutheastOrder
public import LeanPool.LPPCommonDirection.GeodesicGeometry.Frozen.Definitions.IsDirectedInto
public import LeanPool.LPPCommonDirection.LPP_Foundations.Probability.SplitWeightMoments
public import LeanPool.LPPCommonDirection.LPP_Foundations.Probability.PassageMeasurable
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.WeightEnvironment
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.Direction
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.LatticeField
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.CalibratesRay
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.DifferentiableShape
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.DirectionIndexedBusemannProcess
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.GeodesicBusemannEvent
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.IsNontrivialRay
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.IsFaceDirected
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.GeodesicBusemannVersion
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.SemiInfiniteGeodesics
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.GFace
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.LatticeEast
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.LatticeNorth

/-!
# Geodesic Busemann process

The direction-indexed Busemann process with the properties of Theorem 3.5 used in Section 6.
-/

@[expose] public section

open MeasureTheory Filter LPPDifferentiability LPPStatements LPP.Busemann
open scoped BigOperators Topology

namespace LPP.NoThreeGeodesics

/-- The direction-indexed Busemann process with the properties of
Theorem 3.5 used in Section 6. On one event, the branches are ordered and have
one-sided limits. Calibrated geodesics are face directed, and the fields `A_π`
of face-directed geodesics lie between the branches. The existence theorem
restricts the event while preserving both branches on every environment. -/
structure GeodesicBusemannProcess
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (g : DifferentiableShape)
    (hμ : NotAPointMass μ) (hmoment : HasAbsoluteMomentAbove μ 2)
    extends DirectionIndexedBusemannProcess μ g where
  /-- Theorem 3.5(g), `eq:Api`: the common event lies in the event where `A_π` is defined. -/
  busemann_event_subset :
    event ⊆ geodesicBusemannEvent μ hμ hmoment
  /-- Theorem 3.5(b), `t.mono`: within-direction and cross-direction order. -/
  ordered_on_event :
    ∀ ω ∈ event, ∀ ξ : Direction,
      cocycleSoutheastLE (minus ξ ω) (plus ξ ω) ∧
      ∀ ζ : Direction, ξ.val.1 < ζ.val.1 →
        cocycleSoutheastLE (plus ξ ω) (minus ζ ω)
  /-- Theorem 3.5(b), `eq:face-const`, `eq:bus-cont`: each branch is
  constant when the face is unchanged. -/
  constant_on_face :
    ∀ ω ∈ event, ∀ ξ ζ : Direction, ζ ∈ 𝒰[g, ξ] →
      minus ξ ω = minus ζ ω ∧ plus ξ ω = plus ζ ω
  /-- Theorem 3.5(e): every nontrivial ordinary ray has an interior face. -/
  nontrivial_directed :
    ∀ ω ∈ event, ∀ (u : Lattice) (π : ℕ → Lattice),
      π ∈ 𝒢[ω,u] → IsNontrivialRay π →
      ∃ ξ : Direction, IsFaceDirected g ξ π
  /-- Theorem 3.5(f): calibration by either branch determines the face. -/
  calibrated_directed :
    ∀ ω ∈ event, ∀ (ξ : Direction) (u : Lattice) (π : ℕ → Lattice),
      π ∈ 𝒢[ω,u] →
      (CalibratesRay ω (minus ξ ω) π ∨
        CalibratesRay ω (plus ξ ω) π) →
      IsFaceDirected g ξ π
  /-- Theorem 3.5(g), `eq:sandwich`: the same ray's A_π lies between the branches. -/
  sandwich_on_event :
    ∀ ω ∈ event, ∀ (ξ : Direction) (u : Lattice) (π : ℕ → Lattice),
      π ∈ 𝒢[ω,u] → IsFaceDirected g ξ π →
      cocycleSoutheastLE (minus ξ ω) (geodesicBusemannVersion ω π) ∧
      cocycleSoutheastLE (geodesicBusemannVersion ω π) (plus ξ ω)
  /-- Theorem 3.5(c), `eq:bus-cont`: the left limit at a direction.
  Face constancy supplies the equivalent face-endpoint formulation. -/
  left_limit_on_event :
    ∀ ω ∈ event, ∀ (ξ : Direction) (x y : Lattice) (right : Bool),
      Tendsto
        (fun ζ : Direction => if right then plus ζ ω x y else minus ζ ω x y)
        (𝓝[{ζ : Direction | ζ.val.1 < ξ.val.1}] ξ)
        (𝓝 (minus ξ ω x y))
  /-- Theorem 3.5(c), `eq:bus-cont`: the right limit at a direction. -/
  right_limit_on_event :
    ∀ ω ∈ event, ∀ (ξ : Direction) (x y : Lattice) (right : Bool),
      Tendsto
        (fun ζ : Direction => if right then plus ζ ω x y else minus ζ ω x y)
        (𝓝[{ζ : Direction | ξ.val.1 < ζ.val.1}] ξ)
        (𝓝 (plus ξ ω x y))
  /-- Theorem 3.5(d), `eq:axes`: the four axis limits for each branch. -/
  axes_on_event :
    ∀ ω ∈ event, ∀ (x : Lattice) (right : Bool),
      let B : Direction → LatticeField :=
        fun ζ => if right then plus ζ ω else minus ζ ω
      (Tendsto (fun ζ => B ζ x (x + e₁))
        (comap (fun ζ : Direction => (ζ.val.1 : ℝ)) (𝓝 1)) (𝓝 (ω x))) ∧
      (Tendsto (fun ζ => B ζ x (x + e₂))
        (comap (fun ζ : Direction => (ζ.val.1 : ℝ)) (𝓝 1)) atTop) ∧
      (Tendsto (fun ζ => B ζ x (x + e₂))
        (comap (fun ζ : Direction => (ζ.val.1 : ℝ)) (𝓝 0)) (𝓝 (ω x))) ∧
      (Tendsto (fun ζ => B ζ x (x + e₁))
        (comap (fun ζ : Direction => (ζ.val.1 : ℝ)) (𝓝 0)) atTop)

end LPP.NoThreeGeodesics
