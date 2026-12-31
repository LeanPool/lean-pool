/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.CalibrationAndFaces
public import LeanPool.LPPCommonDirection.GeodesicGeometry.Frozen.Definitions.DirectionFaceInterval
public import LeanPool.LPPCommonDirection.GeodesicGeometry.Frozen.Definitions.SelectedGeodesic
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.SelectedCocycleGeodesic
import LeanPool.LPPCommonDirection.GeodesicGeometry.Geometry.OneSidedSupportTilts

/-!
# Agreement of face and geodesic definitions

The gradient-face and support-face definitions describe the same directions, and the two path
definitions select the same geodesics. These identifications relate the geometric definitions to
the process in Theorem 3.5(h) of *Geodesics with a common direction in the planar corner growth
model*.
-/

@[expose] public section

open MeasureTheory Set
open LPPDifferentiability LPPStatements LPP.Busemann
open scoped Topology NNReal LPP.NoThreeGeodesics

namespace LPP.NoThreeGeodesics

/--
A ray is calibrated by a lattice field exactly when it is a geodesic of the corresponding
recovering cocycle, equation `eq:calibration`.
-/
theorem Proof.mem_fieldGeodesics_iff
    (ω : WeightEnvironment) (B : RecoveringCocycle ω)
    (u : Lattice) (π : ℕ → Lattice) :
    π ∈ fieldGeodesics ω B.val u ↔ IsBusemannGeodesic ω B u π := by
  change (π 0 = u ∧ IsUpRightRay π ∧ CalibratesRay ω B.val π) ↔
    (π 0 = u ∧ IsUpRightRay π ∧ CalibratesRay ω B.val π)
  exact Iff.rfl

/--
The gradient face and branch-selected geodesics agree with their support-face definitions, as
used in `eq:face` and Theorem 3.5(h).
-/
theorem Proof.directionFaceInterval_selectedGeodesic_agree
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (g : DifferentiableShape) (hShape : IsShapeFunction μ g.val)
    (P : DirectionIndexedBusemannProcess μ g) :
    (∀ ξ : Direction,
      𝒰[g, ξ] =
        GeodesicGeometry.directionFaceInterval μ g.val hShape ξ) ∧
    (∀ ω ∈ P.event, ∀ (ξ : Direction) (plus : Bool) (u : Lattice),
      selectedCocycleGeodesic (branchField P ξ plus ω) plus u =
        GeodesicGeometry.selectedGeodesic
          P.minusTiltField P.plusTiltField
          (fun η _ => P.tilt η) ω ξ plus u) := by
  constructor
  · intro ξ
    -- Each one-sided support has the same contact face as the gradient face.
    let hMinus := GeodesicGeometry.oneSidedSupportTilt μ g.val hShape ξ false
    let hPlus := GeodesicGeometry.oneSidedSupportTilt μ g.val hShape ξ true
    have hSupports :=
      GeodesicGeometry.oneSidedSupportTilt_supports_and_extreme μ g.val hShape ξ
    have hMinusFace :=
      Proof.gFace_eq_supportFace μ g hShape ξ hMinus hSupports.1
    have hPlusFace :=
      Proof.gFace_eq_supportFace μ g hShape ξ hPlus hSupports.2.1
    change 𝒰[g, ξ] = supportFace g.val hMinus ∪ supportFace g.val hPlus
    rw [← hMinusFace, ← hPlusFace]
    exact (Set.union_self _).symm
  · intro ω hω ξ plus u
    -- The process event identifies each representative with its canonical field.
    have hFields :
        branchField P ξ plus ω =
          (fun x y => GeodesicGeometry.directionalBusemannField
            P.minusTiltField P.plusTiltField (fun η _ => P.tilt η)
            ξ plus x y ω) := by
      funext x y
      cases plus with
      | false =>
          change P.minus ξ ω x y =
            P.minusTiltField (P.tilt ξ) x y ω
          exact (P.canonical_on_event ω hω ξ x y).1
      | true =>
          change P.plus ξ ω x y =
            P.plusTiltField (P.tilt ξ) x y ω
          exact (P.canonical_on_event ω hω ξ x y).2
    -- Both path selectors reduce to the same signed cocycle path.
    change GeodesicGeometry.signedCocyclePath
        (branchField P ξ plus ω) plus u =
      GeodesicGeometry.signedCocyclePath
        (fun x y => GeodesicGeometry.directionalBusemannField
          P.minusTiltField P.plusTiltField (fun η _ => P.tilt η)
          ξ plus x y ω) plus u
    rw [hFields]

end LPP.NoThreeGeodesics
