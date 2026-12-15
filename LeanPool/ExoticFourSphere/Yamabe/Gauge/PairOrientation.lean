/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Gauge.FredholmPair
public import LeanPool.ExoticFourSphere.Yamabe.Fredholm.DeterminantConvergence
public import Mathlib.Algebra.Module.TransferInstance

/-!
# Gauge: Pair Orientation
-/

namespace ExoticFourSphere

@[expose] public section

noncomputable section

namespace Yamabe.Gauge

open Filter Topology

open Yamabe.Fredholm unitInterval

variable {G X Y : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

namespace OperatorPair

variable (P : OperatorPair G X Y)

/-- Determinant orientation torsor of a Fredholm pair. -/
abbrev Orientation : Type := DetOrientation P.gaugeFixed

/-- Via row defined by `DetOrientation.segmentTransport P.gaugeFixed (P.augment B)`. -/
def viaRow (B : X →L[ℝ] G) : P.Orientation →ₛ DetOrientation (P.augment B) :=
  DetOrientation.segmentTransport P.gaugeFixed (P.augment B)

/--
Orientation bundle defined by
`IsFredholm identify P Q := determinantBundle.identify P.gaugeFixed Q.gaugeFixed`.
-/
def orientationBundle : SignBundle (Orientation (G := G) (X := X) (Y := Y)) where
  admissible := IsFredholm
  identify P Q := determinantBundle.identify P.gaugeFixed Q.gaugeFixed

end OperatorPair

/-- Convergence of Fredholm pair orientations. -/
abbrev PairOrientationLimit {T : Type*} (l : Filter T) (Ps : T → OperatorPair G X Y)
    (os : ∀ i, (Ps i).Orientation) (P : OperatorPair G X Y) (o : P.Orientation) : Prop :=
  OperatorPair.orientationBundle.Converges l Ps os P o

namespace OperatorPair

/--
The equiv prod continuous linear map of type
`OperatorPair G X Y ≃ ((G →L[ℝ] X) × (X →L[ℝ] Y))`.
-/
def equivProd : OperatorPair G X Y ≃ ((G →L[ℝ] X) × (X →L[ℝ] Y)) :=
  ⟨fun P => (P.L, P.D), fun p => ⟨p.1,p.2⟩, fun _ => rfl, fun _ => rfl⟩

instance : AddCommGroup (OperatorPair G X Y) := equivProd.addCommGroup

instance : Module ℝ (OperatorPair G X Y) := equivProd.addEquiv.module ℝ

/-- Abbreviation for `orientationBundle.pathTransport Ps`. -/
abbrev pathTransport (Ps : I → OperatorPair G X Y) : (Ps 0).Orientation →ₛ (Ps 1).Orientation :=
  orientationBundle.pathTransport Ps

variable (P : OperatorPair G X Y)

/-- Transport along straight segment; force identity if endpoints identical. -/
@[irreducible]
def segmentTransport (Q : OperatorPair G X Y) : P.Orientation →ₛ Q.Orientation := by
  classical
  exact if h : P = Q then signCast Orientation h else orientationBundle.segmentTransport P Q

variable {G' X' Y' : Type*}
    [NormedAddCommGroup G'] [NormedSpace ℝ G']
    [NormedAddCommGroup X'] [NormedSpace ℝ X']
    [NormedAddCommGroup Y'] [NormedSpace ℝ Y']

/-- Conjugate gauge-fixing row. -/
def push (x : X ≃L[ℝ] X') (g : G ≃L[ℝ] G') (B : X →L[ℝ] G) : X' →L[ℝ] G' :=
  g.toContinuousLinearMap.comp (B.comp x.symm.toContinuousLinearMap)

/-- Coordinate change of orientation. -/
@[irreducible]
def isoTransport (Q : OperatorPair G' X' Y') (x : X ≃L[ℝ] X') (y : Y ≃L[ℝ] Y') (g : G ≃L[ℝ] G') :
    P.Orientation →ₛ Q.Orientation :=
  let B := push x g P.gaugeFixing
  (DetOrientation.map P.gaugeFixed (Q.augment B) x (y.toContinuousLinearMap.prodMap g)).trans
    (Q.viaRow B).symm

/-- Conjugation defined by `⟨push g x P.L, push x y P.D⟩`. -/
def conj (x : X ≃L[ℝ] X') (y : Y ≃L[ℝ] Y') (g : G ≃L[ℝ] G') :
    OperatorPair G' X' Y' :=
  ⟨push g x P.L, push x y P.D⟩

/-- Compare to canonical plus orientation on a free transverse index-zero pair. -/
@[irreducible]
def crossSign : P.Orientation →ₛ ℤˣ :=
  (P.viaRow P.leftInverse).trans <| SignEquiv.pair (DetOrientation.plus _) 1

end OperatorPair
end Yamabe.Gauge

end

end

end ExoticFourSphere
