/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.GeometricTopology.CubicalShelling.Attachment
public import LeanPool.ExoticFourSphere.GeometricTopology.CubeModels

/-! Small ordinary cubical shelling certificates for the slabs.
Left grouping (u,v),t; A-side at the bottom. -/

namespace ExoticFourSphere

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
noncomputable section
namespace GeometricTopology.ModelTori

open CubicalShelling

/-- Abbreviation for `Plane×Plane`. -/
abbrev planePair := Plane×Plane
/-- Abbreviation for `planePair×Plane`. -/
abbrev planeTriple := planePair×Plane

/-- Segment ends defined by `negativeEnd ∪ positiveEnd`. -/
def segmentEnds := negativeEnd ∪ positiveEnd
/-- Open segment defined by `unitSegment \ segmentEnds`. -/
def openSegment := unitSegment \ segmentEnds
/-- Square defined by `unitSegment ×ⁿ unitSegment`. -/
def square := unitSegment ×ⁿ unitSegment
/-- Left edge defined by `negativeEnd ×ⁿ unitSegment`. -/
def leftEdge := negativeEnd ×ⁿ unitSegment
/-- Right edge defined by `positiveEnd ×ⁿ unitSegment`. -/
def rightEdge := positiveEnd ×ⁿ unitSegment
/-- Bottom edge defined by `unitSegment ×ⁿ negativeEnd`. -/
def bottomEdge := unitSegment ×ⁿ negativeEnd
/-- Top edge defined by `unitSegment ×ⁿ positiveEnd`. -/
def topEdge := unitSegment ×ⁿ positiveEnd
/-- Left vertices defined by `negativeEnd ×ⁿ segmentEnds`. -/
def leftVertices := negativeEnd ×ⁿ segmentEnds
/-- Right vertices defined by `positiveEnd ×ⁿ segmentEnds`. -/
def rightVertices := positiveEnd ×ⁿ segmentEnds
/-- Bottom vertices defined by `segmentEnds ×ⁿ negativeEnd`. -/
def bottomVertices := segmentEnds ×ⁿ negativeEnd
/-- Top vertices defined by `segmentEnds ×ⁿ positiveEnd`. -/
def topVertices := segmentEnds ×ⁿ positiveEnd
/-- Square boundary defined by `leftEdge ∪ rightEdge ∪ bottomEdge ∪ topEdge`. -/
def squareBoundary := leftEdge ∪ rightEdge ∪ bottomEdge ∪ topEdge

/--
Seam defined by
`rightEdge ×ⁿ rightEdge \ ((rightEdge\rightVertices) ×ⁿ (rightEdge\rightVertices))`.
-/
def seam := rightEdge ×ⁿ rightEdge \ ((rightEdge\rightVertices) ×ⁿ (rightEdge\rightVertices))

/-- The product of two square boundaries with one open square removed. -/
def puncturedTorus := squareBoundary ×ⁿ squareBoundary \ ((rightEdge\rightVertices) ×ⁿ
  (rightEdge\rightVertices))

/--
First end face defined by
`puncturedTorus \ (squareBoundary ×ⁿ (leftEdge\leftVertices)) ∪ square ×ⁿ`.
-/
def firstEndFace := puncturedTorus \ (squareBoundary ×ⁿ (leftEdge\leftVertices)) ∪ square ×ⁿ
  leftVertices
/--
Second end face defined by
`puncturedTorus \ ((leftEdge\leftVertices) ×ⁿ squareBoundary) ∪ leftVertices`.
-/
def secondEndFace := puncturedTorus \ ((leftEdge\leftVertices) ×ⁿ squareBoundary) ∪ leftVertices
  ×ⁿ square

/-- Vertical edge defined by `if east then rightEdge else leftEdge`. -/
def verticalEdge (east : Bool) := if east then rightEdge else leftEdge
/-- Lower vertex defined by `(if east then positiveEnd else negativeEnd) ×ⁿ negativeEnd`. -/
def lowerVertex (east : Bool) := (if east then positiveEnd else negativeEnd) ×ⁿ negativeEnd
/-- Upper vertex defined by `(if east then positiveEnd else negativeEnd) ×ⁿ positiveEnd`. -/
def upperVertex (east : Bool) := (if east then positiveEnd else negativeEnd) ×ⁿ positiveEnd
/-- The slab around a vertical edge with the two adjacent square caps. -/
def edgeSlab (east : Bool) :=
    puncturedTorus ×ⁿ verticalEdge east ∪ square ×ⁿ leftEdge ×ⁿ lowerVertex east ∪ leftEdge ×ⁿ
      square ×ⁿ upperVertex east

/-- The two ends of an edge slab together with the vertical seam joining them. -/
def slabEnds (east : Bool) :=
    firstEndFace ×ⁿ lowerVertex east ∪ secondEndFace ×ⁿ upperVertex east ∪ seam ×ⁿ verticalEdge east

theorem eastSlabPair : BallPair 3 (edgeSlab true).s (slabEnds true).s := by
 let a := positiveEndpoint ⊠ᵒ segmentBall ⊠ᵒ (negativeEndpoint ⊠ᵒ segmentBall) ⊠ᵒ
   (positiveEndpoint ⊠ᵒ segmentBall)
 let a := a.add (positiveEndpoint ⊠ᵒ segmentBall ◁ᵒ (negativeFace ▷ᵒ positiveEndpoint) ▷ᵒ
   (positiveEndpoint ⊠ᵒ segmentBall)) (by decide +kernel) (by decide +kernel)
 let a := a.add (positiveEndpoint ⊠ᵒ segmentBall ◁ᵒ (negativeFace ▷ᵒ negativeEndpoint) ▷ᵒ
   (positiveEndpoint ⊠ᵒ segmentBall)) (by decide +kernel) (by decide +kernel)
 let a := a.add (positiveFace ▷ᵒ positiveEndpoint ▷ᵒ (negativeEndpoint ⊠ᵒ segmentBall) ▷ᵒ
   (positiveEndpoint ⊠ᵒ segmentBall)) (by decide +kernel) (by decide +kernel)
 let a := a.add (negativeEndpoint ◁ᵒ positiveFace ▷ᵒ (negativeEndpoint ⊠ᵒ segmentBall) ▷ᵒ
   (positiveEndpoint ⊠ᵒ segmentBall)) (by decide +kernel) (by decide +kernel)
 let a := a.add (negativeEndpoint ⊠ᵒ segmentBall ◁ᵒ (negativeFace ▷ᵒ positiveEndpoint) ▷ᵒ
   (positiveEndpoint ⊠ᵒ segmentBall)) (by decide +kernel) (by decide +kernel)
 let a := a.add (negativeEndpoint ⊠ᵒ segmentBall ◁ᵒ (positiveEndpoint ◁ᵒ positiveFace) ▷ᵒ
   (positiveEndpoint ⊠ᵒ segmentBall)) (by decide +kernel) (by decide +kernel)
 let a := a.add (negativeEndpoint ⊠ᵒ segmentBall ◁ᵒ ((segmentBall ◁ᵒ negativeFace).inv) ▷ᵒ
   (positiveEndpoint ⊠ᵒ positiveEndpoint)) (by decide +kernel) (by decide +kernel)
 let a := a.add (tripleProductFace (negativeEndpoint ⊠ᵒ segmentBall) (segmentBall ⊠ᵒ
   negativeEndpoint) (positiveEndpoint ◁ᵒ positiveFace)) (by decide +kernel) (by decide +kernel)
 let a := a.add ((segmentBall ⊠ᵒ positiveEndpoint ◁ᵒ ((negativeFace ▷ᵒ
   positiveEndpoint).inv)).inv ▷ᵒ (positiveEndpoint ⊠ᵒ segmentBall)) (by decide +kernel) (by
   decide +kernel)
 let a := a.add ((segmentBall ⊠ᵒ positiveEndpoint ◁ᵒ ((negativeFace ▷ᵒ
   negativeEndpoint).inv)).inv ▷ᵒ (positiveEndpoint ⊠ᵒ segmentBall)) (by decide +kernel) (by
   decide +kernel)
 let a := a.add (((negativeFace ▷ᵒ positiveEndpoint).inv ▷ᵒ (positiveEndpoint ⊠ᵒ
   segmentBall)).inv ▷ᵒ (positiveEndpoint ⊠ᵒ segmentBall)) (by decide +kernel) (by decide +kernel)
 let a := a.add ((segmentBall ◁ᵒ negativeFace).inv ▷ᵒ (negativeEndpoint ⊠ᵒ segmentBall) ▷ᵒ
   (positiveEndpoint ⊠ᵒ negativeEndpoint)) (by decide +kernel) (by decide +kernel)
 let a := a.add ((tripleProductFace (segmentBall ⊠ᵒ negativeEndpoint) (negativeEndpoint ⊠ᵒ
   segmentBall) ((positiveEndpoint ◁ᵒ negativeFace).inv)).inv)
   (by decide +kernel) (by decide +kernel)
 let a := a.add ((segmentBall ⊠ᵒ negativeEndpoint ◁ᵒ ((negativeFace ▷ᵒ
   positiveEndpoint).inv)).inv ▷ᵒ (positiveEndpoint ⊠ᵒ segmentBall)) (by decide +kernel) (by
   decide +kernel)
 let a := a.add ((segmentBall ⊠ᵒ negativeEndpoint ◁ᵒ ((negativeFace ▷ᵒ
   negativeEndpoint).inv)).inv ▷ᵒ (positiveEndpoint ⊠ᵒ segmentBall)) (by decide +kernel) (by
   decide +kernel)
 let a := a.add (((negativeFace ▷ᵒ negativeEndpoint).inv ▷ᵒ (positiveEndpoint ⊠ᵒ
   segmentBall)).inv ▷ᵒ (positiveEndpoint ⊠ᵒ segmentBall)) (by decide +kernel) (by decide +kernel)
 exact a.ballPair_of_eq (edgeSlab true) (slabEnds true) (by decide +kernel) (by decide +kernel)

theorem westSlabPair : BallPair 3 (edgeSlab false).s (slabEnds false).s := by
 let a := positiveEndpoint ⊠ᵒ segmentBall ⊠ᵒ (negativeEndpoint ⊠ᵒ segmentBall) ⊠ᵒ
   (negativeEndpoint ⊠ᵒ segmentBall)
 let a := a.add (positiveEndpoint ⊠ᵒ segmentBall ◁ᵒ (negativeFace ▷ᵒ positiveEndpoint) ▷ᵒ
   (negativeEndpoint ⊠ᵒ segmentBall)) (by decide +kernel) (by decide +kernel)
 let a := a.add (positiveEndpoint ⊠ᵒ segmentBall ◁ᵒ (negativeFace ▷ᵒ negativeEndpoint) ▷ᵒ
   (negativeEndpoint ⊠ᵒ segmentBall)) (by decide +kernel) (by decide +kernel)
 let a := a.add (positiveFace ▷ᵒ positiveEndpoint ▷ᵒ (negativeEndpoint ⊠ᵒ segmentBall) ▷ᵒ
   (negativeEndpoint ⊠ᵒ segmentBall)) (by decide +kernel) (by decide +kernel)
 let a := a.add (negativeEndpoint ◁ᵒ positiveFace ▷ᵒ (negativeEndpoint ⊠ᵒ segmentBall) ▷ᵒ
   (negativeEndpoint ⊠ᵒ segmentBall)) (by decide +kernel) (by decide +kernel)
 let a := a.add (negativeEndpoint ⊠ᵒ segmentBall ◁ᵒ (negativeFace ▷ᵒ positiveEndpoint) ▷ᵒ
   (negativeEndpoint ⊠ᵒ segmentBall)) (by decide +kernel) (by decide +kernel)
 let a := a.add (negativeEndpoint ⊠ᵒ segmentBall ◁ᵒ (positiveEndpoint ◁ᵒ positiveFace) ▷ᵒ
   (negativeEndpoint ⊠ᵒ segmentBall)) (by decide +kernel) (by decide +kernel)
 let a := a.add (negativeEndpoint ⊠ᵒ segmentBall ◁ᵒ ((segmentBall ◁ᵒ negativeFace).inv) ▷ᵒ
   (negativeEndpoint ⊠ᵒ positiveEndpoint)) (by decide +kernel) (by decide +kernel)
 let a := a.add (tripleProductFace (negativeEndpoint ⊠ᵒ segmentBall) (segmentBall ⊠ᵒ
   negativeEndpoint) (negativeEndpoint ◁ᵒ positiveFace)) (by decide +kernel) (by decide +kernel)
 let a := a.add ((segmentBall ⊠ᵒ positiveEndpoint ◁ᵒ ((negativeFace ▷ᵒ
   positiveEndpoint).inv)).inv ▷ᵒ (negativeEndpoint ⊠ᵒ segmentBall)) (by decide +kernel) (by
   decide +kernel)
 let a := a.add ((segmentBall ⊠ᵒ positiveEndpoint ◁ᵒ ((negativeFace ▷ᵒ
   negativeEndpoint).inv)).inv ▷ᵒ (negativeEndpoint ⊠ᵒ segmentBall)) (by decide +kernel) (by
   decide +kernel)
 let a := a.add (((negativeFace ▷ᵒ positiveEndpoint).inv ▷ᵒ (positiveEndpoint ⊠ᵒ
   segmentBall)).inv ▷ᵒ (negativeEndpoint ⊠ᵒ segmentBall)) (by decide +kernel) (by decide +kernel)
 let a := a.add ((segmentBall ◁ᵒ negativeFace).inv ▷ᵒ (negativeEndpoint ⊠ᵒ segmentBall) ▷ᵒ
   (negativeEndpoint ⊠ᵒ negativeEndpoint)) (by decide +kernel) (by decide +kernel)
 let a := a.add ((tripleProductFace (segmentBall ⊠ᵒ negativeEndpoint) (negativeEndpoint ⊠ᵒ
   segmentBall) ((negativeEndpoint ◁ᵒ negativeFace).inv)).inv)
   (by decide +kernel) (by decide +kernel)
 let a := a.add ((segmentBall ⊠ᵒ negativeEndpoint ◁ᵒ ((negativeFace ▷ᵒ
   positiveEndpoint).inv)).inv ▷ᵒ (negativeEndpoint ⊠ᵒ segmentBall)) (by decide +kernel) (by
   decide +kernel)
 let a := a.add ((segmentBall ⊠ᵒ negativeEndpoint ◁ᵒ ((negativeFace ▷ᵒ
   negativeEndpoint).inv)).inv ▷ᵒ (negativeEndpoint ⊠ᵒ segmentBall)) (by decide +kernel) (by
   decide +kernel)
 let a := a.add (((negativeFace ▷ᵒ negativeEndpoint).inv ▷ᵒ (positiveEndpoint ⊠ᵒ
   segmentBall)).inv ▷ᵒ (negativeEndpoint ⊠ᵒ segmentBall)) (by decide +kernel) (by decide +kernel)
 exact a.ballPair_of_eq (edgeSlab false) (slabEnds false) (by decide +kernel) (by decide +kernel)

theorem slabPair (east) : BallPair 3 (edgeSlab east).s
    (slabEnds east).s := by
  cases east
  · exact westSlabPair
  · exact eastSlabPair

theorem firstEndPair : BallPair 2 firstEndFace.s seam.s := by
 let a := positiveEndpoint ⊠ᵒ segmentBall ⊠ᵒ (segmentBall ⊠ᵒ positiveEndpoint)
 let a := a.add (positiveFace ▷ᵒ positiveEndpoint ▷ᵒ (segmentBall ⊠ᵒ positiveEndpoint)) (by
   decide +kernel) (by decide +kernel)
 let a := a.add (negativeEndpoint ◁ᵒ positiveFace ▷ᵒ (segmentBall ⊠ᵒ positiveEndpoint)) (by
   decide +kernel) (by decide +kernel)
 let a := a.add (negativeEndpoint ⊠ᵒ segmentBall ◁ᵒ (positiveEndpoint ◁ᵒ positiveFace)) (by
   decide +kernel) (by decide +kernel)
 let a := a.add (negativeEndpoint ⊠ᵒ segmentBall ◁ᵒ (positiveFace ▷ᵒ negativeEndpoint)) (by
   decide +kernel) (by decide +kernel)
 let a := a.add (negativeFace ▷ᵒ positiveEndpoint ▷ᵒ (segmentBall ⊠ᵒ negativeEndpoint)) (by
   decide +kernel) (by decide +kernel)
 let a := a.add (positiveEndpoint ◁ᵒ positiveFace ▷ᵒ (segmentBall ⊠ᵒ negativeEndpoint)) (by
   decide +kernel) (by decide +kernel)
 let a := a.add (((negativeFace ▷ᵒ positiveEndpoint).inv ▷ᵒ (positiveEndpoint ⊠ᵒ
   segmentBall)).inv) (by decide +kernel) (by decide +kernel)
 let a := a.add ((segmentBall ◁ᵒ negativeFace).inv ▷ᵒ (negativeEndpoint ⊠ᵒ positiveEndpoint))
   (by decide +kernel) (by decide +kernel)
 let a := a.add ((segmentBall ⊠ᵒ negativeEndpoint ◁ᵒ ((negativeFace ▷ᵒ
   positiveEndpoint).inv)).inv) (by decide +kernel) (by decide +kernel)
 let a := a.add ((segmentBall ◁ᵒ negativeFace).inv ▷ᵒ (negativeEndpoint ⊠ᵒ negativeEndpoint))
   (by decide +kernel) (by decide +kernel)
 let a := a.add ((segmentBall ⊠ᵒ negativeEndpoint ◁ᵒ ((negativeFace ▷ᵒ
   negativeEndpoint).inv)).inv) (by decide +kernel) (by decide +kernel)
 let a := a.add (((negativeFace ▷ᵒ negativeEndpoint).inv ▷ᵒ (positiveEndpoint ⊠ᵒ
   segmentBall)).inv) (by decide +kernel) (by decide +kernel)
 exact a.ballPair_of_eq firstEndFace seam (by decide +kernel) (by decide +kernel)

theorem secondEndPair : BallPair 2 secondEndFace.s seam.s := by
 let a := segmentBall ⊠ᵒ positiveEndpoint ⊠ᵒ (positiveEndpoint ⊠ᵒ segmentBall)
 let a := a.add (segmentBall ⊠ᵒ positiveEndpoint ◁ᵒ (positiveFace ▷ᵒ positiveEndpoint)) (by
   decide +kernel) (by decide +kernel)
 let a := a.add (segmentBall ⊠ᵒ positiveEndpoint ◁ᵒ (negativeEndpoint ◁ᵒ positiveFace)) (by
   decide +kernel) (by decide +kernel)
 let a := a.add (positiveEndpoint ◁ᵒ positiveFace ▷ᵒ (negativeEndpoint ⊠ᵒ segmentBall)) (by
   decide +kernel) (by decide +kernel)
 let a := a.add (positiveFace ▷ᵒ negativeEndpoint ▷ᵒ (negativeEndpoint ⊠ᵒ segmentBall)) (by
   decide +kernel) (by decide +kernel)
 let a := a.add (segmentBall ⊠ᵒ negativeEndpoint ◁ᵒ (negativeFace ▷ᵒ positiveEndpoint)) (by
   decide +kernel) (by decide +kernel)
 let a := a.add (segmentBall ⊠ᵒ negativeEndpoint ◁ᵒ (positiveEndpoint ◁ᵒ positiveFace)) (by
   decide +kernel) (by decide +kernel)
 let a := a.add ((positiveEndpoint ⊠ᵒ segmentBall ◁ᵒ ((negativeFace ▷ᵒ
   positiveEndpoint).inv)).inv) (by decide +kernel) (by decide +kernel)
 let a := a.add (negativeEndpoint ⊠ᵒ positiveEndpoint ◁ᵒ ((segmentBall ◁ᵒ negativeFace).inv))
   (by decide +kernel) (by decide +kernel)
 let a := a.add (((negativeFace ▷ᵒ positiveEndpoint).inv ▷ᵒ (segmentBall ⊠ᵒ
   negativeEndpoint)).inv) (by decide +kernel) (by decide +kernel)
 let a := a.add (negativeEndpoint ⊠ᵒ negativeEndpoint ◁ᵒ ((segmentBall ◁ᵒ negativeFace).inv))
   (by decide +kernel) (by decide +kernel)
 let a := a.add (((negativeFace ▷ᵒ negativeEndpoint).inv ▷ᵒ (segmentBall ⊠ᵒ
   negativeEndpoint)).inv) (by decide +kernel) (by decide +kernel)
 let a := a.add ((positiveEndpoint ⊠ᵒ segmentBall ◁ᵒ ((negativeFace ▷ᵒ
   negativeEndpoint).inv)).inv) (by decide +kernel) (by decide +kernel)
 exact a.ballPair_of_eq secondEndFace seam (by decide +kernel) (by decide +kernel)

-- meridian fillings; in (v,t), resp. (u,t)
/--
First seam defined by
`leftEdge ×ⁿ bottomEdge \ ((leftEdge\leftVertices) ×ⁿ (bottomEdge\bottomVertices))`.
-/
def firstSeam := leftEdge ×ⁿ bottomEdge \ ((leftEdge\leftVertices) ×ⁿ (bottomEdge\bottomVertices))
/--
Second seam defined by
`leftEdge ×ⁿ topEdge \ ((leftEdge\leftVertices) ×ⁿ (topEdge\topVertices))`.
-/
def secondSeam := leftEdge ×ⁿ topEdge \ ((leftEdge\leftVertices) ×ⁿ (topEdge\topVertices))
/-- The first torus cut surface, with the top edge capped by a square. -/
def firstCutSurface := (squareBoundary ×ⁿ squareBoundary \ (squareBoundary ×ⁿ
  (topEdge\topVertices))) \ ((leftEdge\leftVertices) ×ⁿ (bottomEdge\bottomVertices)) ∪ square ×ⁿ
  topVertices
/-- The second torus cut surface, with the bottom edge capped by a square. -/
def secondCutSurface := (squareBoundary ×ⁿ squareBoundary \ (squareBoundary ×ⁿ
  (bottomEdge\bottomVertices))) \ ((leftEdge\leftVertices) ×ⁿ (topEdge\topVertices)) ∪ square ×ⁿ
  bottomVertices

theorem firstCutPair : BallPair 2 firstCutSurface.s firstSeam.s := by
 let a := negativeEndpoint ⊠ᵒ segmentBall ⊠ᵒ (positiveEndpoint ⊠ᵒ segmentBall)
 let a := a.add (negativeFace ▷ᵒ positiveEndpoint ▷ᵒ (positiveEndpoint ⊠ᵒ segmentBall)) (by
   decide +kernel) (by decide +kernel)
 let a := a.add (positiveEndpoint ◁ᵒ positiveFace ▷ᵒ (positiveEndpoint ⊠ᵒ segmentBall)) (by
   decide +kernel) (by decide +kernel)
 let a := a.add (positiveEndpoint ⊠ᵒ segmentBall ◁ᵒ (positiveFace ▷ᵒ negativeEndpoint)) (by
   decide +kernel) (by decide +kernel)
 let a := a.add (positiveEndpoint ⊠ᵒ segmentBall ◁ᵒ (negativeEndpoint ◁ᵒ negativeFace)) (by
   decide +kernel) (by decide +kernel)
 let a := a.add (positiveFace ▷ᵒ positiveEndpoint ▷ᵒ (negativeEndpoint ⊠ᵒ segmentBall)) (by
   decide +kernel) (by decide +kernel)
 let a := a.add (negativeEndpoint ◁ᵒ positiveFace ▷ᵒ (negativeEndpoint ⊠ᵒ segmentBall)) (by
   decide +kernel) (by decide +kernel)
 let a := a.add (((positiveFace ▷ᵒ positiveEndpoint).inv ▷ᵒ (segmentBall ⊠ᵒ
   negativeEndpoint)).inv) (by decide +kernel) (by decide +kernel)
 let a := a.add ((segmentBall ◁ᵒ negativeFace).inv ▷ᵒ (positiveEndpoint ⊠ᵒ positiveEndpoint))
   (by decide +kernel) (by decide +kernel)
 let a := a.add ((segmentBall ⊠ᵒ negativeEndpoint ◁ᵒ ((positiveEndpoint ◁ᵒ
   positiveFace).inv)).inv) (by decide +kernel) (by decide +kernel)
 let a := a.add ((segmentBall ◁ᵒ negativeFace).inv ▷ᵒ (negativeEndpoint ⊠ᵒ positiveEndpoint))
   (by decide +kernel) (by decide +kernel)
 let a := a.add ((segmentBall ⊠ᵒ negativeEndpoint ◁ᵒ ((negativeEndpoint ◁ᵒ
   positiveFace).inv)).inv) (by decide +kernel) (by decide +kernel)
 let a := a.add (((positiveFace ▷ᵒ negativeEndpoint).inv ▷ᵒ (segmentBall ⊠ᵒ
   negativeEndpoint)).inv) (by decide +kernel) (by decide +kernel)
 exact a.ballPair_of_eq firstCutSurface firstSeam (by decide +kernel) (by decide +kernel)

theorem secondCutPair : BallPair 2 secondCutSurface.s secondSeam.s := by
 let a := negativeEndpoint ⊠ᵒ segmentBall ⊠ᵒ (positiveEndpoint ⊠ᵒ segmentBall)
 let a := a.add (negativeFace ▷ᵒ positiveEndpoint ▷ᵒ (positiveEndpoint ⊠ᵒ segmentBall)) (by
   decide +kernel) (by decide +kernel)
 let a := a.add (positiveEndpoint ◁ᵒ positiveFace ▷ᵒ (positiveEndpoint ⊠ᵒ segmentBall)) (by
   decide +kernel) (by decide +kernel)
 let a := a.add (positiveEndpoint ⊠ᵒ segmentBall ◁ᵒ (positiveFace ▷ᵒ positiveEndpoint)) (by
   decide +kernel) (by decide +kernel)
 let a := a.add (positiveEndpoint ⊠ᵒ segmentBall ◁ᵒ (negativeEndpoint ◁ᵒ positiveFace)) (by
   decide +kernel) (by decide +kernel)
 let a := a.add (positiveFace ▷ᵒ positiveEndpoint ▷ᵒ (negativeEndpoint ⊠ᵒ segmentBall)) (by
   decide +kernel) (by decide +kernel)
 let a := a.add (negativeEndpoint ◁ᵒ positiveFace ▷ᵒ (negativeEndpoint ⊠ᵒ segmentBall)) (by
   decide +kernel) (by decide +kernel)
 let a := a.add (((positiveFace ▷ᵒ positiveEndpoint).inv ▷ᵒ (segmentBall ⊠ᵒ
   positiveEndpoint)).inv) (by decide +kernel) (by decide +kernel)
 let a := a.add ((segmentBall ◁ᵒ negativeFace).inv ▷ᵒ (positiveEndpoint ⊠ᵒ negativeEndpoint))
   (by decide +kernel) (by decide +kernel)
 let a := a.add ((segmentBall ⊠ᵒ negativeEndpoint ◁ᵒ ((positiveEndpoint ◁ᵒ
   negativeFace).inv)).inv) (by decide +kernel) (by decide +kernel)
 let a := a.add ((segmentBall ◁ᵒ negativeFace).inv ▷ᵒ (negativeEndpoint ⊠ᵒ negativeEndpoint))
   (by decide +kernel) (by decide +kernel)
 let a := a.add ((segmentBall ⊠ᵒ negativeEndpoint ◁ᵒ ((negativeEndpoint ◁ᵒ
   negativeFace).inv)).inv) (by decide +kernel) (by decide +kernel)
 let a := a.add (((positiveFace ▷ᵒ negativeEndpoint).inv ▷ᵒ (segmentBall ⊠ᵒ
   positiveEndpoint)).inv) (by decide +kernel) (by decide +kernel)
 exact a.ballPair_of_eq secondCutSurface secondSeam (by decide +kernel) (by decide +kernel)

end GeometricTopology.ModelTori

end

end

end ExoticFourSphere
