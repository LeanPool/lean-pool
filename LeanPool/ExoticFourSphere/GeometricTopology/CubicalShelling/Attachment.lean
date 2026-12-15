/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.GeometricTopology.BallFace.Product
public import LeanPool.ExoticFourSphere.GeometricTopology.CubicalShelling.Sets

/-!
Certifying ball pairs and attaching faces in the cubical partition.
-/

namespace ExoticFourSphere

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
noncomputable section
namespace GeometricTopology.CubicalShelling

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
 [T2Space X] [T2Space Y] [T2Space Z]
 [CubicalPartition X] [CubicalPartition Y] [CubicalPartition Z]
 {n m k : ℕ}

/-- Data for encoded ball consisting of `U`, `R`, `ballPair`. -/
structure EncodedBall (X : Type) [TopologicalSpace X] [CubicalPartition X] (d : ℕ) where
   /-- U of `EncodedBall`, of type `EncodedSet X`. -/
   U : EncodedSet X
   /-- R of `EncodedBall`, of type `EncodedSet X`. -/
   R : EncodedSet X
   ballPair : BallPair d U.s R.s
/-- Data for encoded face consisting of `U`, `A`, `C`, `E`, `ballFace`. -/
structure EncodedFace (X : Type) [TopologicalSpace X] [CubicalPartition X] (n : ℕ) where
   /-- U of `EncodedFace`, of type `EncodedSet X`. -/
   U : EncodedSet X
   /-- A of `EncodedFace`, of type `EncodedSet X`. -/
   A : EncodedSet X
   /-- C of `EncodedFace`, of type `EncodedSet X`. -/
   C : EncodedSet X
   /-- E of `EncodedFace`, of type `EncodedSet X`. -/
   E : EncodedSet X
   ballFace : BallFace n U.s A.s C.s E.s

/-- Take the product with an encoded ball, using the product boundary. -/
def EncodedBall.prod (p : EncodedBall X n) (q : EncodedBall Y m) : EncodedBall (X×Y) (n + m) :=
 ⟨p.U ×ⁿ q.U, p.R ×ⁿ q.U ∪ p.U ×ⁿ q.R, p.ballPair.prod q.ballPair⟩

/-- Exchange the attaching face and the complementary face. -/
def EncodedFace.inv (p : EncodedFace X n) : EncodedFace X n :=
    ⟨p.U, p.C, p.A, p.E, p.ballFace.swap_faces⟩

/-- Take the product with an encoded ball, using the product boundary. -/
def EncodedFace.prod (p : EncodedFace X n) (q : EncodedBall Y m) : EncodedFace (X×Y) (n + m) :=
 ⟨p.U ×ⁿ q.U, p.A ×ⁿ q.U, p.U ×ⁿ q.R ∪ p.C ×ⁿ q.U, p.A ×ⁿ q.R ∪ p.E ×ⁿ q.U,
   p.ballFace.prod_right q.ballPair⟩

/-- Multiply a ball by an encoded face with the attaching face in the second factor. -/
def EncodedBall.prodFace (p : EncodedBall X n) (q : EncodedFace Y m) : EncodedFace (X×Y) (n + m) :=
 ⟨p.U ×ⁿ q.U, p.U ×ⁿ q.A, p.R ×ⁿ q.U ∪ p.U ×ⁿ q.C, p.R ×ⁿ q.A ∪ p.U ×ⁿ q.E,
   q.ballFace.prod_left p.ballPair⟩

/-- Multiply two balls and an encoded face, retaining the attaching face. -/
def tripleProductFace (p : EncodedBall X n) (q : EncodedBall Y m) (r : EncodedFace Z k) :
    EncodedFace ((X×Y)×Z) (n + m + k) :=
 let O := p.U ×ⁿ q.R ×ⁿ r.U ∪ p.U ×ⁿ q.U ×ⁿ r.A
 let N := p.R ×ⁿ q.U ×ⁿ r.U ∪ p.U ×ⁿ q.U ×ⁿ r.C
 ⟨p.U ×ⁿ q.U ×ⁿ r.U, O, N, O ∩ N, BallFace.triple_prod p.ballPair q.ballPair r.ballFace⟩

/-- Attach an encoded face to a ball along the tested intersection and update its boundary. -/
def EncodedBall.add (p : EncodedBall X (n + 1)) (q : EncodedFace X n)
    (test : (p.U ∩ q.U).bits = q.A.bits) (face : (q.A ∩ p.R).bits = q.A.bits) :
    EncodedBall X (n + 1) := ⟨p.U ∪ q.U, p.R \ q.A ∪ q.C,
       p.ballPair.attach_face q.ballFace ((p.U ∩ q.U).eq q.A test) (q.A.sub p.R face)⟩

omit [T2Space X] in
lemma EncodedBall.ballPair_of_eq (p : EncodedBall X n) (u r : EncodedSet X)
    (e : p.U.bits = u.bits) (g : p.R.bits = r.bits) : BallPair n u.s r.s := by
 convert! p.ballPair using 1
 · exact u.eq _ e.symm
 exact r.eq _ g.symm

/-- Negative endpoint defined by `⟨negativeEnd, EncodedSet.empty ℝ, BallPair.point (-1)⟩`. -/
def negativeEndpoint : EncodedBall ℝ 0 := ⟨negativeEnd, EncodedSet.empty ℝ, BallPair.point (-1)⟩
/-- Positive endpoint defined by `⟨positiveEnd, EncodedSet.empty ℝ, BallPair.point 1⟩`. -/
def positiveEndpoint : EncodedBall ℝ 0 := ⟨positiveEnd, EncodedSet.empty ℝ, BallPair.point 1⟩

/-- The unit interval as an encoded one-dimensional ball with two boundary points. -/
def segmentBall : EncodedBall ℝ 1 := ⟨unitSegment, negativeEnd ∪ positiveEnd, by
   have h := (EmbeddedArc.unorderedInterval (show (-1 : ℝ) ≠ 1 by norm_num)).intervalPair
   rw [uIcc_of_le (show (-1 : ℝ) ≤ 1 by norm_num)] at h
   exact h⟩

/-- The unit interval with its negative endpoint selected as the attaching face. -/
def negativeFace : EncodedFace ℝ 0 :=
    ⟨unitSegment, negativeEnd, positiveEnd, EncodedSet.empty ℝ, segmentBall.ballPair,
      negativeEndpoint.ballPair, positiveEndpoint.ballPair, by
 ext x; change x = -1 ∧ x = 1 ↔ False; exact iff_of_false (by rintro ⟨rfl, h⟩; norm_num at h) id⟩
/-- Positive face defined by `negativeFace.inv`. -/
def positiveFace : EncodedFace ℝ 0 := negativeFace.inv

-- for density
/-- Form the product of two encoded balls. -/
scoped infixl:68 " ⊠ᵒ " => EncodedBall.prod
/-- Take the product of an encoded ball and a face of the second ball. -/
scoped infixl:68 " ◁ᵒ " => EncodedBall.prodFace
/-- Take the product of a face of the first ball and an encoded ball. -/
scoped infixl:68 " ▷ᵒ " => EncodedFace.prod
-- points toward spur? arrow expression ◁ F where F on right.

end GeometricTopology.CubicalShelling

end

end

end ExoticFourSphere
