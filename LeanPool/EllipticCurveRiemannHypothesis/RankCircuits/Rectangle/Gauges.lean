/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank: sparse legality / station / port. -/
module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rectangle.Tail
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rectangle.TensorLift
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.HX.Iso

/-! # Integer matrices, tensor units and diagonal characters -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open scoped Classical in
/-- Divisibility against arbitrary units specializing to 1. -/
def UniversalOrder {L J : Type} [Finite L] (A B : Matrix L L ℤ) (label : L → J)
    (k : L → ℤ) (h : ℕ) : Prop :=
  letI := Fintype.ofFinite L
  ∀ (R : Type) [CommRing R] (I : Ideal R) (ξ : J → Rˣ), (∀ j, (ξ j - 1 : R) ∈ I) →
    ∀ i j, (A.map (Int.castRingHom R) *
      Matrix.diagonal (fun l => ((ξ (label l) ^ k l : Rˣ) : R)) *
      B.map (Int.castRingHom R)) i j ∈ I ^ h

open scoped Classical in
/-- `f` has a tensor lift at `p` and `‖v (f σ)‖ = 1` for every `σ` and embedding `v`. -/
def TensorUnit {K : Type} [Field K] [NumberField K] (p : Nat.Primes) (f : Gal(K/ℚ) → K) : Prop :=
  TensorLift p f ∧ ∀ σ (v : FinEmb K p), ‖v (f σ)‖ = 1

namespace NF

open scoped Classical in
/-- The internal form of `TensorUnit` for a function on the Galois group. -/
@[internal] def TensorUnit (k : NF) (p : HPrime) (f : k.Gal ⟶ᵢ k.K) := ★(Square.TensorUnit p f)

end NF

namespace Params
variable (z : Params)

open scoped Classical in
/-- The internal object of square integer matrices indexed by `L`. -/
@[internal] def intSquare : NSA.Obj := ★[L := z.L](Matrix L L ℤ)

open scoped Classical in
/-- The integer matrix `A` viewed as a matrix over the number field. -/
@[internal] def fromInt (A : z.intSquare) : z.mat :=
  ★(A.map (Int.castRingHom _))

open scoped Classical in
theorem ok_fromInt (A : z.intSquare) : z.OK (z.fromInt A) := by
  standardize; exact fun _ _ => isIntegral_intCast _

variable {J : NSA.Obj.{0}}

open scoped Classical in
/-- The internal predicate `UniversalOrder A B label k h` for integer matrices `A` and `B`. -/
@[internal] def HasOrder (A B : z.intSquare) (label : z.L ⟶ᵢ J)
    (k : z.L ⟶ᵢ fixed ℤ) (h : ℕˢ) :=
  ★[f := z.finite](letI := f; UniversalOrder A B label k h)

open scoped Classical in
/-- For each Galois element `σ`, the diagonal matrix with entries `f (label l) σ ^ k l`. -/
@[internal] def spin (f : J ⟶ᵢ z.k.Gal ⟶ᵢ z.k.K)
    (label : z.L ⟶ᵢ J) (k : z.L ⟶ᵢ fixed ℤ) : z.branch :=
  ★(fun σ => Matrix.diagonal (fun l => f (label l) σ ^ k l))

end Params

open HX

open scoped Classical in
/-- Gauge correction on a raw trial, by inverse powers of lifted units. -/
structure Gauges (z : Plates true) : Prop where
  correct {s : Slot} {p : HPrime} {J : NSA.Obj.{0}}
      (f : J ⟶ᵢ z.k.Gal ⟶ᵢ z.k.K)
      (label : z.L ⟶ᵢ J) (k : z.L ⟶ᵢ fixed ℤ) :
    z.Live s → z.Has p → (∀ j, z.k.TensorUnit p (f j)) →
    ∃ U : (z.Y s p .sep).Aut,
      U.hom.image (z.changeY s p .canon .sep).range =
        (z.changeY s p .canon .sep).range ∧
      ∀ {A B h}, z.HasOrder A B label k h → ∀ i,
      ((z.verY s p .sep .sep (z.fromInt A)).comp
        (U.hom.comp
        ((z.brY s p .sep .sep (z.spin f label k)).comp
        (z.verY s p .sep .sep (z.fromInt B))))).image
          (z.tailY s p .sep i) ≤ z.tailY s p .sep (i+h)

  sep_surj {s t p} :
    z.Live s → z.Has p → t ≤ s → (z.resY s t p .sep).Surjective

end OAI.NumberTheory.RankCircuits.Square
