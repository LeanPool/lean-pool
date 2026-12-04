/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import Mathlib.Algebra.Star.Basic

/-! # Database of Ring Theory property 000163 -/

@[expose] public section

namespace DartLean

/-- `StarRing` bundles a `star` involution as data (an anti-automorphism), so — like `OreSet`
(`P94`) — the DART property "involutive" is phrased as `Nonempty (StarRing R)`: an involution
merely has to *exist*. Given one on `R`, conjugating by `φ` produces one on `S`. -/
@[dart_property]
def P163 : SymmetricRingProperty where
  toPred R := Nonempty (StarRing R)
  well_defined {R S} _ _ φ h := by
    obtain ⟨sr⟩ := h
    let := sr
    let starS : Star S := ⟨fun s => φ (star (φ.symm s))⟩
    let := starS
    have hinvS : Function.Involutive (star : S → S) := fun s => by
      change φ (star (φ.symm (φ (star (φ.symm s))))) = s
      simp [star_involutive (φ.symm s)]
    let invS : InvolutiveStar S := { starS with star_involutive := hinvS }
    let := invS
    have hmulS : ∀ a b : S, star (a * b) = star b * star a := fun a b => by
      change φ (star (φ.symm (a * b))) = φ (star (φ.symm b)) * φ (star (φ.symm a))
      simp [star_mul (φ.symm a) (φ.symm b)]
    let starMulS : StarMul S := { invS with star_mul := hmulS }
    let := starMulS
    have haddS : ∀ a b : S, star (a + b) = star a + star b := fun a b => by
      change φ (star (φ.symm (a + b))) = φ (star (φ.symm a)) + φ (star (φ.symm b))
      simp [star_add (φ.symm a) (φ.symm b)]
    exact ⟨{ starMulS with star_add := haddS }⟩
  symmetric {R} _ h := by
    obtain ⟨sr⟩ := h
    let := sr
    let starOp : Star Rᵐᵒᵖ := ⟨fun a => MulOpposite.op (star a.unop)⟩
    let := starOp
    have hinvOp : Function.Involutive (star : Rᵐᵒᵖ → Rᵐᵒᵖ) := fun a => by
      change MulOpposite.op (star (MulOpposite.op (star a.unop)).unop) = a
      simp [star_involutive a.unop]
    let invOp : InvolutiveStar Rᵐᵒᵖ := { starOp with star_involutive := hinvOp }
    let := invOp
    have hmulOp : ∀ a b : Rᵐᵒᵖ, star (a * b) = star b * star a := fun a b => by
      change MulOpposite.op (star (a * b).unop) =
        MulOpposite.op (star b.unop) * MulOpposite.op (star a.unop)
      simp [MulOpposite.unop_mul, star_mul b.unop a.unop, MulOpposite.op_mul]
    let starMulOp : StarMul Rᵐᵒᵖ := { invOp with star_mul := hmulOp }
    let := starMulOp
    have haddOp : ∀ a b : Rᵐᵒᵖ, star (a + b) = star a + star b := fun a b => by
      change MulOpposite.op (star (a + b).unop) =
        MulOpposite.op (star a.unop) + MulOpposite.op (star b.unop)
      simp [MulOpposite.unop_add, star_add a.unop b.unop]
    exact ⟨{ starMulOp with star_add := haddOp }⟩

section

universe v w

/-- Heterogeneous transfer of `P163`'s predicate (existence of a `StarRing` structure) along a
ring isomorphism. -/
theorem P163.of_ringEquiv {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : Nonempty (StarRing R)) : Nonempty (StarRing S) := by
  obtain ⟨sr⟩ := h
  let := sr
  let starS : Star S := ⟨fun s => φ (star (φ.symm s))⟩
  let := starS
  have hinvS : Function.Involutive (star : S → S) := fun s => by
    change φ (star (φ.symm (φ (star (φ.symm s))))) = s
    simp [star_involutive (φ.symm s)]
  let invS : InvolutiveStar S := { starS with star_involutive := hinvS }
  let := invS
  have hmulS : ∀ a b : S, star (a * b) = star b * star a := fun a b => by
    change φ (star (φ.symm (a * b))) = φ (star (φ.symm b)) * φ (star (φ.symm a))
    simp [star_mul (φ.symm a) (φ.symm b)]
  let starMulS : StarMul S := { invS with star_mul := hmulS }
  let := starMulS
  have haddS : ∀ a b : S, star (a + b) = star a + star b := fun a b => by
    change φ (star (φ.symm (a + b))) = φ (star (φ.symm a)) + φ (star (φ.symm b))
    simp [star_add (φ.symm a) (φ.symm b)]
  exact ⟨{ starMulS with star_add := haddS }⟩

/-- `P163` is invariant under `ULift`. -/
theorem P163.ulift_iff : RingPropertyULifts.{v, w} P163 P163 := fun {R : Type v} [Ring R] =>
  ⟨fun h => P163.of_ringEquiv ULift.ringEquiv h, fun h => P163.of_ringEquiv ULift.ringEquiv.symm h⟩

end

end DartLean
