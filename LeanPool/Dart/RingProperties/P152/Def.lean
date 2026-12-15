/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import Mathlib.Algebra.Group.Idempotent

/-! # Database of Ring Theory property 000152 -/

@[expose] public section

namespace DartLean

/-- DaRT property 000152, Boolean. -/
@[dart_property]
def P152 : SymmetricRingProperty where
  toPred R := ∀ a : R, IsIdempotentElem a
  well_defined φ h b := by simpa [isIdempotentElem_iff] using congrArg φ <| h (φ.symm b)
  symmetric {R} _ h a := MulOpposite.unop_injective (h a.unop)

section

universe v w

/-- Heterogeneous transfer of `P152`'s predicate (every element idempotent) along a ring
isomorphism. -/
theorem P152.of_ringEquiv {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : ∀ a : R, IsIdempotentElem a) : ∀ b : S, IsIdempotentElem b := fun b => by
  simpa [isIdempotentElem_iff] using congrArg φ <| h (φ.symm b)

/-- `P152` is invariant under `ULift`. -/
theorem P152.ulift_iff : RingPropertyULifts.{v, w} P152 P152 := fun {R : Type v} [Ring R] =>
  ⟨fun h => P152.of_ringEquiv ULift.ringEquiv h, fun h => P152.of_ringEquiv ULift.ringEquiv.symm h⟩

end

end DartLean
