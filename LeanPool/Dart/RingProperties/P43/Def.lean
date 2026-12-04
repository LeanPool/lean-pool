/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import Mathlib.Basic.Finite.Defs

/-! # Database of Ring Theory property 000043 -/

@[expose] public section

namespace DartLean

/-- DaRT property 000043, finite. -/
@[dart_property]
def P43 : SymmetricRingProperty where
  toPred R := Finite R
  well_defined φ _ := Finite.ofBijective φ.bijective
  symmetric _ := Finite.ofBijective MulOpposite.op_bijective

section

universe v w

private theorem P43.transfer {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : Finite R) : Finite S := Finite.ofBijective φ.bijective

/-- `P43` ("finite") is invariant under `ULift`. -/
theorem P43.ulift_iff : RingPropertyULifts.{v, w} P43 P43 := fun {R : Type v} [Ring R] =>
  ⟨P43.transfer (ULift.ringEquiv : ULift.{w} R ≃+* R),
   P43.transfer (ULift.ringEquiv : ULift.{w} R ≃+* R).symm⟩

end

end DartLean
