/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.RingTheory.SimpleModule.WedderburnArtin

/-! # Database of Ring Theory property 000005 -/

@[expose] public section

namespace DartLean

/-- DaRT property 000005, semisimple. -/
@[dart_property]
def P5 : SymmetricRingProperty where
  toPred R := IsSemisimpleRing R
  well_defined φ _ := RingEquiv.isSemisimpleRing φ
  symmetric _ := inferInstance

section

universe v w

private theorem P5.transfer {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : IsSemisimpleRing R) : IsSemisimpleRing S := RingEquiv.isSemisimpleRing φ

/-- `P5` ("semisimple ring") is invariant under `ULift`. -/
theorem P5.ulift_iff : RingPropertyULifts.{v, w} P5 P5 := fun {R : Type v} [Ring R] =>
  ⟨P5.transfer (ULift.ringEquiv : ULift.{w} R ≃+* R),
   P5.transfer (ULift.ringEquiv : ULift.{w} R ≃+* R).symm⟩

end

end DartLean
