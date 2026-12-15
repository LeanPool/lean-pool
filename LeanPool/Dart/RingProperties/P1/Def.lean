/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty

/-! # Database of Ring Theory property 000001 -/

@[expose] public section

-- TODO PR?
@[to_additive]
lemma MulEquiv.isMulCommutative_iff {M N F : Type*} [Mul M] [Mul N] [EquivLike F M N]
    [MulEquivClass F M N] (f : F) :
    IsMulCommutative M ↔ IsMulCommutative N :=
  ⟨fun _ ↦ (f : M ≃* N).surjective.isMulCommutative, fun _ ↦ (f : M ≃*
    N).symm.surjective.isMulCommutative⟩

namespace DartLean

/-- DaRT property 000001, commutative. -/
@[dart_property]
def P1 : SymmetricRingProperty where
  toPred R := IsMulCommutative R
  well_defined φ h := MulEquiv.isMulCommutative_iff φ |>.mp h
  symmetric _ := inferInstance

section

universe v w

/-- `P1` ("commutative") is invariant under `ULift`. -/
theorem P1.ulift_iff : RingPropertyULifts.{v, w} P1 P1 := fun {R : Type v} [Ring R] =>
  MulEquiv.isMulCommutative_iff (ULift.ringEquiv : ULift.{w} R ≃+* R)

end

end DartLean
