/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty

/-! # Database of Ring Theory property 000041 -/

@[expose] public section

namespace DartLean

/-- DaRT property 000041, Dedekind finite. -/
@[dart_property]
def P41 : SymmetricRingProperty where
  toPred R := IsDedekindFiniteMonoid R
  well_defined φ h := (MulEquivClass.isDedekindFiniteMonoid_iff φ).mp h
  symmetric _ := inferInstance

section

universe v w

private theorem P41.transfer {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : IsDedekindFiniteMonoid R) : IsDedekindFiniteMonoid S :=
  (MulEquivClass.isDedekindFiniteMonoid_iff φ).mp h

/-- `P41` is invariant under `ULift`. -/
theorem P41.ulift_iff : RingPropertyULifts.{v, w} P41 P41 := fun {R : Type v} [Ring R] =>
  ⟨P41.transfer (ULift.ringEquiv : ULift.{w} R ≃+* R),
   P41.transfer (ULift.ringEquiv : ULift.{w} R ≃+* R).symm⟩

end

end DartLean
