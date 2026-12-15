/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import Mathlib.RingTheory.SimpleRing.Congr

/-! # Database of Ring Theory property 000003 -/

@[expose] public section

namespace DartLean

/-- DaRT property 000003, simple. -/
@[dart_property]
def P3 : SymmetricRingProperty where
  toPred R := IsSimpleRing R
  well_defined φ h := IsSimpleRing.of_ringEquiv φ h
  symmetric _ := inferInstance

section

universe v w

/-- `P3` ("simple ring") is invariant under `ULift`. -/
theorem P3.ulift_iff : RingPropertyULifts.{v, w} P3 P3 := fun {R : Type v} [Ring R] =>
  ⟨fun h => IsSimpleRing.of_ringEquiv (ULift.ringEquiv : ULift.{w} R ≃+* R) h,
   fun h => IsSimpleRing.of_ringEquiv (ULift.ringEquiv : ULift.{w} R ≃+* R).symm h⟩

end

end DartLean
