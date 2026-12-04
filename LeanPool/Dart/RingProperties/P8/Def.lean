/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty

/-! # Database of Ring Theory property 000008 -/

@[expose] public section

namespace DartLean

/-- DaRT property 000008, domain. -/
@[dart_property]
def P8 : SymmetricRingProperty where
  toPred R := IsDomain R
  well_defined φ h := φ.isDomain_iff.mp h
  symmetric _ := inferInstance

section

universe v w

/-- `P8` is invariant under `ULift`, so facts about `Type`-rings transfer to every universe. -/
theorem P8.ulift_iff : RingPropertyULifts.{v, w} P8 P8 := fun {R : Type v} [Ring R] =>
  ⟨fun h => (ULift.ringEquiv : ULift.{w} R ≃+* R).isDomain_iff.mp h,
   fun h => (ULift.ringEquiv : ULift.{w} R ≃+* R).isDomain_iff.mpr h⟩

end

end DartLean
