/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import Mathlib.RingTheory.PrincipalIdealDomain

/-! # Database of Ring Theory property 000066 -/

@[expose] public section

namespace DartLean

/-- DaRT property 000066, principal ideal ring. -/
@[dart_property]
def P66 : RingProperty where
  toPred R := IsPrincipalIdealRing R
  well_defined φ _ := IsPrincipalIdealRing.of_surjective φ.toRingHom φ.surjective

section

universe v w

/-- `P66` (principal ideal ring) is invariant under `ULift`. -/
theorem P66.ulift_iff : RingPropertyULifts.{v, w} P66 P66 := fun {R : Type v} [Ring R] => by
  constructor
  · intro h
    have h' : IsPrincipalIdealRing (ULift.{w} R) := h
    have hsurj : Function.Surjective (ULift.ringEquiv.toRingHom : ULift.{w} R →+* R) :=
      ULift.ringEquiv.surjective
    exact IsPrincipalIdealRing.of_surjective ULift.ringEquiv.toRingHom hsurj
  · intro h
    have h' : IsPrincipalIdealRing R := h
    have hsurj : Function.Surjective (ULift.ringEquiv.symm.toRingHom : R →+* ULift.{w} R) :=
      ULift.ringEquiv.symm.surjective
    exact IsPrincipalIdealRing.of_surjective ULift.ringEquiv.symm.toRingHom hsurj

end

end DartLean
