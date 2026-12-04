/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import Mathlib.RingTheory.LocalRing.Defs
public import Mathlib.RingTheory.LocalRing.RingHom.Basic

/-! # Database of Ring Theory property 000023 -/

@[expose] public section

namespace DartLean

/-- DaRT property 000023, local. -/
@[dart_property]
def P23 : SymmetricRingProperty where
  toPred R := IsLocalRing R
  well_defined φ _ := φ.isLocalRing
  symmetric _ := inferInstance

section

universe v w

private theorem P23.transfer {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : IsLocalRing R) : IsLocalRing S := φ.isLocalRing

/-- `P23` ("local ring") is invariant under `ULift`. -/
theorem P23.ulift_iff : RingPropertyULifts.{v, w} P23 P23 := fun {R : Type v} [Ring R] =>
  ⟨P23.transfer (ULift.ringEquiv : ULift.{w} R ≃+* R),
   P23.transfer (ULift.ringEquiv : ULift.{w} R ≃+* R).symm⟩

end

end DartLean
