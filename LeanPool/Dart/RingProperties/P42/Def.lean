/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Matrix.Basic

/-! # Database of Ring Theory property 000042 -/

@[expose] public section

namespace DartLean

/-- DaRT property 000042, stably finite. -/
@[dart_property]
def P42 : SymmetricRingProperty where
  toPred R := IsStablyFiniteRing R
  well_defined φ h := (RingEquiv.isStablyFiniteRing_iff φ).mp h
  symmetric _ := inferInstance

section

universe v w

private theorem P42.transfer {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : IsStablyFiniteRing R) : IsStablyFiniteRing S :=
  (RingEquiv.isStablyFiniteRing_iff φ).mp h

/-- `P42` is invariant under `ULift`. -/
theorem P42.ulift_iff : RingPropertyULifts.{v, w} P42 P42 := fun {R : Type v} [Ring R] =>
  ⟨P42.transfer (ULift.ringEquiv : ULift.{w} R ≃+* R),
   P42.transfer (ULift.ringEquiv : ULift.{w} R ≃+* R).symm⟩

end

end DartLean
