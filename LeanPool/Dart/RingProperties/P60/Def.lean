/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import Mathlib.Algebra.Ring.CharZero

/-! # Database of Ring Theory property 000060 -/

@[expose] public section

namespace DartLean

/-- DaRT property 000060, characteristic 0 field. -/
@[dart_property]
def P60 : SymmetricRingProperty := .ofFieldProperty
  (fun R ↦ CharZero R)
  (fun φ h ↦ (φ.toRingHom.charZero_iff φ.injective).mp h)

section

universe v w

/-- `P60` (characteristic zero) is invariant under `ULift`. -/
theorem P60.ulift_iff : RingPropertyULifts.{v, w} P60 P60 := fun {R : Type v} [Ring R] => by
  constructor
  · rintro ⟨hf, halg⟩
    let := hf.toField
    have hfR : IsField R := MulEquiv.isField hf ULift.ringEquiv.symm.toMulEquiv
    let := hfR.toField
    have hinj : Function.Injective (ULift.ringEquiv.toRingHom : ULift.{w} R →+* R) :=
      ULift.ringEquiv.injective
    exact ⟨hfR, (RingHom.charZero_iff hinj).mp halg⟩
  · rintro ⟨hf, halg⟩
    let := hf.toField
    have hfU : IsField (ULift.{w} R) := MulEquiv.isField hf ULift.ringEquiv.toMulEquiv
    let := hfU.toField
    have hinj : Function.Injective (ULift.ringEquiv.symm.toRingHom : R →+* ULift.{w} R) :=
      ULift.ringEquiv.symm.injective
    exact ⟨hfU, (RingHom.charZero_iff hinj).mp halg⟩

end

end DartLean
