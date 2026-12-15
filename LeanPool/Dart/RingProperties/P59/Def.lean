/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty

/-! # Database of Ring Theory property 000059 -/

@[expose] public section

namespace DartLean

/-- DaRT property 000059, Pythagorean field. -/
@[dart_property]
def P59 : SymmetricRingProperty := .ofFieldProperty
  (fun R ↦ ∀ x y : R, ∃ z : R, x * x + y * y = z * z)
  (fun φ h x y ↦ by
    obtain ⟨z, hz⟩ := h (φ.symm x) (φ.symm y)
    refine ⟨φ z, by simpa using congrArg φ hz⟩)

section

universe v w

private theorem P59.transfer {R : Type*} {S : Type*} [Field R] [Field S] (φ : R ≃+* S)
    (h : ∀ x y : R, ∃ z : R, x * x + y * y = z * z) :
    ∀ x y : S, ∃ z : S, x * x + y * y = z * z := fun x y => by
  obtain ⟨z, hz⟩ := h (φ.symm x) (φ.symm y)
  exact ⟨φ z, by simpa using congrArg φ hz⟩

/-- `P59` (sum of two squares is a square) is invariant under `ULift`. -/
theorem P59.ulift_iff : RingPropertyULifts.{v, w} P59 P59 := fun {R : Type v} [Ring R] => by
  constructor
  · rintro ⟨hf, halg⟩
    let := hf.toField
    have hfR : IsField R := MulEquiv.isField hf ULift.ringEquiv.symm.toMulEquiv
    let := hfR.toField
    exact ⟨hfR, P59.transfer ULift.ringEquiv halg⟩
  · rintro ⟨hf, halg⟩
    let := hf.toField
    have hfU : IsField (ULift.{w} R) := MulEquiv.isField hf ULift.ringEquiv.toMulEquiv
    let := hfU.toField
    exact ⟨hfU, P59.transfer ULift.ringEquiv.symm halg⟩

end

end DartLean
