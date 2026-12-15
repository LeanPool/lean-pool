/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty

/-! # Database of Ring Theory property 000057 -/

@[expose] public section

namespace DartLean

/-- DaRT property 000057, quadratically closed field. -/
@[dart_property]
def P57 : SymmetricRingProperty := .ofFieldProperty
  (fun R ↦ ∀ x : R, ∃ y : R, x = y * y)
  (fun φ hsq x ↦ by
    obtain ⟨y, hy⟩ := hsq (φ.symm x)
    refine ⟨φ y, by simpa using congrArg φ hy⟩)

section

universe v w

private theorem P57.transfer {R : Type*} {S : Type*} [Field R] [Field S] (φ : R ≃+* S)
    (h : ∀ x : R, ∃ y : R, x = y * y) : ∀ x : S, ∃ y : S, x = y * y := fun x => by
  obtain ⟨y, hy⟩ := h (φ.symm x)
  exact ⟨φ y, by simpa using congrArg φ hy⟩

/-- `P57` (every element is a square) is invariant under `ULift`. -/
theorem P57.ulift_iff : RingPropertyULifts.{v, w} P57 P57 := fun {R : Type v} [Ring R] => by
  constructor
  · rintro ⟨hf, halg⟩
    let := hf.toField
    have hfR : IsField R := MulEquiv.isField hf ULift.ringEquiv.symm.toMulEquiv
    let := hfR.toField
    exact ⟨hfR, P57.transfer ULift.ringEquiv halg⟩
  · rintro ⟨hf, halg⟩
    let := hf.toField
    have hfU : IsField (ULift.{w} R) := MulEquiv.isField hf ULift.ringEquiv.toMulEquiv
    let := hfU.toField
    exact ⟨hfU, P57.transfer ULift.ringEquiv.symm halg⟩

end

end DartLean
