/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty

/-! # Database of Ring Theory property 000162 -/

@[expose] public section

namespace DartLean

/-- DaRT property 000162, anti-automorphic. -/
@[dart_property]
def P162 : SymmetricRingProperty where
  toPred R := Nonempty (R ≃+* Rᵐᵒᵖ)
  well_defined φ h := by
    obtain ⟨ψ⟩ := h
    exact ⟨(φ.symm.trans ψ).trans (RingEquiv.op φ)⟩
  symmetric h := by
    obtain ⟨ψ⟩ := h
    exact ⟨ψ.symm.trans (RingEquiv.opOp _)⟩

section

universe v w

/-- Heterogeneous transfer of `P162`'s predicate (`R ≅ Rᵐᵒᵖ`) along a ring isomorphism. -/
theorem P162.of_ringEquiv {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : Nonempty (R ≃+* Rᵐᵒᵖ)) : Nonempty (S ≃+* Sᵐᵒᵖ) := by
  obtain ⟨ψ⟩ := h
  exact ⟨(φ.symm.trans ψ).trans (RingEquiv.op φ)⟩

/-- `P162` is invariant under `ULift`. -/
theorem P162.ulift_iff : RingPropertyULifts.{v, w} P162 P162 := fun {R : Type v} [Ring R] =>
  ⟨fun h => P162.of_ringEquiv ULift.ringEquiv h, fun h => P162.of_ringEquiv ULift.ringEquiv.symm h⟩

/-- On an anti-automorphic ring every property holds on the left iff it holds on the right. -/
theorem P162.left_iff_right {R : Type*} [Ring R] (P : RingProperty) (h : P162 R) :
    P.left R ↔ P.right R := by
  obtain ⟨ψ⟩ := h
  exact ⟨P.well_defined ψ, P.well_defined ψ.symm⟩

end

end DartLean
