/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty

/-! # Database of Ring Theory property 000035 -/

@[expose] public section

namespace DartLean

/-- DaRT property 000035, reversible. -/
@[dart_property]
def P35 : SymmetricRingProperty where
  toPred R := ∀ a b : R, a * b = 0 → b * a = 0
  well_defined {R S} _ _ φ h a b hab := by
    refine φ.symm.map_eq_zero_iff.mp ?_
    rw [map_mul]
    exact  h _ _ (φ.injective (by simpa))
  symmetric {R} _ h a b hab := by
    have := h _ _ (by simpa using congrArg MulOpposite.unop hab)
    exact MulOpposite.unop_injective (by simpa)

section

universe v w

private theorem P35.transfer {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : ∀ a b : R, a * b = 0 → b * a = 0) : ∀ a b : S, a * b = 0 → b * a = 0 := by
  intro a b hab
  refine φ.symm.map_eq_zero_iff.mp ?_
  rw [map_mul]
  exact h _ _ (φ.injective (by simpa))

/-- `P35` ("reversible") is invariant under `ULift`. -/
theorem P35.ulift_iff : RingPropertyULifts.{v, w} P35 P35 := fun {R : Type v} [Ring R] =>
  ⟨P35.transfer (ULift.ringEquiv : ULift.{w} R ≃+* R),
   P35.transfer (ULift.ringEquiv : ULift.{w} R ≃+* R).symm⟩

end

end DartLean
