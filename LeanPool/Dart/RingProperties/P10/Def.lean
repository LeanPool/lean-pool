/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import Mathlib.RingTheory.Nilpotent.Defs

/-! # Database of Ring Theory property 000010 -/

@[expose] public section

namespace DartLean

/-- DaRT property 000010, reduced. -/
@[dart_property]
def P10 : SymmetricRingProperty where
  toPred R := IsReduced R
  well_defined φ _ := isReduced_of_injective φ.symm.toMonoidWithZeroHom φ.symm.injective
  symmetric _ := inferInstance

section

universe v w

private theorem P10.transfer {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : IsReduced R) : IsReduced S :=
  isReduced_of_injective φ.symm.toMonoidWithZeroHom φ.symm.injective

/-- `P10` ("reduced") is invariant under `ULift`. -/
theorem P10.ulift_iff : RingPropertyULifts.{v, w} P10 P10 := fun {R : Type v} [Ring R] =>
  ⟨P10.transfer (ULift.ringEquiv : ULift.{w} R ≃+* R),
   P10.transfer (ULift.ringEquiv : ULift.{w} R ≃+* R).symm⟩

end

end DartLean
