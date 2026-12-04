/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import Mathlib.Algebra.Group.Idempotent

/-! # Database of Ring Theory property 000040 -/

@[expose] public section

namespace DartLean

/-- DaRT property 000040, Abelian. -/
@[dart_property]
def P40 : SymmetricRingProperty where
  toPred R := ∀ e : R, IsIdempotentElem e → ∀ x : R, e * x = x * e
  well_defined φ h f hf y :=
    φ.symm.injective <| by simpa using h _ (hf.map φ.symm) _
  symmetric {R} _ h e he x := by
    have heu : IsIdempotentElem e.unop := by
      simpa [IsIdempotentElem] using congrArg MulOpposite.unop he.eq
    exact MulOpposite.unop_injective (by simpa using (h e.unop heu x.unop).symm)

section

universe v w

private theorem P40.transfer {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : ∀ e : R, IsIdempotentElem e → ∀ x : R, e * x = x * e) :
    ∀ f : S, IsIdempotentElem f → ∀ y : S, f * y = y * f := fun f hf y =>
  φ.symm.injective <| by simpa using h _ (hf.map φ.symm) _

/-- `P40` is invariant under `ULift`. -/
theorem P40.ulift_iff : RingPropertyULifts.{v, w} P40 P40 := fun {R : Type v} [Ring R] =>
  ⟨P40.transfer (ULift.ringEquiv : ULift.{w} R ≃+* R),
   P40.transfer (ULift.ringEquiv : ULift.{w} R ≃+* R).symm⟩

end

end DartLean
