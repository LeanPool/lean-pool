/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import Mathlib.Algebra.Group.Idempotent

/-! # Database of Ring Theory property 000037 -/

@[expose] public section

namespace DartLean

/-- DaRT property 000037, strongly connected. -/
@[dart_property]
def P37 : SymmetricRingProperty where
  toPred R := ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1
  well_defined {R S} _ _ φ h f hf := by
    rcases h (φ.symm f) (hf.map φ.symm) with h | h
    · exact .inl <| φ.symm.injective (by simp [h])
    · exact .inr <| φ.symm.injective (by simp [h])
  symmetric {R} _ h e he := by
    -- TODO: Should be upstream
    have heu : IsIdempotentElem e.unop := by
      simpa [IsIdempotentElem] using congrArg MulOpposite.unop he.eq
    rcases h e.unop heu with h | h
    · exact Or.inl <| MulOpposite.unop_injective (by simpa using h)
    · exact Or.inr <| MulOpposite.unop_injective (by simpa using h)

section

universe v w

private theorem P37.transfer {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1) :
    ∀ f : S, IsIdempotentElem f → f = 0 ∨ f = 1 := by
  intro f hf
  rcases h (φ.symm f) (hf.map φ.symm) with h | h
  · exact .inl <| φ.symm.injective (by simp [h])
  · exact .inr <| φ.symm.injective (by simp [h])

/-- `P37` is invariant under `ULift`. -/
theorem P37.ulift_iff : RingPropertyULifts.{v, w} P37 P37 := fun {R : Type v} [Ring R] =>
  ⟨P37.transfer (ULift.ringEquiv : ULift.{w} R ≃+* R),
   P37.transfer (ULift.ringEquiv : ULift.{w} R ≃+* R).symm⟩

end

end DartLean
