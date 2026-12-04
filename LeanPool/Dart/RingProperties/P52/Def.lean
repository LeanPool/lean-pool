/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import Mathlib.Algebra.Group.Idempotent
public import Mathlib.Algebra.Group.Units.Opposite

/-! # Database of Ring Theory property 000052 -/

@[expose] public section

namespace DartLean

/-- DART's `PROP_000052`, "clean": every element of `R` is the sum of a unit and an idempotent. -/
@[dart_property]
def P52 : SymmetricRingProperty where
  toPred R := ∀ a : R, ∃ e u : R, IsIdempotentElem e ∧ IsUnit u ∧ a = e + u
  well_defined {R S} _ _ φ h := by
    intro b
    obtain ⟨e, u, he, hu, hb⟩ := h (φ.symm b)
    refine ⟨φ e, φ u, ?_, IsUnit.map (φ : R →+* S) hu, ?_⟩
    · simpa [IsIdempotentElem] using congrArg φ he
    · simpa using congrArg φ hb
  symmetric {R} _ h := by
    intro a
    obtain ⟨e, u, he, hu, ha⟩ := h a.unop
    refine ⟨MulOpposite.op e, MulOpposite.op u, ?_, IsUnit.op hu, ?_⟩
    · have := congrArg MulOpposite.op he
      simpa [IsIdempotentElem] using this
    · apply MulOpposite.unop_injective
      simpa using ha

section

universe v w

/-- The `P52.well_defined` argument, restated heterogeneously. -/
theorem P52.transfer {R : Type*} {S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : ∀ a : R, ∃ e u : R, IsIdempotentElem e ∧ IsUnit u ∧ a = e + u) :
    ∀ a : S, ∃ e u : S, IsIdempotentElem e ∧ IsUnit u ∧ a = e + u := by
  intro b
  obtain ⟨e, u, he, hu, hb⟩ := h (φ.symm b)
  refine ⟨φ e, φ u, ?_, IsUnit.map (φ : R →+* S) hu, ?_⟩
  · simpa [IsIdempotentElem] using congrArg φ he
  · simpa using congrArg φ hb

/-- `P52` (clean) is invariant under `ULift`. -/
theorem P52.ulift_iff : RingPropertyULifts.{v, w} P52 P52 := fun {R : Type v} [Ring R] =>
  ⟨P52.transfer ULift.ringEquiv, P52.transfer ULift.ringEquiv.symm⟩

end

end DartLean
