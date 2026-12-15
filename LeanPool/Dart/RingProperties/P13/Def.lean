/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty

/-! # Database of Ring Theory property 000013 -/

@[expose] public section

namespace DartLean

/-- DART's `PROP_000013`, "unit regular": for every `x` there is a *unit* `u` with `x = x * u
* x`. -/
@[dart_property]
def P13 : SymmetricRingProperty where
  toPred R := ∀ x : R, ∃ u : Rˣ, x = x * u * x
  well_defined {R S} _ _ φ h := by
    intro y
    obtain ⟨u, hu⟩ := h (φ.symm y)
    refine ⟨Units.map (φ : R →* S) u, ?_⟩
    simpa using congrArg φ hu
  symmetric {R} _ h := by
    intro a
    obtain ⟨u, hu⟩ := h a.unop
    refine ⟨⟨MulOpposite.op (u : R), MulOpposite.op ((u⁻¹ : Rˣ) : R), ?_, ?_⟩, ?_⟩
    · rw [← MulOpposite.op_mul]
      simp
    · rw [← MulOpposite.op_mul]
      simp
    · apply MulOpposite.unop_injective
      simpa [mul_assoc] using hu

section

universe v w

private theorem P13.transfer {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : ∀ x : R, ∃ u : Rˣ, x = x * u * x) : ∀ y : S, ∃ u : Sˣ, y = y * u * y := by
  intro y
  obtain ⟨u, hu⟩ := h (φ.symm y)
  refine ⟨Units.map (φ : R →* S) u, ?_⟩
  simpa using congrArg φ hu

/-- `P13` ("unit regular") is invariant under `ULift`. -/
theorem P13.ulift_iff : RingPropertyULifts.{v, w} P13 P13 := fun {R : Type v} [Ring R] =>
  ⟨P13.transfer (ULift.ringEquiv : ULift.{w} R ≃+* R),
   P13.transfer (ULift.ringEquiv : ULift.{w} R ≃+* R).symm⟩

end

end DartLean
