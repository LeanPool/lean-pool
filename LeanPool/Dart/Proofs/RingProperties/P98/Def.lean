/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import LeanPool.Dart.Proofs.Socle.Socle

/-! # Database of Ring Theory property 000098 -/

@[expose] public section

namespace DartLean

/-- `PROP_000098`, "simple socle": DART states it as "the right socle is a minimal
right ideal", i.e. the socle is itself a simple module.

DART records `symmetric = false`, so this is a plain `RingProperty`, stated for the
left socle per this project's convention. -/
@[dart_property]
def P98 : RingProperty where
  toPred R := IsSimpleModule R (Ring.socle R)
  well_defined {R S} _ _ φ h := by
    rw [isSimpleModule_iff_isAtom] at h ⊢
    rw [← OrderIso.isAtom_iff φ.idealComapOrderIso, socle_comap]
    exact h

section

universe v w

theorem P98_transfer {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : (P98 : RingProperty).left R) : (P98 : RingProperty).left S := by
  change IsSimpleModule S (Ring.socle S)
  have h : IsSimpleModule R (Ring.socle R) := h
  rw [isSimpleModule_iff_isAtom] at h ⊢
  rw [← OrderIso.isAtom_iff φ.idealComapOrderIso, socle_comap]
  exact h

/-- `P98` ("simple socle") is invariant under `ULift`. -/
theorem P98.ulift_iff : RingPropertyULifts.{v, w} P98 P98 := fun {R : Type v} [Ring R] =>
  ⟨fun h => P98_transfer ULift.ringEquiv h, fun h => P98_transfer ULift.ringEquiv.symm h⟩

end

end DartLean
