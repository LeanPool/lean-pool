/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import LeanPool.Dart.Proofs.Socle.Socle
public import Mathlib.RingTheory.Finiteness.Ideal

/-! # Database of Ring Theory property 000099 -/

@[expose] public section

namespace DartLean

/-- `PROP_000099`, "finitely generated socle": DART states it as "finitely generated
right socle".

DART records `symmetric = false`, so this is a plain `RingProperty`, stated for the
left socle per this project's convention. -/
@[dart_property]
def P99 : RingProperty where
  toPred R := (Ring.socle R).FG
  well_defined {R S} _ _ φ h := socle_map φ ▸ h.map (φ : R →+* S)

section

universe v w

theorem P99_transfer {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : (P99 : RingProperty).left R) : (P99 : RingProperty).left S := by
  change (Ring.socle S).FG
  have h : (Ring.socle R).FG := h
  exact socle_map φ ▸ h.map (φ : R →+* S)

/-- `P99` ("finitely generated socle") is invariant under `ULift`. -/
theorem P99.ulift_iff : RingPropertyULifts.{v, w} P99 P99 := fun {R : Type v} [Ring R] =>
  ⟨fun h => P99_transfer ULift.ringEquiv h, fun h => P99_transfer ULift.ringEquiv.symm h⟩

end

end DartLean
