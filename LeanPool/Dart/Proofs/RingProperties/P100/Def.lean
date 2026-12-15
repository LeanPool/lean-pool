/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import LeanPool.Dart.Proofs.Socle.Socle

/-! # Database of Ring Theory property 000100 -/

@[expose] public section

namespace DartLean

/-- DART `PROP_000100`, "nonzero socle": *"Nonzero right socle."*

DART states this on the right and marks `PROP_000100` `symmetric: false`; per this repo's
left-handed convention we formalize the **left** socle, i.e. `socle R`, the socle of `R` viewed
as a *left* module over itself. Left and right socle genuinely differ, so `.left`/`.right` must
be tracked separately per ring and this stays a plain `RingProperty`.

`well_defined`: the order isomorphism `φ.idealComapOrderIso` carries `socle S` to `socle R`
(`socle_comap`) and, being an order isomorphism of bounded lattices, reflects `⊥`. -/
@[dart_property]
def P100 : RingProperty where
  toPred R := Ring.socle R ≠ ⊥
  well_defined {R S} _ _ φ h hS := h (by
    have := socle_comap φ
    rw [hS, map_bot] at this
    exact this.symm)

section

universe v w

theorem P100_transfer {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : (P100 : RingProperty).left R) : (P100 : RingProperty).left S := fun hS => h (by
  have := socle_comap φ
  rw [hS, map_bot] at this
  exact this.symm)

/-- `P100` ("nonzero socle") is invariant under `ULift`. -/
theorem P100.ulift_iff : RingPropertyULifts.{v, w} P100 P100 := fun {R : Type v} [Ring R] =>
  ⟨fun h => P100_transfer ULift.ringEquiv h, fun h => P100_transfer ULift.ringEquiv.symm h⟩

end

end DartLean
