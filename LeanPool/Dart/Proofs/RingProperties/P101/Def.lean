/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import LeanPool.Dart.Proofs.Socle.Socle

/-! # Database of Ring Theory property 000101 -/

@[expose] public section

namespace DartLean

/-- `PROP_000101`, "essential socle": DART states it as "essential right socle", i.e.
the socle meets every nonzero ideal nontrivially.

DART records `symmetric = false`, so this is a plain `RingProperty`, stated for the
left socle per this project's convention. -/
@[dart_property]
def P101 : RingProperty where
  toPred R := IsEssential (Ring.socle R)
  well_defined {R S} _ _ φ h := by
    intro K hK
    set e := φ.idealComapOrderIso with he
    have hKR : e K ≠ ⊥ := by
      simpa using fun hc => hK (e.injective (by simpa using hc))
    have := h (e K) hKR
    rw [← socle_comap φ, ← e.map_inf] at this
    exact fun hc => this (by rw [hc]; simp)

section

universe v w

theorem P101_transfer {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : (P101 : RingProperty).left R) : (P101 : RingProperty).left S := by
  intro K hK
  set e := φ.idealComapOrderIso with he
  have hKR : e K ≠ ⊥ := by
    simpa using fun hc => hK (e.injective (by simpa using hc))
  have := h (e K) hKR
  rw [← socle_comap φ, ← e.map_inf] at this
  exact fun hc => this (by rw [hc]; simp)

/-- `P101` ("essential socle") is invariant under `ULift`. -/
theorem P101.ulift_iff : RingPropertyULifts.{v, w} P101 P101 := fun {R : Type v} [Ring R] =>
  ⟨fun h => P101_transfer ULift.ringEquiv h, fun h => P101_transfer ULift.ringEquiv.symm h⟩

end

end DartLean
