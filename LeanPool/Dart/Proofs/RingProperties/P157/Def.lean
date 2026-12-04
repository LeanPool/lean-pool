/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty

/-! # Database of Ring Theory property 000157 -/

@[expose] public section

namespace DartLean

/-- DART `PROP_000157` ("UGP ring", the *Unique Generator Property*): DART states it on the right
— for all `a b : R`, if `aR = bR` then `a = b * u` for some unit `u ∈ R`.

Per this repo's left-handed convention we formalize the *left* version: if `Ra = Rb`
then `a = u * b` for a unit `u`.  The principal left ideals `Ra`/`Rb` are spelled out directly as
the sets `{x | ∃ r, x = r * a}` (rather than via `Ideal.span`), so that the elementwise proof
below stays free of `Submodule` API.  DART records this property as `symmetric: false`, so
`.left`/`.right` are tracked separately and `P157.right` is DART's own right-handed sentence. -/
@[dart_property]
def P157 : RingProperty where
  toPred R := ∀ a b : R, {x : R | ∃ r : R, x = r * a} = {x : R | ∃ r : R, x = r * b} →
    ∃ u : R, IsUnit u ∧ a = u * b
  well_defined {R S} _ _ φ h := by
    intro a b hab
    -- membership in a principal left ideal transports along `φ`
    have key : ∀ (c : S) (x : R), (∃ r : R, x = r * φ.symm c) ↔ ∃ r : S, φ x = r * c := by
      intro c x
      constructor
      · rintro ⟨r, rfl⟩
        exact ⟨φ r, by simp⟩
      · rintro ⟨r, hr⟩
        exact ⟨φ.symm r, by apply φ.injective; simp [hr]⟩
    have hset : {x : R | ∃ r : R, x = r * φ.symm a} = {x : R | ∃ r : R, x = r * φ.symm b} := by
      ext x
      simp only [Set.mem_ofPred_eq, key]
      exact Set.ext_iff.mp hab (φ x)
    obtain ⟨u, hu, hu'⟩ := h (φ.symm a) (φ.symm b) hset
    refine ⟨φ u, hu.map (φ : R →+* S), ?_⟩
    have := congrArg φ hu'
    simpa using this

section

universe v w

/-- Heterogeneous transfer of `P157`'s predicate (UGP) along a ring isomorphism. -/
theorem P157.of_ringEquiv {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : ∀ a b : R, {x : R | ∃ r : R, x = r * a} = {x : R | ∃ r : R, x = r * b} →
      ∃ u : R, IsUnit u ∧ a = u * b) :
    ∀ a b : S, {x : S | ∃ r : S, x = r * a} = {x : S | ∃ r : S, x = r * b} →
      ∃ u : S, IsUnit u ∧ a = u * b := by
  intro a b hab
  have key : ∀ (c : S) (x : R), (∃ r : R, x = r * φ.symm c) ↔ ∃ r : S, φ x = r * c := by
    intro c x
    constructor
    · rintro ⟨r, rfl⟩
      exact ⟨φ r, by simp⟩
    · rintro ⟨r, hr⟩
      exact ⟨φ.symm r, by apply φ.injective; simp [hr]⟩
  have hset : {x : R | ∃ r : R, x = r * φ.symm a} = {x : R | ∃ r : R, x = r * φ.symm b} := by
    ext x
    simp only [Set.mem_ofPred_eq, key]
    exact Set.ext_iff.mp hab (φ x)
  obtain ⟨u, hu, hu'⟩ := h (φ.symm a) (φ.symm b) hset
  refine ⟨φ u, hu.map (φ : R →+* S), ?_⟩
  have := congrArg φ hu'
  simpa using this

/-- `P157` is invariant under `ULift`. -/
theorem P157.ulift_iff : RingPropertyULifts.{v, w} P157 P157 := fun {R : Type v} [Ring R] =>
  ⟨fun h => P157.of_ringEquiv ULift.ringEquiv h, fun h => P157.of_ringEquiv ULift.ringEquiv.symm h⟩

end

end DartLean
