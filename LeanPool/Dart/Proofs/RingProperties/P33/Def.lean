/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import Mathlib.RingTheory.Nilpotent.Defs

/-! # Database of Ring Theory property 000033 -/

@[expose] public section

namespace DartLean

/-- Nilpotency transfers between `Rᵐᵒᵖ` and `R`: `a ^ n` and `(unop a) ^ n` are `unop`/`op` of
each other, so one vanishes exactly when the other does. -/
theorem isNilpotent_unop_iff {R : Type u} [Ring R] {a : Rᵐᵒᵖ} :
    IsNilpotent a.unop ↔ IsNilpotent a := by
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, MulOpposite.unop_injective (by rw [MulOpposite.unop_pow, hn]; rfl)⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, by rw [← MulOpposite.unop_pow, hn]; rfl⟩

/-- DART's `PROP_000033`, "NI ring": the set of nilpotent elements of `R` is a (two-sided) ideal.

Rather than producing an `Ideal`/`TwoSidedIdeal` term, we state the closure conditions
elementwise: the nilpotents are closed under addition, under left multiplication by an arbitrary
ring element, and under right multiplication by an arbitrary ring element. (Closure under `0` and
under negation are automatic — `0` is nilpotent and `-a = (-1) * a` — so these three clauses are
exactly "the nilpotents form a two-sided ideal".)

Since the predicate already carries *both* the left- and the right-multiplication clause, it is
manifestly self-dual: passing to `Rᵐᵒᵖ` merely swaps those two clauses, which permutes the
conjunction. Hence `SymmetricRingProperty`, matching DART's `symmetric = true`. -/
@[dart_property]
def P33 : SymmetricRingProperty where
  toPred R :=
    (∀ a b : R, IsNilpotent a → IsNilpotent b → IsNilpotent (a + b)) ∧
    (∀ a r : R, IsNilpotent a → IsNilpotent (r * a)) ∧
    (∀ a r : R, IsNilpotent a → IsNilpotent (a * r))
  well_defined {R S} _ _ φ h := by
    obtain ⟨hadd, hleft, hright⟩ := h
    refine ⟨?_, ?_, ?_⟩
    · intro a b ha hb
      have ha' : IsNilpotent (φ.symm a) := ha.map (φ.symm : S →+* R)
      have hb' : IsNilpotent (φ.symm b) := hb.map (φ.symm : S →+* R)
      have := (hadd _ _ ha' hb').map (φ : R →+* S)
      simpa using this
    · intro a r ha
      have ha' : IsNilpotent (φ.symm a) := ha.map (φ.symm : S →+* R)
      have := (hleft _ (φ.symm r) ha').map (φ : R →+* S)
      simpa using this
    · intro a r ha
      have ha' : IsNilpotent (φ.symm a) := ha.map (φ.symm : S →+* R)
      have := (hright _ (φ.symm r) ha').map (φ : R →+* S)
      simpa using this
  symmetric {R} _ h := by
    obtain ⟨hadd, hleft, hright⟩ := h
    refine ⟨?_, ?_, ?_⟩
    · intro a b ha hb
      rw [← isNilpotent_unop_iff] at ha hb ⊢
      simpa using hadd _ _ ha hb
    · intro a r ha
      rw [← isNilpotent_unop_iff] at ha ⊢
      simpa using hright _ r.unop ha
    · intro a r ha
      rw [← isNilpotent_unop_iff] at ha ⊢
      simpa using hleft _ r.unop ha

section

universe v w

private theorem P33.transfer {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : (∀ a b : R, IsNilpotent a → IsNilpotent b → IsNilpotent (a + b)) ∧
      (∀ a r : R, IsNilpotent a → IsNilpotent (r * a)) ∧
      (∀ a r : R, IsNilpotent a → IsNilpotent (a * r))) :
    (∀ a b : S, IsNilpotent a → IsNilpotent b → IsNilpotent (a + b)) ∧
      (∀ a r : S, IsNilpotent a → IsNilpotent (r * a)) ∧
      (∀ a r : S, IsNilpotent a → IsNilpotent (a * r)) := by
  obtain ⟨hadd, hleft, hright⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro a b ha hb
    have ha' : IsNilpotent (φ.symm a) := ha.map (φ.symm : S →+* R)
    have hb' : IsNilpotent (φ.symm b) := hb.map (φ.symm : S →+* R)
    have := (hadd _ _ ha' hb').map (φ : R →+* S)
    simpa using this
  · intro a r ha
    have ha' : IsNilpotent (φ.symm a) := ha.map (φ.symm : S →+* R)
    have := (hleft _ (φ.symm r) ha').map (φ : R →+* S)
    simpa using this
  · intro a r ha
    have ha' : IsNilpotent (φ.symm a) := ha.map (φ.symm : S →+* R)
    have := (hright _ (φ.symm r) ha').map (φ : R →+* S)
    simpa using this

/-- `P33` is invariant under `ULift`. -/
theorem P33.ulift_iff : RingPropertyULifts.{v, w} P33 P33 := fun {R : Type v} [Ring R] =>
  ⟨P33.transfer (ULift.ringEquiv : ULift.{w} R ≃+* R),
   P33.transfer (ULift.ringEquiv : ULift.{w} R ≃+* R).symm⟩

end

end DartLean
