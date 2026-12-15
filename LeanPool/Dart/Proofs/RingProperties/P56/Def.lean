/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Algebra.Order.Ring.InjSurj

/-! # Database of Ring Theory property 000056 -/

@[expose] public section

namespace DartLean

/-- DART's `PROP_000056`, "Euclidean field": an ordered field in which every positive element
is a square.

This is `P58` (ordered field: `IsField` plus a `LinearOrder` making the ring a strict ordered
ring) strengthened by the square condition `∀ x, 0 ≤ x → ∃ y, x = y * y`. As in `P58`, the
order is *data*, so the `LinearOrder` is existentially quantified; the square condition lives
inside the same existential chain because `0 ≤ x` only makes sense once that order is in scope.

The condition is stated with `0 ≤ x` rather than `0 < x`; the two are equivalent here since
`0 = 0 * 0` is always a square, and `0 ≤ x` is the more convenient form.

DART flags this `commutative_only` and `symmetric`; commutativity comes from `IsField`, so the
whole predicate is stated via `SymmetricRingProperty.ofFieldProperty`. -/
@[dart_property]
def P56 : SymmetricRingProperty := .ofFieldProperty
  (fun R ↦ ∃ _linOrd : LinearOrder R, ∃ _ : IsStrictOrderedRing R,
    ∀ x : R, 0 ≤ x → ∃ y : R, x = y * y)
  (fun {R S} _ _ φ h ↦ by
    obtain ⟨linOrd, hiso, hsq⟩ := h
    let := linOrd
    let linOrdS : LinearOrder S := LinearOrder.lift' (φ.symm : S → R) φ.symm.injective
    refine ⟨linOrdS, ?_, ?_⟩
    · exact Function.Injective.isStrictOrderedRing (φ.symm : S → R) (by simp) (by simp)
        (fun _ _ => by simp) (fun _ _ => by simp) Iff.rfl Iff.rfl
    · intro x hx
      have hx' : (0 : R) ≤ φ.symm x := by
        have h0 : φ.symm 0 ≤ φ.symm x := hx
        simpa using h0
      obtain ⟨y, hy⟩ := hsq (φ.symm x) hx'
      refine ⟨φ y, ?_⟩
      have := congrArg φ hy
      simpa using this)

section

universe v w

/-- The `pred`-transfer argument inside `P56`'s `ofFieldProperty` call, restated
heterogeneously (it is pinned to a single ambient universe only because `ofFieldProperty`'s
`hwelldef` parameter is declared for a single `Type u`; the tactic proof itself does not use
that). Verbatim copy. -/
private theorem P56.transfer {R : Type*} {S : Type*} [Field R] [Field S] (φ : R ≃+* S)
    (h : ∃ _linOrd : LinearOrder R, ∃ _ : IsStrictOrderedRing R,
      ∀ x : R, 0 ≤ x → ∃ y : R, x = y * y) :
    ∃ _linOrd : LinearOrder S, ∃ _ : IsStrictOrderedRing S,
      ∀ x : S, 0 ≤ x → ∃ y : S, x = y * y := by
  obtain ⟨linOrd, hiso, hsq⟩ := h
  let := linOrd
  let linOrdS : LinearOrder S := LinearOrder.lift' (φ.symm : S → R) φ.symm.injective
  refine ⟨linOrdS, ?_, ?_⟩
  · exact Function.Injective.isStrictOrderedRing (φ.symm : S → R) (by simp) (by simp)
      (fun _ _ => by simp) (fun _ _ => by simp) Iff.rfl Iff.rfl
  · intro x hx
    have hx' : (0 : R) ≤ φ.symm x := by
      have h0 : φ.symm 0 ≤ φ.symm x := hx
      simpa using h0
    obtain ⟨y, hy⟩ := hsq (φ.symm x) hx'
    refine ⟨φ y, ?_⟩
    have := congrArg φ hy
    simpa using this

/-- `P56` (Euclidean field) is invariant under `ULift`. -/
theorem P56.ulift_iff : RingPropertyULifts.{v, w} P56 P56 := fun {R : Type v} [Ring R] => by
  constructor
  · rintro ⟨hf, halg⟩
    let := hf.toField
    have hfR : IsField R := MulEquiv.isField hf ULift.ringEquiv.symm.toMulEquiv
    let := hfR.toField
    exact ⟨hfR, P56.transfer ULift.ringEquiv halg⟩
  · rintro ⟨hf, halg⟩
    let := hf.toField
    have hfU : IsField (ULift.{w} R) := MulEquiv.isField hf ULift.ringEquiv.toMulEquiv
    let := hfU.toField
    exact ⟨hfU, P56.transfer ULift.ringEquiv.symm halg⟩

end

end DartLean
