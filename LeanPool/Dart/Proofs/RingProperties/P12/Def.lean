/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import LeanPool.Dart.Proofs.Regular.VonNeumannRegular

/-! # Database of Ring Theory property 000012 -/

@[expose] public section

namespace DartLean

/-- DART's `PROP_000012`, "strongly regular": von Neumann regular **and** reduced.

We formalize the conjunction directly: `∀ a, ∃ x, a = a * x * a` (von Neumann regularity, DART's
`PROP_000014`, elementwise) together with `IsReduced R` (Mathlib's exact match for "reduced",
DART's `PROP_000010`: no nonzero nilpotents).

Both conjuncts are self-dual: the equation `a = a * x * a` is palindromic, so it transports to
`Rᵐᵒᵖ` with witness `MulOpposite.op x`; and `IsReduced` is a two-sided notion (Mathlib supplies
`IsReduced Rᵐᵒᵖ` from `IsReduced R`). Hence this is a `SymmetricRingProperty`.

(The equivalent characterization "`∀ a, ∃ x, a = a ^ 2 * x`" is not used here; we keep the
literal DART definition as a conjunction of the two named properties.) -/
@[dart_property]
def P12 : SymmetricRingProperty where
  toPred R := IsVonNeumannRegular R ∧ IsReduced R
  well_defined {R S} _ _ φ h := by
    obtain ⟨hreg, hred⟩ := h
    constructor
    · intro b
      obtain ⟨x, hx⟩ := hreg (φ.symm b)
      refine ⟨φ x, ?_⟩
      have := congrArg φ hx
      simpa using this
    · constructor
      rintro b ⟨n, hb⟩
      have hb' : (φ.symm b) ^ n = 0 := by
        have := congrArg φ.symm hb
        simpa using this
      have := hred.eq_zero _ ⟨n, hb'⟩
      have := congrArg φ this
      simpa using this
  symmetric {R} _ h := by
    obtain ⟨hreg, hred⟩ := h
    refine ⟨?_, ?_⟩
    · intro a
      obtain ⟨x, hx⟩ := hreg a.unop
      refine ⟨MulOpposite.op x, ?_⟩
      apply MulOpposite.unop_injective
      simpa [mul_assoc] using hx
    · constructor
      rintro a ⟨n, ha⟩
      apply MulOpposite.unop_injective
      refine hred.eq_zero _ ⟨n, ?_⟩
      have := congrArg MulOpposite.unop ha
      simpa using this

section

universe v w

private theorem P12.transfer {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : IsVonNeumannRegular R ∧ IsReduced R) : IsVonNeumannRegular S ∧ IsReduced S := by
  obtain ⟨hreg, hred⟩ := h
  constructor
  · intro b
    obtain ⟨x, hx⟩ := hreg (φ.symm b)
    refine ⟨φ x, ?_⟩
    have := congrArg φ hx
    simpa using this
  · constructor
    rintro b ⟨n, hb⟩
    have hb' : (φ.symm b) ^ n = 0 := by
      have := congrArg φ.symm hb
      simpa using this
    have := hred.eq_zero _ ⟨n, hb'⟩
    have := congrArg φ this
    simpa using this

/-- `P12` ("strongly regular") is invariant under `ULift`. -/
theorem P12.ulift_iff : RingPropertyULifts.{v, w} P12 P12 := fun {R : Type v} [Ring R] =>
  ⟨P12.transfer (ULift.ringEquiv : ULift.{w} R ≃+* R),
   P12.transfer (ULift.ringEquiv : ULift.{w} R ≃+* R).symm⟩

end

end DartLean
