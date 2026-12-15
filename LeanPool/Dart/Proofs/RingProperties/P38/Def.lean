/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import Mathlib.Algebra.Group.Idempotent

/-! # Database of Ring Theory property 000038 -/

@[expose] public section

namespace DartLean

/-- DART `PROP_000038`, "directly irreducible" (for commutative rings, "connected"):
the only central idempotents of `R` are `0` and `1`.

This is genuinely two-sided (DART's `symmetric: true`): idempotence `e * e = e` is unchanged
by reversing the multiplication, centrality `∀ x, e * x = x * e` is manifestly
order-independent, and `0`/`1` are canonical elements preserved by `MulOpposite.op`.
So this is a `SymmetricRingProperty`. -/
@[dart_property]
def P38 : SymmetricRingProperty where
  toPred R := ∀ e : R, IsIdempotentElem e → (∀ x : R, e * x = x * e) → e = 0 ∨ e = 1
  well_defined {R S} _ _ φ h f hf hc := by
    have hc' : ∀ x : R, φ.symm f * x = x * φ.symm f := by
      intro x
      simpa using congrArg φ.symm (hc (φ x))
    rcases h (φ.symm f) (hf.map φ.symm) hc' with h0 | h1
    · exact Or.inl (φ.symm.injective (by simpa using h0))
    · exact Or.inr (φ.symm.injective (by simpa using h1))
  symmetric {R} _ h e he hc := by
    have heu : IsIdempotentElem e.unop := by
      have := congrArg MulOpposite.unop he.eq
      simpa [IsIdempotentElem] using this
    have hcu : ∀ x : R, e.unop * x = x * e.unop := by
      intro x
      have := congrArg MulOpposite.unop (hc (MulOpposite.op x))
      simpa using this.symm
    rcases h e.unop heu hcu with h0 | h1
    · exact Or.inl (MulOpposite.unop_injective (by simpa using h0))
    · exact Or.inr (MulOpposite.unop_injective (by simpa using h1))

section

universe v w

private theorem P38.transfer {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : ∀ e : R, IsIdempotentElem e → (∀ x : R, e * x = x * e) → e = 0 ∨ e = 1) :
    ∀ f : S, IsIdempotentElem f → (∀ x : S, f * x = x * f) → f = 0 ∨ f = 1 := by
  intro f hf hc
  have hc' : ∀ x : R, φ.symm f * x = x * φ.symm f := by
    intro x
    simpa using congrArg φ.symm (hc (φ x))
  rcases h (φ.symm f) (hf.map φ.symm) hc' with h0 | h1
  · exact Or.inl (φ.symm.injective (by simpa using h0))
  · exact Or.inr (φ.symm.injective (by simpa using h1))

/-- `P38` is invariant under `ULift`. -/
theorem P38.ulift_iff : RingPropertyULifts.{v, w} P38 P38 := fun {R : Type v} [Ring R] =>
  ⟨P38.transfer (ULift.ringEquiv : ULift.{w} R ≃+* R),
   P38.transfer (ULift.ringEquiv : ULift.{w} R ≃+* R).symm⟩

end

end DartLean
