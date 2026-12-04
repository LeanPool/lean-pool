/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P9.Def

public import Mathlib.RingTheory.TwoSidedIdeal.Operations
public import Mathlib.RingTheory.Ideal.Quotient.Defs

/-! # Database of Ring Theory property 000017 -/

@[expose] public section

universe u

namespace DartLean

/-- `R ⧸ I` is a prime ring (in the elementwise sense of `P9`) exactly when `I` is a prime
two-sided ideal in the elementwise sense: `a R b ⊆ I → a ∈ I ∨ b ∈ I`. -/
theorem prime_quotient_iff {R : Type u} [Ring R] (I : TwoSidedIdeal R) :
    P9 (R ⧸ I.asIdeal) ↔ ∀ a b : R, (∀ r : R, a * r * b ∈ I) → a ∈ I ∨ b ∈ I := by
  constructor
  · intro h a b hab
    have := h (Ideal.Quotient.mk I.asIdeal a) (Ideal.Quotient.mk I.asIdeal b) ?_
    · rcases this with hc | hc
      · exact Or.inl (by rwa [Ideal.Quotient.eq_zero_iff_mem, TwoSidedIdeal.mem_asIdeal] at hc)
      · exact Or.inr (by rwa [Ideal.Quotient.eq_zero_iff_mem, TwoSidedIdeal.mem_asIdeal] at hc)
    · rintro ⟨r⟩
      change Ideal.Quotient.mk I.asIdeal a * Ideal.Quotient.mk I.asIdeal r *
        Ideal.Quotient.mk I.asIdeal b = 0
      rw [← map_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, TwoSidedIdeal.mem_asIdeal]
      exact hab r
  · intro h
    rintro ⟨a⟩ ⟨b⟩ hab
    have key : ∀ r : R, a * r * b ∈ I := by
      intro r
      have := hab (Ideal.Quotient.mk I.asIdeal r)
      rw [show (Quot.mk _ a : R ⧸ I.asIdeal) = Ideal.Quotient.mk I.asIdeal a from rfl,
        show (Quot.mk _ b : R ⧸ I.asIdeal) = Ideal.Quotient.mk I.asIdeal b from rfl,
        ← map_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, TwoSidedIdeal.mem_asIdeal] at this
      exact this
    rcases h a b key with hc | hc
    · left
      change Ideal.Quotient.mk I.asIdeal a = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, TwoSidedIdeal.mem_asIdeal]
      exact hc
    · right
      change Ideal.Quotient.mk I.asIdeal b = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, TwoSidedIdeal.mem_asIdeal]
      exact hc

/-- DART's `PROP_000017`, "fully prime": every proper (two-sided) ideal of `R` is prime.

We quantify over `I : TwoSidedIdeal R` with `I ≠ ⊤` (i.e. `I` proper) and require the quotient
ring `R ⧸ I` to be a prime ring, reusing `P9` (DART's `PROP_000009`) for "prime" rather than
re-deriving it. `TwoSidedIdeal.asIdeal I` carries an `IsTwoSided` instance, so `R ⧸ I.asIdeal` is
a genuine quotient *ring*.

DART records `symmetric = true`. Indeed, `TwoSidedIdeal.unop` matches two-sided ideals of `Rᵐᵒᵖ`
with two-sided ideals of `R`, and in `Rᵐᵒᵖ` the product `a * r * b` unfolds to `b * r * a` back in
`R`, so the condition for `Rᵐᵒᵖ` is the condition for `R` with the roles of `a` and `b`
interchanged. -/
@[dart_property]
def P17 : SymmetricRingProperty where
  toPred R := ∀ I : TwoSidedIdeal R, I ≠ ⊤ → P9 (R ⧸ I.asIdeal)
  well_defined {R S} _ _ φ h := by
    intro J hJ
    rw [prime_quotient_iff]
    have hI : TwoSidedIdeal.comap (φ : R →+* S) J ≠ ⊤ := by
      intro hc
      refine hJ (TwoSidedIdeal.eq_top J ?_)
      have : (1 : R) ∈ TwoSidedIdeal.comap (φ : R →+* S) J := hc ▸ TwoSidedIdeal.mem_top _
      rw [TwoSidedIdeal.mem_comap] at this
      simpa using this
    have hR := (prime_quotient_iff _).mp (h _ hI)
    intro a b hab
    have := hR (φ.symm a) (φ.symm b) fun r ↦ by
      rw [TwoSidedIdeal.mem_comap]
      simpa using hab (φ r)
    rcases this with hc | hc <;> rw [TwoSidedIdeal.mem_comap] at hc
    · exact Or.inl (by simpa using hc)
    · exact Or.inr (by simpa using hc)
  symmetric {R} _ h := by
    intro J hJ
    rw [prime_quotient_iff]
    have hI : J.unop ≠ ⊤ := by
      intro hc
      refine hJ (TwoSidedIdeal.eq_top J ?_)
      have : (1 : R) ∈ J.unop := hc ▸ TwoSidedIdeal.mem_top _
      rw [TwoSidedIdeal.mem_unop_iff] at this
      simpa using this
    have hR := (prime_quotient_iff _).mp (h _ hI)
    intro a b hab
    have key : ∀ r : R, b.unop * r * a.unop ∈ J.unop := by
      intro r
      rw [TwoSidedIdeal.mem_unop_iff]
      have := hab (MulOpposite.op r)
      convert this using 1
      apply MulOpposite.unop_injective
      simp [mul_assoc]
    rcases hR b.unop a.unop key with hc | hc <;> rw [TwoSidedIdeal.mem_unop_iff] at hc
    · exact Or.inr (by simpa using hc)
    · exact Or.inl (by simpa using hc)

section

universe v w

private theorem P17.transfer {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : ∀ I : TwoSidedIdeal R, I ≠ ⊤ → P9 (R ⧸ I.asIdeal)) :
    ∀ I : TwoSidedIdeal S, I ≠ ⊤ → P9 (S ⧸ I.asIdeal) := by
  intro J hJ
  rw [prime_quotient_iff]
  have hI : TwoSidedIdeal.comap (φ : R →+* S) J ≠ ⊤ := by
    intro hc
    refine hJ (TwoSidedIdeal.eq_top J ?_)
    have : (1 : R) ∈ TwoSidedIdeal.comap (φ : R →+* S) J := hc ▸ TwoSidedIdeal.mem_top _
    rw [TwoSidedIdeal.mem_comap] at this
    simpa using this
  have hR := (prime_quotient_iff _).mp (h _ hI)
  intro a b hab
  have := hR (φ.symm a) (φ.symm b) fun r ↦ by
    rw [TwoSidedIdeal.mem_comap]
    simpa using hab (φ r)
  rcases this with hc | hc <;> rw [TwoSidedIdeal.mem_comap] at hc
  · exact Or.inl (by simpa using hc)
  · exact Or.inr (by simpa using hc)

/-- `P17` ("fully prime") is invariant under `ULift`. -/
theorem P17.ulift_iff : RingPropertyULifts.{v, w} P17 P17 := fun {R : Type v} [Ring R] =>
  ⟨P17.transfer (ULift.ringEquiv : ULift.{w} R ≃+* R),
   P17.transfer (ULift.ringEquiv : ULift.{w} R ≃+* R).symm⟩

end

end DartLean
