/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P11.Def

public import Mathlib.RingTheory.TwoSidedIdeal.Operations
public import Mathlib.RingTheory.Ideal.Quotient.Defs

/-! # Database of Ring Theory property 000016 -/

@[expose] public section

universe u

namespace DartLean

/-- `R ⧸ I` is semiprime (in the elementwise sense of `P11`) exactly when `I` is a semiprime
two-sided ideal in the elementwise sense: `a R a ⊆ I → a ∈ I`. -/
theorem semiprime_quotient_iff {R : Type u} [Ring R] (I : TwoSidedIdeal R) :
    P11 (R ⧸ I.asIdeal) ↔ ∀ a : R, (∀ r : R, a * r * a ∈ I) → a ∈ I := by
  constructor
  · intro h a ha
    have := h (Ideal.Quotient.mk I.asIdeal a) ?_
    · rwa [Ideal.Quotient.eq_zero_iff_mem, TwoSidedIdeal.mem_asIdeal] at this
    · rintro ⟨r⟩
      change Ideal.Quotient.mk I.asIdeal a * Ideal.Quotient.mk I.asIdeal r *
        Ideal.Quotient.mk I.asIdeal a = 0
      rw [← map_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, TwoSidedIdeal.mem_asIdeal]
      exact ha r
  · intro h
    rintro ⟨a⟩ ha
    change Ideal.Quotient.mk I.asIdeal a = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, TwoSidedIdeal.mem_asIdeal]
    refine h a fun r ↦ ?_
    have := ha (Ideal.Quotient.mk I.asIdeal r)
    rw [show (Quot.mk _ a : R ⧸ I.asIdeal) = Ideal.Quotient.mk I.asIdeal a from rfl,
      ← map_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, TwoSidedIdeal.mem_asIdeal] at this
    exact this

/-- DART's `PROP_000016`, "fully semiprime": every proper (two-sided) ideal of `R` is semiprime.

We quantify over `I : TwoSidedIdeal R` with `I ≠ ⊤` (i.e. `I` proper) and require the quotient
ring `R ⧸ I` to be semiprime, reusing `P11` (DART's `PROP_000011`) for "semiprime" rather than
re-deriving it. Note `TwoSidedIdeal.asIdeal I` carries an `IsTwoSided` instance, so `R ⧸ I.asIdeal`
is a genuine quotient *ring*.

DART records `symmetric = true`, and indeed the condition transports to `Rᵐᵒᵖ`:
`TwoSidedIdeal.unop` matches two-sided ideals of `Rᵐᵒᵖ` with two-sided ideals of `R`, and the
defining formula `a * r * a ∈ I` is palindromic in `a`, so it is unchanged by passing to the
opposite ring. -/
@[dart_property]
def P16 : SymmetricRingProperty where
  toPred R := ∀ I : TwoSidedIdeal R, I ≠ ⊤ → P11 (R ⧸ I.asIdeal)
  well_defined {R S} _ _ φ h := by
    intro J hJ
    rw [semiprime_quotient_iff]
    have hI : TwoSidedIdeal.comap (φ : R →+* S) J ≠ ⊤ := by
      intro hc
      refine hJ (TwoSidedIdeal.eq_top J ?_)
      have : (1 : R) ∈ TwoSidedIdeal.comap (φ : R →+* S) J := hc ▸ TwoSidedIdeal.mem_top _
      rw [TwoSidedIdeal.mem_comap] at this
      simpa using this
    have hR := (semiprime_quotient_iff _).mp (h _ hI)
    intro a ha
    have := hR (φ.symm a) fun r ↦ by
      rw [TwoSidedIdeal.mem_comap]
      simpa using ha (φ r)
    rw [TwoSidedIdeal.mem_comap] at this
    simpa using this
  symmetric {R} _ h := by
    intro J hJ
    rw [semiprime_quotient_iff]
    have hI : J.unop ≠ ⊤ := by
      intro hc
      refine hJ (TwoSidedIdeal.eq_top J ?_)
      have : (1 : R) ∈ J.unop := hc ▸ TwoSidedIdeal.mem_top _
      rw [TwoSidedIdeal.mem_unop_iff] at this
      simpa using this
    have hR := (semiprime_quotient_iff _).mp (h _ hI)
    intro a ha
    rw [← MulOpposite.op_unop a, ← TwoSidedIdeal.mem_unop_iff]
    refine hR a.unop fun r ↦ ?_
    rw [TwoSidedIdeal.mem_unop_iff]
    have := ha (MulOpposite.op r)
    convert this using 1
    apply MulOpposite.unop_injective
    simp [mul_assoc]

section

universe v w

private theorem P16.transfer {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : ∀ I : TwoSidedIdeal R, I ≠ ⊤ → P11 (R ⧸ I.asIdeal)) :
    ∀ I : TwoSidedIdeal S, I ≠ ⊤ → P11 (S ⧸ I.asIdeal) := by
  intro J hJ
  rw [semiprime_quotient_iff]
  have hI : TwoSidedIdeal.comap (φ : R →+* S) J ≠ ⊤ := by
    intro hc
    refine hJ (TwoSidedIdeal.eq_top J ?_)
    have : (1 : R) ∈ TwoSidedIdeal.comap (φ : R →+* S) J := hc ▸ TwoSidedIdeal.mem_top _
    rw [TwoSidedIdeal.mem_comap] at this
    simpa using this
  have hR := (semiprime_quotient_iff _).mp (h _ hI)
  intro a ha
  have := hR (φ.symm a) fun r ↦ by
    rw [TwoSidedIdeal.mem_comap]
    simpa using ha (φ r)
  rw [TwoSidedIdeal.mem_comap] at this
  simpa using this

/-- `P16` ("fully semiprime") is invariant under `ULift`. -/
theorem P16.ulift_iff : RingPropertyULifts.{v, w} P16 P16 := fun {R : Type v} [Ring R] =>
  ⟨P16.transfer (ULift.ringEquiv : ULift.{w} R ≃+* R),
   P16.transfer (ULift.ringEquiv : ULift.{w} R ≃+* R).symm⟩

end

end DartLean
