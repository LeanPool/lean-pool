/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import Mathlib.RingTheory.Jacobson.Radical

import TauCeti.RingTheory.Jacobson.MulOpposite

/-! # Database of Ring Theory property 000026 -/

@[expose] public section

namespace DartLean

/-- DART `PROP_000026` ("lift/rad"): every idempotent of `R ⧸ J(R)` lifts to an idempotent of `R`.
Formalized directly as: for every idempotent `e'` of the quotient by `Ring.jacobson R` (Mathlib's
Jacobson radical — the intersection of the maximal *left* ideals, packaged as a two-sided ideal),
there is an idempotent `e : R` with `Ideal.Quotient.mk _ e = e'`.

Invariance under a ring isomorphism comes from `Ideal.map_jacobson_of_surjective` at `I = ⊥`
(giving `Ideal.quotientEquiv` between the two quotients), exactly as in `P6`/`P20`/`P21`/`P24`.

**DART marks this `symmetric = true`,** and that is correct: idempotent-lifting mod `J(R)` is one of
the standard characterizations of a semiperfect ring and is always stated in the literature without
a handedness qualifier. Both ingredients are side-neutral — idempotency `e * e = e` is self-dual
(`op e * op e = op (e * e)`, since squaring a single element is unaffected by `op`'s
multiplication-reversal), and `J(R)` built from maximal left ideals classically coincides with the
one built from maximal right ideals. The latter is
`TauCeti.Ring.op_mem_jacobson_mulOpposite_iff`, and `symmetric` below is a real proof built on
it. The transport is element-wise and needs no quotient-ring equivalence: an idempotent of
`Rᵐᵒᵖ ⧸ J(Rᵐᵒᵖ)` is `mk (op w)`, its idempotency unfolds to `op (w * w - w) ∈ J(Rᵐᵒᵖ)`, hence to
`w * w - w ∈ J(R)`; lifting `mk w` via the hypothesis gives an idempotent `e : R`, and `op e` is
the required idempotent lift, using `TauCeti.Ring.op_mem_jacobson_mulOpposite_iff` once more (on
`e - w`) to see it hits the right class. -/
@[dart_property]
def P26 : SymmetricRingProperty where
  toPred R := ∀ e' : R ⧸ Ring.jacobson R, IsIdempotentElem e' →
    ∃ e : R, IsIdempotentElem e ∧ Ideal.Quotient.mk (Ring.jacobson R) e = e'
  well_defined {R S} _ _ φ h e'' he'' := by
    have heq := Ideal.map_jacobson_of_surjective (f := (φ : R →+* S)) φ.surjective (I := ⊥)
      (by simp)
    simp only [Ideal.jacobson_bot, Ideal.map_bot] at heq
    set ψ := Ideal.quotientEquiv (Ring.jacobson R) (Ring.jacobson S) φ heq.symm
    obtain ⟨e, he, hee'⟩ := h (ψ.symm e'') (he''.map ψ.symm)
    refine ⟨φ e, he.map φ, ?_⟩
    have := Ideal.quotientEquiv_mk (Ring.jacobson R) (Ring.jacobson S) φ heq.symm e
    rw [hee'] at this
    rw [← this, ψ.apply_symm_apply]
  symmetric {R} _ h := by
    intro e'' he''
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective e''
    obtain ⟨w, rfl⟩ : ∃ w : R, MulOpposite.op w = z := ⟨z.unop, rfl⟩
    -- Idempotency of `mk (op w)` says `op (w * w - w) ∈ J(Rᵐᵒᵖ)`; by
    -- `TauCeti.Ring.op_mem_jacobson_mulOpposite_iff` that is `w * w - w ∈ J(R)`, i.e. `mk w` is
    -- idempotent in `R ⧸ J(R)`.
    rw [IsIdempotentElem, ← map_mul, Ideal.Quotient.eq,
      show MulOpposite.op w * MulOpposite.op w - MulOpposite.op w
          = MulOpposite.op (w * w - w) by rw [MulOpposite.op_sub, MulOpposite.op_mul],
      TauCeti.Ring.op_mem_jacobson_mulOpposite_iff] at he''
    obtain ⟨e, he, hee'⟩ :=
      h (Ideal.Quotient.mk (Ring.jacobson R) w)
        (by rw [IsIdempotentElem, ← map_mul, Ideal.Quotient.eq]; exact he'')
    refine ⟨MulOpposite.op e, ?_, ?_⟩
    · change MulOpposite.op e * MulOpposite.op e = MulOpposite.op e
      rw [← MulOpposite.op_mul, he]
    · rw [Ideal.Quotient.eq, ← MulOpposite.op_sub, TauCeti.Ring.op_mem_jacobson_mulOpposite_iff,
        ← Ideal.Quotient.eq]
      exact hee'

section

universe v w

private theorem P26.transfer {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : ∀ e' : R ⧸ Ring.jacobson R, IsIdempotentElem e' →
      ∃ e : R, IsIdempotentElem e ∧ Ideal.Quotient.mk (Ring.jacobson R) e = e') :
    ∀ e'' : S ⧸ Ring.jacobson S, IsIdempotentElem e'' →
      ∃ e : S, IsIdempotentElem e ∧ Ideal.Quotient.mk (Ring.jacobson S) e = e'' := by
  intro e'' he''
  have heq := Ideal.map_jacobson_of_surjective (f := (φ : R →+* S)) φ.surjective (I := ⊥)
    (by simp)
  simp only [Ideal.jacobson_bot, Ideal.map_bot] at heq
  set ψ := Ideal.quotientEquiv (Ring.jacobson R) (Ring.jacobson S) φ heq.symm
  obtain ⟨e, he, hee'⟩ := h (ψ.symm e'') (he''.map ψ.symm)
  refine ⟨φ e, he.map φ, ?_⟩
  have := Ideal.quotientEquiv_mk (Ring.jacobson R) (Ring.jacobson S) φ heq.symm e
  rw [hee'] at this
  rw [← this, ψ.apply_symm_apply]

/-- `P26` is invariant under `ULift`. -/
theorem P26.ulift_iff : RingPropertyULifts.{v, w} P26 P26 := fun {R : Type v} [Ring R] =>
  ⟨P26.transfer (ULift.ringEquiv : ULift.{w} R ≃+* R),
   P26.transfer (ULift.ringEquiv : ULift.{w} R ≃+* R).symm⟩

end

end DartLean
