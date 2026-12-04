/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import LeanPool.Dart.Proofs.Radicals.JacobsonIdempotent
public import Mathlib.RingTheory.Jacobson.Semiprimary

/-! # Database of Ring Theory property 000020 -/

@[expose] public section

namespace DartLean

open MulOpposite

/-- `Ideal.map_mul` in Mathlib requires the codomain to be commutative (it goes through
`Ideal.mapHom`, a ring hom `Ideal R →+* Ideal S`, which needs a commutative target). For a
*surjective* hom that restriction isn't actually needed: both inclusions are provable directly
from `Ideal.mul_le`/`Ideal.mem_map_iff_of_surjective`, with no commutativity anywhere. -/
theorem Ideal.map_mul_of_surjective {R : Type*} {S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (hf : Function.Surjective f) (I J : Ideal R) :
    Ideal.map f (I * J) = Ideal.map f I * Ideal.map f J := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap, Ideal.mul_le]
    intro x hx y hy
    rw [Ideal.mem_comap, map_mul]
    exact Ideal.mul_mem_mul (Ideal.mem_map_of_mem f hx) (Ideal.mem_map_of_mem f hy)
  · rw [Ideal.mul_le]
    intro a ha b hb
    obtain ⟨x, hx, rfl⟩ := (Ideal.mem_map_iff_of_surjective f hf).mp ha
    obtain ⟨y, hy, rfl⟩ := (Ideal.mem_map_iff_of_surjective f hf).mp hb
    rw [← map_mul]
    exact Ideal.mem_map_of_mem f (Ideal.mul_mem_mul hx hy)

/-- Consequently, `Ideal.map` along a surjective hom commutes with powers of a two-sided ideal
too (again with no commutativity hypothesis), by induction on `Ideal.IsTwoSided.pow_succ`. -/
theorem Ideal.map_pow_of_surjective {R : Type*} {S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (hf : Function.Surjective f) (I : Ideal R) [I.IsTwoSided]
    [(Ideal.map f I).IsTwoSided] (n : ℕ) :
    Ideal.map f (I ^ n) = Ideal.map f I ^ n := by
  induction n with
  | zero => simp only [Submodule.pow_zero, Ideal.one_eq_top, Ideal.map_top]
  | succ n ih =>
    rw [Ideal.IsTwoSided.pow_succ, Ideal.IsTwoSided.pow_succ, Ideal.map_mul_of_surjective f hf, ih]

/-- DART `PROP_000020` ("semiprimary"): `R` is semilocal and `J(R)` is nilpotent. -/
@[dart_property]
def P20 : SymmetricRingProperty where
  toPred R := IsSemiprimaryRing R
  well_defined {R S} _ _ φ h := by
    have hmap : Ideal.map φ.toRingHom (Ring.jacobson R) = Ring.jacobson S := by
      have := Ideal.map_jacobson_of_bijective (f := φ.toRingHom) (I := (⊥ : Ideal R)) φ.bijective
      simpa [Ideal.jacobson_bot, Ideal.map_bot] using this
    have hquot : R ⧸ Ring.jacobson R ≃+* S ⧸ Ring.jacobson S :=
      Ideal.quotientEquiv (Ring.jacobson R) (Ring.jacobson S) φ hmap.symm
    have hss : IsSemisimpleRing (S ⧸ Ring.jacobson S) :=
      have := h.isSemisimpleRing
      RingEquiv.isSemisimpleRing hquot
    refine ⟨hss, ?_⟩
    obtain ⟨n, hn⟩ := h.isNilpotent
    refine ⟨n, ?_⟩
    have : (Ideal.map φ.toRingHom (Ring.jacobson R)).IsTwoSided := hmap ▸
      Ring.instIsTwoSidedJacobson S
    rw [← hmap, ← Ideal.map_pow_of_surjective φ.toRingHom φ.surjective (Ring.jacobson R) n, hn]
    simp [Ideal.map_bot]
  symmetric {R} _ h := by
    -- Semisimple half: `(R ⧸ J(R))ᵐᵒᵖ` is semisimple by Artin–Wedderburn, and it is the quotient
    -- of `Rᵐᵒᵖ` by `J(Rᵐᵒᵖ)` (using the left-right symmetry `ker_op_quotient_mk`).
    have hss : IsSemisimpleRing (R ⧸ Ring.jacobson R) := h.isSemisimpleRing
    have hsurj : Function.Surjective (RingHom.op (Ideal.Quotient.mk (Ring.jacobson R))) := by
      intro y
      obtain ⟨q, rfl⟩ : ∃ q, op q = y := ⟨unop y, rfl⟩
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
      exact ⟨op r, rfl⟩
    have hker : IsSemisimpleRing
        (Rᵐᵒᵖ ⧸ RingHom.ker (RingHom.op (Ideal.Quotient.mk (Ring.jacobson R)))) :=
      (RingHom.quotientKerEquivOfSurjective hsurj).symm.isSemisimpleRing
    refine ⟨(Ideal.quotEquivOfEq (ker_op_quotient_mk R)).isSemisimpleRing, ?_⟩
    -- Nilpotent half: `unop` carries `J(Rᵐᵒᵖ) ^ m` into `J(R) ^ m` (reversing the products), so
    -- the same nilpotency exponent works on the other side.
    obtain ⟨n, hn⟩ := h.isNilpotent
    have key : ∀ m : ℕ, ∀ x : Rᵐᵒᵖ, x ∈ Ring.jacobson Rᵐᵒᵖ ^ m → unop x ∈ Ring.jacobson R ^ m := by
      intro m
      induction m with
      | zero => intro x _; simp [Submodule.pow_zero, Ideal.one_eq_top]
      | succ m ih =>
        intro x hx
        rw [Ideal.IsTwoSided.pow_succ] at hx
        refine Submodule.mul_induction_on hx ?_ ?_
        · intro a ha b hb
          have hsucc : Ring.jacobson R ^ (m + 1) = Ring.jacobson R ^ m * Ring.jacobson R := by
            rw [Ideal.IsTwoSided.pow_add, Submodule.pow_one]
          have hunop : unop (a * b) = unop b * unop a := rfl
          rw [hunop, hsucc]
          exact Ideal.mul_mem_mul (ih b hb)
            (TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mp (by rwa [op_unop]))
        · intro y z hy hz
          exact add_mem hy hz
    refine ⟨n, ?_⟩
    rw [Submodule.zero_eq_bot] at hn
    rw [Submodule.zero_eq_bot, eq_bot_iff]
    intro x hx
    have hu := key n x hx
    rw [hn, Ideal.mem_bot] at hu
    rw [Ideal.mem_bot, ← unop_eq_zero_iff]
    exact hu

section

universe v w

private theorem P20.transfer {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : IsSemiprimaryRing R) : IsSemiprimaryRing S := by
  have hmap : Ideal.map φ.toRingHom (Ring.jacobson R) = Ring.jacobson S := by
    have := Ideal.map_jacobson_of_bijective (f := φ.toRingHom) (I := (⊥ : Ideal R)) φ.bijective
    simpa [Ideal.jacobson_bot, Ideal.map_bot] using this
  have hquot : R ⧸ Ring.jacobson R ≃+* S ⧸ Ring.jacobson S :=
    Ideal.quotientEquiv (Ring.jacobson R) (Ring.jacobson S) φ hmap.symm
  have hss : IsSemisimpleRing (S ⧸ Ring.jacobson S) :=
    have := h.isSemisimpleRing
    RingEquiv.isSemisimpleRing hquot
  refine ⟨hss, ?_⟩
  obtain ⟨n, hn⟩ := h.isNilpotent
  refine ⟨n, ?_⟩
  have : (Ideal.map φ.toRingHom (Ring.jacobson R)).IsTwoSided := hmap ▸
    Ring.instIsTwoSidedJacobson S
  rw [← hmap, ← Ideal.map_pow_of_surjective φ.toRingHom φ.surjective (Ring.jacobson R) n, hn]
  simp [Ideal.map_bot]

/-- `P20` ("semiprimary") is invariant under `ULift`. -/
theorem P20.ulift_iff : RingPropertyULifts.{v, w} P20 P20 := fun {R : Type v} [Ring R] =>
  ⟨P20.transfer (ULift.ringEquiv : ULift.{w} R ≃+* R),
   P20.transfer (ULift.ringEquiv : ULift.{w} R ≃+* R).symm⟩

end

end DartLean
