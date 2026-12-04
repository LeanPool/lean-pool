/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import Mathlib.RingTheory.Jacobson.Radical

public import LeanPool.Dart.RingProperties.P20.Def

/-! # Database of Ring Theory property 000021 -/

@[expose] public section

namespace DartLean

open MulOpposite

private theorem Ideal.map_mul_le' {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (I J : Ideal R) : Ideal.map f (I * J) ≤ Ideal.map f I * Ideal.map f J := by
  refine Ideal.map_le_iff_le_comap.2 <| Ideal.mul_le.2 fun r hri s hsj => Ideal.mem_comap.2 ?_
  rw [map_mul]
  exact Ideal.mul_mem_mul (Ideal.mem_map_of_mem f hri) (Ideal.mem_map_of_mem f hsj)

private theorem Ideal.map_map_symm {R S : Type*} [Semiring R] [Semiring S] (φ : R ≃+* S)
    (J : Ideal S) : Ideal.map (φ : R →+* S) (Ideal.map (φ.symm : S →+* R) J) = J := by
  have h := Ideal.map_of_equiv φ.symm (I := J)
  rwa [RingEquiv.symm_symm] at h

private theorem Ideal.map_mul_equiv {R S : Type*} [Semiring R] [Semiring S] (φ : R ≃+* S)
    (I J : Ideal R) :
    Ideal.map (φ : R →+* S) (I * J) = Ideal.map (φ : R →+* S) I * Ideal.map (φ : R →+* S) J := by
  refine le_antisymm (Ideal.map_mul_le' _ I J) ?_
  have h2 := Ideal.map_mul_le' (φ.symm : S →+* R)
    (Ideal.map (φ : R →+* S) I) (Ideal.map (φ : R →+* S) J)
  simp only [Ideal.map_of_equiv] at h2
  have h3 := Ideal.map_mono (f := (φ : R →+* S)) h2
  rwa [Ideal.map_map_symm] at h3

private theorem Ideal.map_pow_equiv {R S : Type*} [Semiring R] [Semiring S] (φ : R ≃+* S)
    (I : Ideal R) (n : ℕ) :
    Ideal.map (φ : R →+* S) (I ^ n) = Ideal.map (φ : R →+* S) I ^ n := by
  induction n with
  | zero => simp [Submodule.pow_zero, Ideal.one_eq_top, Ideal.map_top]
  | succ n ih => rw [Submodule.pow_succ, Submodule.pow_succ, Ideal.map_mul_equiv, ih]

/-- DART `PROP_000021` ("nilpotent radical"): the Jacobson radical is nilpotent. Formalized
directly as `IsNilpotent (Ring.jacobson R)` in `Ideal R`'s multiplicative monoid, where
`Ring.jacobson R` is Mathlib's Jacobson radical (the intersection of the maximal *left* ideals,
packaged as a two-sided ideal). This is exactly the `IsSemiprimaryRing.isNilpotent` field of
Mathlib's `IsSemiprimaryRing`.

Invariance under a ring isomorphism comes from `Ideal.map_jacobson_of_surjective` at `I = ⊥`
together with the local `Ideal.map_pow_equiv` above, exactly as in `P6`/`P20`/`P24`/`P26`.

**DART marks this `symmetric = true`.** Classically the Jacobson radical built from maximal left
ideals coincides with the one built from maximal right ideals (see `Ring.jacobson`'s own module
docstring in Mathlib, which states this as a fact even though it isn't proved there), and ideal
powers of a *single* ideal are insensitive to the factor-order reversal that `Rᵐᵒᵖ` introduces, so
"nilpotent radical" really is a two-sided notion. That left/right agreement is supplied by
`TauCeti.Ring.op_mem_jacobson_mulOpposite_iff`, so `symmetric` is a real proof below: `unop`
carries `Ring.jacobson Rᵐᵒᵖ ^ m` into `Ring.jacobson R ^ m` for every `m` (induction on `m`,
reversing each product via `Submodule.mul_induction_on` and
`TauCeti.Ring.op_mem_jacobson_mulOpposite_iff`), exactly as in `P20`'s "nilpotent half". -/
@[dart_property]
def P21 : SymmetricRingProperty where
  toPred R := IsNilpotent (Ring.jacobson R)
  well_defined {R S} _ _ φ h := by
    obtain ⟨n, hn⟩ := h
    refine ⟨n, ?_⟩
    have heq := Ideal.map_jacobson_of_surjective (f := (φ : R →+* S)) φ.surjective (I := ⊥)
      (by simp)
    simp only [Ideal.jacobson_bot, Ideal.map_bot] at heq
    rw [← heq, ← Ideal.map_pow_equiv, hn]
    simp
  symmetric {R} _ h := by
    obtain ⟨n, hn⟩ := h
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

private theorem P21.transfer {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : IsNilpotent (Ring.jacobson R)) : IsNilpotent (Ring.jacobson S) := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n, ?_⟩
  have heq := Ideal.map_jacobson_of_surjective (f := (φ : R →+* S)) φ.surjective (I := ⊥)
    (by simp)
  simp only [Ideal.jacobson_bot, Ideal.map_bot] at heq
  rw [← heq, ← Ideal.map_pow_of_surjective (φ : R →+* S) φ.surjective (Ring.jacobson R) n, hn]
  simp

/-- `P21` is invariant under `ULift`. -/
theorem P21.ulift_iff : RingPropertyULifts.{v, w} P21 P21 := fun {R : Type v} [Ring R] =>
  ⟨P21.transfer (ULift.ringEquiv : ULift.{w} R ≃+* R),
   P21.transfer (ULift.ringEquiv : ULift.{w} R ≃+* R).symm⟩

end

end DartLean
