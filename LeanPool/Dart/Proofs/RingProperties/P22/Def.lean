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

/-! # Database of Ring Theory property 000022 -/

@[expose] public section

namespace DartLean

/-- DART `PROP_000022` ("nil radical"): the Jacobson radical is nil, i.e. every element of
`Ring.jacobson R` is nilpotent. Note this is strictly weaker than `PROP_000128` ("rad-nil",
`Nil(R) = J(R)`, formalized as `P128`), which additionally asks that *every* nilpotent element
lie in the Jacobson radical.

Transfer along `φ : R ≃+* S` uses `Ideal.map_jacobson_of_surjective` at `I = ⊥` to see every
element of `Ring.jacobson S` as `φ x` for some `x ∈ Ring.jacobson R`, then pushes nilpotency
forward along the ring hom.

**DART marks this `symmetric = true`.** As with `P6`, this rests on the classical fact that the
left and right Jacobson radicals coincide; proved via
`TauCeti.Ring.op_mem_jacobson_mulOpposite_iff`, combined with the `op`-invariance of
`IsNilpotent`. -/
@[dart_property]
def P22 : SymmetricRingProperty where
  toPred R := ∀ x ∈ Ring.jacobson R, IsNilpotent x
  well_defined {R S} _ _ φ h := by
    have heq := Ideal.map_jacobson_of_surjective (f := (φ : R →+* S)) φ.surjective (I := ⊥)
      (by simp)
    simp only [Ideal.jacobson_bot, Ideal.map_bot] at heq
    intro y hy
    rw [← heq] at hy
    obtain ⟨x, hx, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ φ.surjective).mp hy
    exact IsNilpotent.map (h x hx) (φ : R →+* S)
  symmetric {R} _ h := by
    intro y hy
    obtain ⟨x, rfl⟩ : ∃ x : R, MulOpposite.op x = y := ⟨y.unop, rfl⟩
    have hx : x ∈ Ring.jacobson R := TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mp hy
    obtain ⟨n, hn⟩ := h x hx
    exact ⟨n, by rw [← MulOpposite.op_pow, hn, MulOpposite.op_zero]⟩

section

universe v w

private theorem P22.transfer {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : ∀ x ∈ Ring.jacobson R, IsNilpotent x) : ∀ y ∈ Ring.jacobson S, IsNilpotent y := by
  have heq := Ideal.map_jacobson_of_surjective (f := (φ : R →+* S)) φ.surjective (I := ⊥)
    (by simp)
  simp only [Ideal.jacobson_bot, Ideal.map_bot] at heq
  intro y hy
  rw [← heq] at hy
  obtain ⟨x, hx, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ φ.surjective).mp hy
  exact IsNilpotent.map (h x hx) (φ : R →+* S)

/-- `P22` is invariant under `ULift`. -/
theorem P22.ulift_iff : RingPropertyULifts.{v, w} P22 P22 := fun {R : Type v} [Ring R] =>
  ⟨P22.transfer (ULift.ringEquiv : ULift.{w} R ≃+* R),
   P22.transfer (ULift.ringEquiv : ULift.{w} R ≃+* R).symm⟩

end

end DartLean
