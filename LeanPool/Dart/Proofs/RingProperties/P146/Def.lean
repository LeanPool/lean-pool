/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P48.Def

import TauCeti.RingTheory.Jacobson.MulOpposite

/-! # Database of Ring Theory property 000146 -/

@[expose] public section

namespace DartLean

open MulOpposite

namespace P146

/-- `x` is idempotent modulo the Jacobson radical iff `x * x - x ∈ J(R)`. -/
theorem isIdempotentElem_mk_iff {R : Type u} [Ring R] (x : R) :
    IsIdempotentElem (Ideal.Quotient.mk (Ring.jacobson R) x) ↔ x * x - x ∈ Ring.jacobson R := by
  constructor
  · intro hx
    rw [← Ideal.Quotient.eq, map_mul]
    exact hx
  · intro hx
    change Ideal.Quotient.mk (Ring.jacobson R) x * Ideal.Quotient.mk (Ring.jacobson R) x = _
    rw [← map_mul, Ideal.Quotient.eq]
    exact hx

/-- The "lift/rad" condition (idempotents lift modulo the Jacobson radical), stated for the
quotient ring `R ⧸ J(R)`. -/
def LiftRad (R : Type u) [Ring R] : Prop :=
  ∀ x : R, IsIdempotentElem (Ideal.Quotient.mk (Ring.jacobson R) x) →
    ∃ e : R, IsIdempotentElem e ∧
      Ideal.Quotient.mk (Ring.jacobson R) e = Ideal.Quotient.mk (Ring.jacobson R) x

/-- Elementwise reformulation of `LiftRad`, avoiding the quotient. -/
theorem liftRad_iff (R : Type u) [Ring R] :
    LiftRad R ↔ ∀ x : R, x * x - x ∈ Ring.jacobson R →
      ∃ e : R, IsIdempotentElem e ∧ e - x ∈ Ring.jacobson R := by
  unfold LiftRad
  constructor
  · intro h x hx
    obtain ⟨e, he, hex⟩ := h x ((isIdempotentElem_mk_iff x).mpr hx)
    exact ⟨e, he, Ideal.Quotient.eq.mp hex⟩
  · intro h x hx
    obtain ⟨e, he, hex⟩ := h x ((isIdempotentElem_mk_iff x).mp hx)
    exact ⟨e, he, Ideal.Quotient.eq.mpr hex⟩

end P146

/-- DART `PROP_000146` ("potent"): `R` is `I_0` (semipotent, `PROP_000048` = `P48`) and `R` is
lift/rad, i.e. idempotents of `R ⧸ J(R)` lift to idempotents of `R`.

`Ring.jacobson R` is Mathlib's Jacobson radical; it carries an `IsTwoSided` instance, so the
quotient ring `R ⧸ Ring.jacobson R` and `Ideal.Quotient.mk` are available for a general
(noncommutative) `Ring R`.

**DART marks this `symmetric = true`**, and the `symmetric` field is a real proof: the `I_0`
half is `P48.symmetric`, and the lift/rad half transports through `op`/`unop` using the left/right
symmetry of the Jacobson radical (`TauCeti.Ring.op_mem_jacobson_mulOpposite_iff`) — via the
elementwise reformulation `P146.liftRad_iff`, since `op (x * x - x) = op x * op x - op x`. -/
@[dart_property]
def P146 : SymmetricRingProperty where
  toPred R := P48 R ∧ P146.LiftRad R
  well_defined {R S} _ _ φ h := by
    refine ⟨P48.well_defined φ h.1, ?_⟩
    rw [P146.liftRad_iff] at h ⊢
    intro y hy
    have hy' : φ.symm y * φ.symm y - φ.symm y ∈ Ring.jacobson R := by
      have : φ.symm (y * y - y) ∈ Ring.jacobson R := P48.mem_jacobson_map φ.symm hy
      simpa using this
    obtain ⟨e, he, hex⟩ := h.2 _ hy'
    refine ⟨φ e, ?_, ?_⟩
    · change φ e * φ e = φ e
      rw [← map_mul, he]
    · have := P48.mem_jacobson_map φ hex
      simpa using this
  symmetric {R} _ h := by
    refine ⟨P48.symmetric h.1, ?_⟩
    rw [P146.liftRad_iff] at h ⊢
    intro y hy
    have hy' : unop y * unop y - unop y ∈ Ring.jacobson R := by
      refine TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mp ?_
      have : op (unop y * unop y - unop y) = y * y - y := by simp
      rwa [this]
    obtain ⟨e, he, hex⟩ := h.2 _ hy'
    refine ⟨op e, ?_, ?_⟩
    · change op e * op e = op e
      rw [← op_mul, he]
    · have := TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mpr hex
      simpa using this

section

universe v w

/-- Heterogeneous restatement of `P48.mem_jacobson_map`, without pinning `R` and `S` to a
shared universe (`Ideal.map_jacobson_of_surjective` is already stated for independent
universes). -/
theorem P48.mem_jacobson_map' {R : Type*} {S : Type*} [Ring R] [Ring S] (φ : R ≃+* S) {x : R}
    (hx : x ∈ Ring.jacobson R) : φ x ∈ Ring.jacobson S := by
  have heq := Ideal.map_jacobson_of_surjective (f := (φ : R →+* S)) φ.surjective (I := ⊥)
    (by simp)
  simp only [Ideal.jacobson_bot, Ideal.map_bot] at heq
  rw [← heq]
  exact Ideal.mem_map_of_mem _ hx

/-- Heterogeneous transfer of `P48`'s predicate (`I_0`/semipotent) along a ring isomorphism,
without pinning `R` and `S` to a shared universe (same argument as `P48.well_defined`). -/
theorem P48.of_ringEquiv {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : ∀ I : Ideal R, ¬ I ≤ Ring.jacobson R → ∃ e ∈ I, IsIdempotentElem e ∧ e ≠ 0) :
    ∀ I : Ideal S, ¬ I ≤ Ring.jacobson S → ∃ e ∈ I, IsIdempotentElem e ∧ e ≠ 0 := by
  intro I hI
  obtain ⟨y, hyI, hyJ⟩ : ∃ y ∈ I, y ∉ Ring.jacobson S := by
    by_contra hc
    push Not at hc
    exact hI hc
  have hcomap : ¬ Ideal.comap (φ : R →+* S) I ≤ Ring.jacobson R := by
    intro hle
    refine hyJ ?_
    have hmem : φ.symm y ∈ Ideal.comap (φ : R →+* S) I :=
      Ideal.mem_comap.mpr (by simpa using hyI)
    simpa using P48.mem_jacobson_map' φ (hle hmem)
  obtain ⟨e, heI, hee, he0⟩ := h _ hcomap
  refine ⟨φ e, Ideal.mem_comap.mp heI, ?_, ?_⟩
  · change φ e * φ e = φ e
    rw [← map_mul, hee]
  · simpa using he0

/-- Heterogeneous transfer of `P146`'s predicate along a ring isomorphism (same argument as
`P146.well_defined`, without pinning `R` and `S` to a shared universe). -/
theorem P146.of_ringEquiv {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : P48 R ∧ P146.LiftRad R) : P48 S ∧ P146.LiftRad S := by
  refine ⟨P48.of_ringEquiv φ h.1, ?_⟩
  rw [P146.liftRad_iff] at h ⊢
  intro y hy
  have hy' : φ.symm y * φ.symm y - φ.symm y ∈ Ring.jacobson R := by
    have : φ.symm (y * y - y) ∈ Ring.jacobson R := P48.mem_jacobson_map' φ.symm hy
    simpa using this
  obtain ⟨e, he, hex⟩ := h.2 _ hy'
  refine ⟨φ e, ?_, ?_⟩
  · change φ e * φ e = φ e
    rw [← map_mul, he]
  · have := P48.mem_jacobson_map' φ hex
    simpa using this

/-- `P146` is invariant under `ULift`. -/
theorem P146.ulift_iff : RingPropertyULifts.{v, w} P146 P146 := fun {R : Type v} [Ring R] =>
  ⟨fun h => P146.of_ringEquiv ULift.ringEquiv h, fun h => P146.of_ringEquiv ULift.ringEquiv.symm h⟩

end

end DartLean
