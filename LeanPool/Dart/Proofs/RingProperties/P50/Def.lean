/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P14.Def
public import LeanPool.Dart.Proofs.Radicals.JacobsonIdempotent
public import TauCeti.RingTheory.Jacobson.MulOpposite

/-! # Database of Ring Theory property 000050 -/

@[expose] public section

universe u

namespace DartLean

namespace P50

open MulOpposite

/-- "lift/rad": idempotents of `R ⧸ J(R)` lift to idempotents of `R`. -/
def LiftRad (R : Type u) [Ring R] : Prop :=
  ∀ x : R, IsIdempotentElem (Ideal.Quotient.mk (Ring.jacobson R) x) →
    ∃ e : R, IsIdempotentElem e ∧
      Ideal.Quotient.mk (Ring.jacobson R) e = Ideal.Quotient.mk (Ring.jacobson R) x

/-- Element-level restatement of `LiftRad`, avoiding the quotient. -/
theorem liftRad_iff {R : Type u} [Ring R] :
    LiftRad R ↔ ∀ x : R, x * x - x ∈ Ring.jacobson R →
      ∃ e : R, e * e = e ∧ e - x ∈ Ring.jacobson R := by
  simp only [LiftRad, IsIdempotentElem, ← map_mul, Ideal.Quotient.eq]

theorem liftRad_map {R S : Type u} [Ring R] [Ring S] (φ : R ≃+* S)
    (hjac : ∀ x : R, φ x ∈ Ring.jacobson S ↔ x ∈ Ring.jacobson R)
    (h : LiftRad R) : LiftRad S := by
  rw [liftRad_iff] at h ⊢
  intro y hy
  have hy' : φ.symm y * φ.symm y - φ.symm y ∈ Ring.jacobson R := by
    rw [← hjac]
    simpa using hy
  obtain ⟨e, he, hem⟩ := h _ hy'
  refine ⟨φ e, by rw [← map_mul, he], ?_⟩
  have := (hjac (e - φ.symm y)).mpr hem
  simpa using this

theorem liftRad_op {R : Type u} [Ring R] (h : LiftRad R) : LiftRad Rᵐᵒᵖ := by
  rw [liftRad_iff] at h ⊢
  intro x hx
  have hx' : x.unop * x.unop - x.unop ∈ Ring.jacobson R := by
    rw [← TauCeti.Ring.op_mem_jacobson_mulOpposite_iff]
    have : op (x.unop * x.unop - x.unop) = x * x - x := by
      simp [op_mul]
    rwa [this]
  obtain ⟨e, he, hem⟩ := h _ hx'
  refine ⟨op e, by rw [← op_mul, he], ?_⟩
  have : op e - x = op (e - x.unop) := by simp
  rw [this, TauCeti.Ring.op_mem_jacobson_mulOpposite_iff]
  exact hem

/-- The canonical isomorphism `(R ⧸ J(R))ᵐᵒᵖ ≃+* Rᵐᵒᵖ ⧸ J(Rᵐᵒᵖ)`.

TauCeti supplies this in the other direction as
`Ring.quotientJacobsonMulOppositeRingEquiv`. -/
noncomputable def opQuotJacobsonEquiv (R : Type u) [Ring R] :
    (R ⧸ Ring.jacobson R)ᵐᵒᵖ ≃+* Rᵐᵒᵖ ⧸ Ring.jacobson Rᵐᵒᵖ :=
  (TauCeti.Ring.quotientJacobsonMulOppositeRingEquiv R).symm

end P50

open P50 in
/-- DART's `PROP_000050`, "semiregular": `R` is lift/rad and `R ⧸ J(R)` is von Neumann regular.

Von Neumann regularity is DART's `PROP_000014` (`P14`), applied here to the quotient ring
`R ⧸ Ring.jacobson R`.

DART marks `PROP_000050` `symmetric: true`. Both halves are genuinely two-sided here: `LiftRad`
transports to `Rᵐᵒᵖ` using the left-right symmetry of the Jacobson radical
(`TauCeti.Ring.op_mem_jacobson_mulOpposite_iff`), and von Neumann regularity is symmetric via
`P14.symmetric` together with the isomorphism `(R ⧸ J(R))ᵐᵒᵖ ≃+* Rᵐᵒᵖ ⧸ J(Rᵐᵒᵖ)`. -/
@[dart_property]
def P50 : SymmetricRingProperty where
  toPred R := LiftRad R ∧ P14 (R ⧸ Ring.jacobson R)
  well_defined {R S} _ _ φ h := by
    obtain ⟨h1, h2⟩ := h
    have heq := Ideal.map_jacobson_of_surjective (f := (φ : R →+* S)) φ.surjective (I := ⊥)
      (by simp)
    simp only [Ideal.jacobson_bot, Ideal.map_bot] at heq
    refine ⟨liftRad_map φ (mem_jacobson_congr φ) h1, ?_⟩
    exact P14.well_defined
      (Ideal.quotientEquiv (Ring.jacobson R) (Ring.jacobson S) φ heq.symm) h2
  symmetric {R} _ h := by
    obtain ⟨h1, h2⟩ := h
    exact ⟨liftRad_op h1, P14.well_defined (opQuotJacobsonEquiv R) (P14.symmetric h2)⟩

section

universe v w

/-- Heterogeneous version of `P14`'s von-Neumann-regularity transfer (that file's copy is
private and pinned to a single ambient universe via `SymmetricRingProperty.well_defined`). -/
private theorem P50.vnr_transfer {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : IsVonNeumannRegular R) : IsVonNeumannRegular S := fun z => by
  obtain ⟨y, hy⟩ := h (φ.symm z)
  exact ⟨φ y, by simpa using congrArg φ hy⟩

/-- Heterogeneous version of `MulEquiv.isUnit_map`. -/
private theorem P50.isUnit_ringEquiv' {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S) (a : R) :
    IsUnit (φ a) ↔ IsUnit a :=
  ⟨fun h ↦ by simpa using h.map (φ.symm : S →+* R), fun h ↦ h.map (φ : R →+* S)⟩

/-- Heterogeneous version of `P50.mem_jacobson_congr`. -/
private theorem P50.mem_jacobson_congr' {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S) (x : R) :
    φ x ∈ Ring.jacobson S ↔ x ∈ Ring.jacobson R := by
  simp only [mem_jacobson_iff_isUnit]
  constructor
  · intro h y z
    have := h (φ y) (φ z)
    rw [show (1 : S) + φ y * φ x * φ z = φ (1 + y * x * z) by simp] at this
    exact (P50.isUnit_ringEquiv' φ _).mp this
  · intro h y z
    have := h (φ.symm y) (φ.symm z)
    have h2 := (P50.isUnit_ringEquiv' φ (1 + φ.symm y * x * φ.symm z)).mpr this
    simpa using h2

/-- Heterogeneous version of `P50.liftRad_map`. -/
private theorem P50.liftRad_map' {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : P50.LiftRad R) : P50.LiftRad S := by
  rw [P50.liftRad_iff] at h ⊢
  intro y hy
  have hy' : φ.symm y * φ.symm y - φ.symm y ∈ Ring.jacobson R := by
    rw [← P50.mem_jacobson_congr' φ]
    simpa using hy
  obtain ⟨e, he, hem⟩ := h _ hy'
  refine ⟨φ e, by rw [← map_mul, he], ?_⟩
  have := (P50.mem_jacobson_congr' φ (e - φ.symm y)).mpr hem
  simpa using this

/-- The `P50.well_defined` argument, restated heterogeneously so it can be applied with
`φ := ULift.ringEquiv` or its `.symm`. -/
theorem P50.transfer {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : P50.LiftRad R ∧ P14 (R ⧸ Ring.jacobson R)) :
    P50.LiftRad S ∧ P14 (S ⧸ Ring.jacobson S) := by
  obtain ⟨h1, h2⟩ := h
  have heq := Ideal.map_jacobson_of_surjective (f := (φ : R →+* S)) φ.surjective (I := ⊥)
    (by simp)
  simp only [Ideal.jacobson_bot, Ideal.map_bot] at heq
  refine ⟨P50.liftRad_map' φ h1, ?_⟩
  exact P50.vnr_transfer
    (Ideal.quotientEquiv (Ring.jacobson R) (Ring.jacobson S) φ heq.symm) h2

/-- `P50` (semiregular) is invariant under `ULift`. -/
theorem P50.ulift_iff : RingPropertyULifts.{v, w} P50 P50 := fun {R : Type v} [Ring R] =>
  ⟨P50.transfer ULift.ringEquiv, P50.transfer ULift.ringEquiv.symm⟩

end

end DartLean
