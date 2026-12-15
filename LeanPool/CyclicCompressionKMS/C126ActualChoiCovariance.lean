/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.CyclicCompressionKMS.C126ChoiKrausRealization
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# C126 DRE1: genuine all-input channel covariance gives actual Choi covariance

The original finite Kraus family is arbitrary. Its output-first Choi matrix is
its actual coefficient Gram matrix, and its Choi action is proved equal to the
original Kraus action on every complex matrix. Covariance of individual Kraus
operators, Choi covariance, and a dilation are not premises.

This module proves only the fixed-unitary-pair Choi dependency. The positive
square root, environment representation, and dilation intertwiner are separate.
-/

@[expose] public section

noncomputable section
namespace C126ActualChoiCovariance

open C126TypedCyclicPhysicalRealization C126ChoiKrausRealization
open scoped BigOperators Matrix ComplexOrder Kronecker
attribute [local instance] Classical.propDecidable

variable {A B I : Type} [Fintype A] [Fintype B] [Fintype I]
  [DecidableEq A] [DecidableEq B]

/-- Output-first flattening. This avoids Mathlib `vec`'s reversed product order. -/
def krausFlatten (K : I → Rect B A) : Matrix (B × A) I ℂ :=
  Matrix.of fun x r => K r x.1 x.2

/-- The actual unnormalized channel Choi matrix, not a supplied covariance datum. -/
def krausChoi (K : I → Rect B A) : Matrix (B × A) (B × A) ℂ :=
  krausFlatten K * (krausFlatten K)ᴴ

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
theorem krausChoi_entry (K : I → Rect B A) (b c : B) (i j : A) :
    krausChoi K (b,i) (c,j) = ∑ r, K r b i * star (K r c j) := by
  simp only [krausChoi, krausFlatten, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.of_apply]

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
theorem krausChoi_posSemidef (K : I → Rect B A) :
    (krausChoi K).PosSemidef :=
  Matrix.posSemidef_self_mul_conjTranspose (krausFlatten K)

omit [Fintype B] [DecidableEq A] [DecidableEq B] in
/-- Binding to the accepted Choi action, on ALL complex input matrices. -/
theorem krausChoi_action (K : I → Rect B A) (X : Rect A A) :
    applyKraus K X = choiAction (krausChoi K) X := by
  ext b c
  simp only [applyKraus, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Finset.sum_mul, choiAction, Matrix.of_apply,
    krausChoi_entry]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2
    ext j
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro r _
  ring

omit [Fintype B] [DecidableEq B] in
/-- The coefficients also agree with the matrix-unit definition of channel Choi. -/
theorem choiAction_single (J : Matrix (B × A) (B × A) ℂ)
    (b c : B) (i j : A) :
    choiAction J (Matrix.single i j 1) b c = J (b,i) (c,j) := by
  simp [choiAction, Matrix.single, ite_and]

omit [Fintype B] [DecidableEq B] in
theorem krausChoi_eq_matrix_unit (K : I → Rect B A)
    (b c : B) (i j : A) :
    krausChoi K (b,i) (c,j) = applyKraus K (Matrix.single i j 1) b c := by
  rw [krausChoi_action, choiAction_single]

omit [Fintype B] [DecidableEq A] [DecidableEq B] in
/-- Equality on all inputs determines every complex Choi coefficient. -/
theorem choiAction_injective
    (J L : Matrix (B × A) (B × A) ℂ)
    (h : ∀ X : Rect A A, choiAction J X = choiAction L X) : J = L := by
  let _ : DecidableEq A := Classical.decEq A
  ext x y
  rcases x with ⟨b,i⟩
  rcases y with ⟨c,j⟩
  have hs := congrFun (congrFun (h (Matrix.single i j 1)) b) c
  simpa only [choiAction_single] using hs

omit [Fintype B] [DecidableEq A] [DecidableEq B] in
theorem krausChoi_eq_of_action_eq {I' : Type} [Fintype I']
    (K : I → Rect B A) (L : I' → Rect B A)
    (h : ∀ X : Rect A A, applyKraus K X = applyKraus L X) :
    krausChoi K = krausChoi L := by
  apply choiAction_injective
  intro X
  rw [← krausChoi_action, ← krausChoi_action]
  exact h X

/-- Two-sided transformation of a supplied Kraus family; no equivariance claim. -/
def transformedKraus (K : I → Rect B A) (UA : Rect A A) (UB : Rect B B) :
    I → Rect B A := fun r => UB * K r * UAᴴ

omit [DecidableEq A] [DecidableEq B] in
theorem transformedKraus_action (K : I → Rect B A)
    (UA : Rect A A) (UB : Rect B B) (X : Rect A A) :
    applyKraus (transformedKraus K UA UB) X =
      UB * applyKraus K (UAᴴ * X * UA) * UBᴴ := by
  simp only [applyKraus, transformedKraus, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro r _
  simp only [Matrix.mul_assoc]

omit [DecidableEq A] in
/-- Entrywise conjugation is multiplicative over complex matrix multiplication. -/
theorem entrywise_conj_mul (M N : Rect A A) :
    (M * N).map star = M.map star * N.map star := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, star_sum, star_mul]
  apply Finset.sum_congr rfl
  intro k _
  exact mul_comm _ _

omit [Fintype A] in
theorem entrywise_conj_one : (1 : Rect A A).map star = 1 := by
  ext i j
  simp [Matrix.map_apply, Matrix.one_apply]

omit [Fintype A] [DecidableEq A] in
theorem entrywise_conj_adjoint (M : Rect A A) :
    Mᴴ.map star = (M.map star)ᴴ := by
  ext i j
  simp only [Matrix.map_apply, Matrix.conjTranspose_apply]

/-- The required unitary action on output-first vectorized Kraus coefficients. -/
def choiRotation (UA : Rect A A) (UB : Rect B B) :
    Rect (B × A) (B × A) := UB ⊗ₖ UA.map star

omit [Fintype I] [DecidableEq A] [DecidableEq B] in
/-- The orientation is `UB tensor conjugate UA`, since the right Kraus action
is by `UA`'s adjoint. There is no transpose or adjoint substituted for conjugate. -/
theorem transformedKraus_flatten (K : I → Rect B A)
    (UA : Rect A A) (UB : Rect B B) :
    krausFlatten (transformedKraus K UA UB) =
      choiRotation UA UB * krausFlatten K := by
  ext x r
  rcases x with ⟨b,i⟩
  simp only [krausFlatten, Matrix.of_apply, transformedKraus,
    Matrix.mul_apply, Matrix.conjTranspose_apply, choiRotation,
    Matrix.kronecker_apply, Matrix.map_apply, Fintype.sum_prod_type,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro j _
  ring

omit [DecidableEq A] [DecidableEq B] in
/-- Choi transformation follows from the literal Gram factor, for any matrices. -/
theorem transformedKraus_choi (K : I → Rect B A)
    (UA : Rect A A) (UB : Rect B B) :
    krausChoi (transformedKraus K UA UB) =
      choiRotation UA UB * krausChoi K * (choiRotation UA UB)ᴴ := by
  simp only [krausChoi, transformedKraus_flatten, Matrix.conjTranspose_mul,
    Matrix.mul_assoc]

omit [DecidableEq B] in
/-- All-input covariance implies actual channel-Choi invariance. The input
cancellation is explicit; no individual Kraus covariance is assumed. -/
theorem krausChoi_invariant_of_covariant (K : I → Rect B A)
    (UA : Rect A A) (UB : Rect B B) (hUA : UA * UAᴴ = 1)
    (hcov : ∀ X : Rect A A,
      applyKraus K (UA * X * UAᴴ) = UB * applyKraus K X * UBᴴ) :
    choiRotation UA UB * krausChoi K * (choiRotation UA UB)ᴴ = krausChoi K := by
  rw [← transformedKraus_choi]
  apply krausChoi_eq_of_action_eq
  intro X
  rw [transformedKraus_action, ← hcov]
  have hc : UA * (UAᴴ * X * UA) * UAᴴ = X := by
    calc
      UA * (UAᴴ * X * UA) * UAᴴ = (UA * UAᴴ) * X * (UA * UAᴴ) := by
        simp only [Matrix.mul_assoc]
      _ = X := by rw [hUA, Matrix.one_mul, Matrix.mul_one]
  rw [hc]

/-- The tensor/conjugate rotation is isometric for unitary input/output data. -/
theorem choiRotation_adjoint_mul (UA : Rect A A) (UB : Rect B B)
    (hUA : UAᴴ * UA = 1) (hUB : UBᴴ * UB = 1) :
    (choiRotation UA UB)ᴴ * choiRotation UA UB = 1 := by
  have hconj : (UA.map star)ᴴ * UA.map star = 1 := by
    rw [← entrywise_conj_adjoint, ← entrywise_conj_mul, hUA, entrywise_conj_one]
  unfold choiRotation
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    hUB, hconj, Matrix.one_kronecker_one]

/-- The fixed-pair universal DRE1 dependency. Completeness and any chosen
Stinespring/Kraus equivariance are unnecessary for this Choi commutator.
Both input-unitarity directions are displayed for transparent cancellation. -/
theorem krausChoi_commute_of_covariant (K : I → Rect B A)
    (UA : Rect A A) (UB : Rect B B)
    (hUA_left : UAᴴ * UA = 1) (hUA_right : UA * UAᴴ = 1)
    (hUB_left : UBᴴ * UB = 1)
    (hcov : ∀ X : Rect A A,
      applyKraus K (UA * X * UAᴴ) = UB * applyKraus K X * UBᴴ) :
    Commute (krausChoi K) (UB ⊗ₖ UA.map star) := by
  have hinv := krausChoi_invariant_of_covariant K UA UB hUA_right hcov
  have hiso := choiRotation_adjoint_mul UA UB hUA_left hUB_left
  have hc := congrArg (fun M : Rect (B × A) (B × A) => M * choiRotation UA UB) hinv
  have heq : choiRotation UA UB * krausChoi K = krausChoi K * choiRotation UA UB := by
    simpa only [Matrix.mul_assoc, hiso, Matrix.mul_one] using hc
  exact heq.symm

end C126ActualChoiCovariance
