/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.CyclicCompressionKMS.C126ActualChoiCovariance
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-!
# C126 DRE1: canonical finite covariant Stinespring construction

An arbitrary complete finite Kraus family determines its actual output-first
Gram Choi matrix J.  D((b,r),i) = sqrt(J)((b,i),r), with E=B×A.
No dilation, isometry, Kraus equivariance, or minimality is a premise.
The environment action is entrywise conjugation of UB tensor conjugate UA.
The realization identity holds on every complex input matrix.
-/

@[expose] public section

noncomputable section
namespace C126FiniteCovariantStinespring

open C126TypedCyclicPhysicalRealization C126PsdPurification
open C126ChoiKrausRealization C126ActualChoiCovariance
open scoped BigOperators Matrix ComplexOrder MatrixOrder Kronecker
attribute [local instance] Classical.propDecidable

variable {A B I E : Type} [Fintype A] [Fintype B] [Fintype I] [Fintype E]
  [DecidableEq A] [DecidableEq B] [DecidableEq E]

/-- The actual partial trace over the second output factor. -/
def traceRight (Z : Rect (B × E) (B × E)) : Rect B B :=
  Matrix.of fun b c => ∑ r, Z (b,r) (c,r)

/-- Stack a finite Kraus family into a rectangular dilation matrix. -/
def stackKraus (K : I → Rect B A) : Rect (B × I) A :=
  Matrix.of fun x i => K x.2 x.1 i

omit [Fintype A] [DecidableEq A] [DecidableEq B] in
/-- The generic stack Gram identity. -/
theorem stackKraus_gram (K : I → Rect B A) :
    (stackKraus K)ᴴ * stackKraus K = ∑ r, (K r)ᴴ * K r := by
  ext i j
  simp only [stackKraus, Matrix.of_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Fintype.sum_prod_type, Matrix.sum_apply]
  exact Finset.sum_comm

omit [Fintype B] [DecidableEq A] [DecidableEq B] in
/-- The generic stack implements the Kraus map on ALL complex matrices. -/
theorem stackKraus_traceRight (K : I → Rect B A) (X : Rect A A) :
    traceRight (stackKraus K * X * (stackKraus K)ᴴ) = applyKraus K X := by
  ext b c
  simp only [traceRight, stackKraus, Matrix.of_apply, applyKraus,
    Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]

omit [Fintype A] [DecidableEq B] in
/-- Completeness gives the actual Choi partial trace, with its input-index swap. -/
theorem krausChoi_traceRight (K : I → Rect B A) (hK : Complete K) (i j : A) :
    (∑ b, krausChoi K (b,i) (b,j)) = (1 : Rect A A) i j := by
  have hc := congrFun (congrFun hK j) i
  change (∑ r, (K r)ᴴ * K r) j i = (1 : Rect A A) j i at hc
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply] at hc
  calc
    (∑ b, krausChoi K (b,i) (b,j)) = ∑ r, ∑ b, star (K r b j) * K r b i := by
      simp only [krausChoi_entry]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro b _
      exact mul_comm _ _
    _ = (1 : Rect A A) j i := hc
    _ = (1 : Rect A A) i j := by simp only [Matrix.one_apply, eq_comm]

/-- The fixed, canonical dilation; the environment is B×A, including singular J. -/
def canonicalDilation (K : I → Rect B A) : Rect (B × (B × A)) A :=
  stackKraus (choiKraus (krausChoi K))

theorem canonicalDilation_entry (K : I → Rect B A) (b : B) (r : B × A) (i : A) :
    canonicalDilation K (b,r) i = purificationFactor (krausChoi K) (b,i) r := rfl

/-- Isometry is derived from original completeness, not supplied for D. -/
theorem canonicalDilation_isometry (K : I → Rect B A) (hK : Complete K) :
    (canonicalDilation K)ᴴ * canonicalDilation K = 1 := by
  rw [canonicalDilation, stackKraus_gram]
  exact choiKraus_complete (krausChoi K) (krausChoi_posSemidef K)
    (krausChoi_traceRight K hK)

/-- The constructed dilation implements the ORIGINAL channel on every input. -/
theorem canonicalDilation_realizes (K : I → Rect B A) (X : Rect A A) :
    traceRight (canonicalDilation K * X * (canonicalDilation K)ᴴ) = applyKraus K X := by
  rw [canonicalDilation, stackKraus_traceRight,
    choiKraus_action _ (krausChoi_posSemidef K), krausChoi_action]

/-- A reshape with an arbitrary finite column environment. -/
def stackFactor (P : Matrix (B × A) E ℂ) : Rect (B × E) A :=
  Matrix.of fun x i => P (x.1,i) x.2

omit [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Exact output-first tensor orientation.  Entrywise conjugation of Q, rather
than its adjoint, acts on the environment index. -/
theorem stackFactor_two_sided (P : Matrix (B × A) E ℂ)
    (UA : Rect A A) (UB : Rect B B) (Q : Rect E E) :
    stackFactor (choiRotation UA UB * P * Qᴴ) =
      (UB ⊗ₖ Q.map star) * stackFactor P * UAᴴ := by
  ext x i
  rcases x with ⟨b,r⟩
  simp only [stackFactor, Matrix.of_apply, choiRotation, Matrix.mul_apply,
    Matrix.kronecker_apply, Matrix.map_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2
    ext c
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro s _
  ring

/-- Functional calculus transports the genuine channel-Choi commutator to its
chosen positive square root. There is no rank or invertibility hypothesis. -/
theorem canonicalFactor_commute (K : I → Rect B A)
    (UA : Rect A A) (UB : Rect B B)
    (hUA_left : UAᴴ * UA = 1) (hUA_right : UA * UAᴴ = 1)
    (hUB_left : UBᴴ * UB = 1)
    (hcov : ∀ X : Rect A A,
      applyKraus K (UA * X * UAᴴ) = UB * applyKraus K X * UBᴴ) :
    Commute (purificationFactor (krausChoi K)) (choiRotation UA UB) := by
  have hc := krausChoi_commute_of_covariant K UA UB hUA_left hUA_right hUB_left hcov
  exact hc.cfcₙ_nnreal NNReal.sqrt

/-- Universal fixed-unitary finite covariance. The environment is the entrywise
conjugate of UB tensor conjugate UA; it is not the adjoint representation. -/
theorem canonicalDilation_intertwines (K : I → Rect B A)
    (UA : Rect A A) (UB : Rect B B)
    (hUA_left : UAᴴ * UA = 1) (hUA_right : UA * UAᴴ = 1)
    (hUB_left : UBᴴ * UB = 1)
    (hcov : ∀ X : Rect A A,
      applyKraus K (UA * X * UAᴴ) = UB * applyKraus K X * UBᴴ) :
    (UB ⊗ₖ (choiRotation UA UB).map star) * canonicalDilation K =
      canonicalDilation K * UA := by
  let R := choiRotation UA UB
  let P := purificationFactor (krausChoi K)
  have hc : Commute P R :=
    canonicalFactor_commute K UA UB hUA_left hUA_right hUB_left hcov
  have hRleft : Rᴴ * R = 1 := choiRotation_adjoint_mul UA UB hUA_left hUB_left
  have hRright : R * Rᴴ = 1 := mul_eq_one_comm.mp hRleft
  have hPinv : R * P * Rᴴ = P := by
    rw [← hc.eq, Matrix.mul_assoc, hRright, Matrix.mul_one]
  have hs : (UB ⊗ₖ R.map star) * stackFactor P * UAᴴ = stackFactor P := by
    rw [← stackFactor_two_sided P UA UB R]
    change stackFactor (R * P * Rᴴ) = stackFactor P
    rw [hPinv]
  have hm := congrArg (fun M : Rect (B × (B × A)) A => M * UA) hs
  simpa only [Matrix.mul_assoc, hUA_left, Matrix.mul_one,
    canonicalDilation, stackKraus, choiKraus, stackFactor, Matrix.of_apply, P, R] using hm

/-- All three physical conclusions from a finite complete family and all-input
covariance. Completeness is used only for isometry. -/
theorem finite_covariant_stinespring (K : I → Rect B A) (hK : Complete K)
    (UA : Rect A A) (UB : Rect B B)
    (hUA_left : UAᴴ * UA = 1) (hUA_right : UA * UAᴴ = 1)
    (hUB_left : UBᴴ * UB = 1)
    (hcov : ∀ X : Rect A A,
      applyKraus K (UA * X * UAᴴ) = UB * applyKraus K X * UBᴴ) :
    (canonicalDilation K)ᴴ * canonicalDilation K = 1 ∧
    (∀ X : Rect A A,
      traceRight (canonicalDilation K * X * (canonicalDilation K)ᴴ) = applyKraus K X) ∧
    (UB ⊗ₖ (UB ⊗ₖ UA.map star).map star) * canonicalDilation K =
      canonicalDilation K * UA :=
  ⟨canonicalDilation_isometry K hK, canonicalDilation_realizes K,
    canonicalDilation_intertwines K UA UB hUA_left hUA_right hUB_left hcov⟩

end C126FiniteCovariantStinespring
