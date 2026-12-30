/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.Algebra.Module.StablyFree.Basic
public import Mathlib.LinearAlgebra.Matrix.Dual
public import LeanPool.GeneralizedRiemannHypothesis.Lib.General.LinearAlgebra.ExtendColumns
public import LeanPool.GeneralizedRiemannHypothesis.Lib.General.Analysis.ZpowSum

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! General lemmas of linear algebra and matrices (textbook or folklore).

General lemmas of commutative and general algebra (textbook or folklore).

Set-up used by: Gauss sums of a character of the determinant over matrix rings.

This file: Generalised inverses, factorisation through a column space, ye + bx = 1 over a field.
Linear duality: vectors agreeing under all annihilating functionals agree modulo two subspaces.
Integral vectors and matrices over a subring, generalised index, lattices, congruence levels. -/

@[expose] public section

namespace GRH

open Matrix Pi Submodule

variable {k l m n} [Field k] [Fintype l] [Fintype m] [Fintype n] {x : Matrix m n k}

lemma exists_generalized_inverse {M N} [AddCommGroup M] [AddCommGroup N] [Module k M] [Module k N]
  (f : M →ₗ[k]
  N) : ∃ s : N →ₗ[k] M, ∀ x, f (s (f x)) = f x := (f.rangeRestrict.exists_rightInverse_of_surjective
  (by simp)).rec fun g h ↦ g.exists_extend.imp fun | _, rfl => (congr($h ⟨_, ·, rfl⟩))

omit [Fintype l] [Fintype m] in
lemma Filling.exists_mul_eq_of_col_mem_range {y} (h : ∀ b, y.col b ∈ x.mulVecLin.range) : ∃ s :
    Matrix n l k, x * s = y := ⟨_, ext_col (h · |>.choose_spec)⟩

/-- Over a field, if the kernel of the matrix x lies in the column space of the matrix y, then
ye + bx = 1 for some matrices e and b. -/
lemma exists_mul_add_mul_eq {y : Matrix n l k} (h : x.mulVecLin.ker ≤ y.mulVecLin.range) : ∃ (e :
  Matrix l n k) (b : Matrix n m k), y * e + b * x = 1 := by
  obtain ⟨b, hb⟩ := exists_generalized_inverse x.mulVecLin
  have hc : ∀ i, (1 - b.toMatrix' * x).col i ∈ y.mulVecLin.range := by
    intro i
    apply h
    rw [LinearMap.mem_ker, ← mulVec_single_one, sub_mulVec, one_mulVec, ← mulVec_mulVec,
      LinearMap.toMatrix'_mulVec, ← mulVecLin_apply, map_sub, hb, sub_self]
  obtain ⟨e, he⟩ := Filling.exists_mul_eq_of_col_mem_range (x := y) hc
  exact ⟨e, b.toMatrix', add_eq_of_eq_sub he⟩

/-- Let s, s' be sets of column indices. If every linear form l killing the columns of P in s
and those of P' in s' has l(PX) = l(P'Y), then Px = P'y for some x equal to X off s and y
equal to Y off s'. -/
lemma exists_mulVec_eq_of_annihilator {F ι α} [Field F] [Fintype ι] [Fintype α] (P P' : Matrix ι α
  F) (s s' : Set α) X Y (H : ∀ l, (∀ b ∈ s, (l ᵥ* P) b = 0) → (∀ b ∈ s', (l ᵥ* P') b = 0) → l ᵥ*
  P ⬝ᵥ X = l ᵥ* P' ⬝ᵥ Y) : ∃ x y, P *ᵥ x = P' *ᵥ y ∧ (∀ b ∉ s, x b = X b) ∧ ∀ b ∉ s', y b = Y b :=
  have ⟨(u, v), _⟩ : P *ᵥ X - P' *ᵥ Y ∈ map (P'.toLin'.coprod (-P).toLin') ((spanSubset F s').prod
    (spanSubset F s)) := Not.imp_symm exists_le_ker_of_notMem (by simp [(dotProductEquiv
    ..).surjective.forall, map_span_le, spanSubset, dotProduct_mulVec]; grind [vecMul_apply])
  ⟨v + X, u + Y, by simp_all [mem_spanSubset_iff]; grind⟩

variable {A} [CommRing A] {R : Subring A} {l : _} {m n : Type*} {M N : Matrix m n A}
  (R' : Subring A) {g : Aˣ}

/-- The R-module R^n of vectors in A^n with all entries in R. -/
def intVectors n : Submodule R' (n → A) :=
    ⟨⟨⟨{v | ∀ i, v i ∈ R'}, by aesop⟩, by simp⟩, by simp_all [mul_mem, R'.smul_def]⟩

/-- All entries of the matrix M lie in R. -/
def IsIntMatrix (R : Subring A) {m n} (M : Matrix m n A) := ∀ i j, M i j ∈ R

/-- The index of M ∩ M' in M', as additive groups (0 if infinite). -/
noncomputable abbrev submoduleIndex (M M' : Submodule R (m → A)) :=
  M.toAddSubgroup.relIndex M'.toAddSubgroup

attribute [local simp] IsIntMatrix mulVec_eq_sum Matrix.mul_apply mul_mem intVectors sum_mem

lemma IsIntMatrix.add : IsIntMatrix R M → IsIntMatrix R N → IsIntMatrix R (M + N) := by aesop

lemma IsIntMatrix.sub : IsIntMatrix R M → IsIntMatrix R N → IsIntMatrix R (M - N) := by aesop

lemma IsIntMatrix.smul {a} : a ∈ R → IsIntMatrix R M → IsIntMatrix R (a • M) := by aesop

lemma IsIntMatrix.isInt_transpose : IsIntMatrix R M → IsIntMatrix R Mᵀ := by aesop

lemma IsIntMatrix.one : @IsIntMatrix A _ R n n 1 := by aesop

lemma Filling.mem_span_unit_iff {x} : x ∈ R ∙ g.val ↔ g⁻¹ * x ∈ R := by aesop

lemma IsIntMatrix.mulVec [Fintype n] {v} : IsIntMatrix R M → v ∈ intVectors R n →
  M *ᵥ v ∈ intVectors R m := by aesop

lemma IsIntMatrix.mul [Fintype n] {N} : IsIntMatrix R M → @IsIntMatrix A _ R n l N →
  IsIntMatrix R (M * N) := by aesop

/-- The subring R is stable under the involution of A. -/
class IsStarStable (R : Subring A) [StarRing A] where star_mem {a} : a ∈ R → star a ∈ R

variable {m n : Type*} (M : Matrix m n A) [Fintype n] [StarRing A]

/-- Properties of Ô ⊂ 𝔸_f abstracted to R ⊂ A: R is compact open, conjugation-stable, satisfies
`IsValuationPair`, and contains i, τ, c with i² = −1, ī = −i, τ + τBar = 1, cBarc = −1. -/
class IsAdelic [TopologicalSpace A] (R : outParam (Subring A)) extends IsStarStable R where
  exists_topology : @IsOpen A _ R ∧ @IsCompact A _ R
  isValuationPair : IsValuationPair R
  exists_skew_unit : ∃ i ∈ R, ∃ τ ∈ R, -i * i = 1 ∧ star i = -i ∧ τ + star τ = 1
  exists_norm_neg_one : ∃ c ∈ R, star c * c = -1

/-- The denominator of a: the index [R : R ∩ a⁻¹R] in R of the additive group of the r ∈ R with
ar ∈ R. -/
noncomputable def denomIndex a := (R'.toAddSubgroup.comap (.mulLeft a)).relIndex R'.toAddSubgroup

/-- The R-module spanned by the columns of M. -/
def colLattice := (intVectors ..).map (M.mulVecLin.restrictScalars R')

/-- The R-module of vectors v over A such that Mv has entries in R. -/
def preimageLattice := (intVectors ..).comap (M.mulVecLin.restrictScalars R')

/-- The subgroup of the unitary group U(J) over A of elements lying in GL_n(R) and congruent to
1 modulo g. -/
noncomputable def unitaryLevel (g : Aˣ) J :=
  ((congruenceGL (R' ∙ ↑g) id).subgroupOf (U J)).copy {k | k.val ∈ intGL n R' ∧
  IsIntMatrix R' (g⁻¹ • (k.val.val - 1))} (by simp [congruenceGL, ↓Filling.mem_span_unit_iff]; rfl)

/-- The property of a square matrix T over A that it is hermitian and lies in GL_n(R). -/
def IsUnimodular T := Tᴴ = T ∧ ∃ u ∈ intGL n R', u.val = T

/-- The matrix J is hermitian and invertible. -/
class IsHermUnit (J : Matrix n n A) where (conjTranspose_eq : Jᴴ = J) (isUnit : IsUnit J)

end GRH
