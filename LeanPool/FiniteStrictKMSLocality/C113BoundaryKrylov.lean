/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.Polynomial.DegreeLT

/-! The boundary Krylov basis of a tridiagonal path. -/

@[expose] public section

open Matrix Polynomial
open scoped BigOperators

namespace C113

variable {F : Type*} [Field F] {m : ℕ}

/-- The `r`th Krylov vector of the left boundary vector of a chain. -/
def boundaryKrylov (A : Matrix (Fin (m + 1)) (Fin (m + 1)) F) (r : ℕ) :
    Fin (m + 1) → F :=
  A ^ r *ᵥ Pi.single 0 1

private theorem boundaryKrylov_succ (A : Matrix (Fin (m + 1)) (Fin (m + 1)) F) (r : ℕ) :
    boundaryKrylov A (r + 1) = A *ᵥ boundaryKrylov A r := by
  rw [boundaryKrylov, pow_succ', ← Matrix.mulVec_mulVec]
  rfl

/-- An upper-Hessenberg matrix can move a left boundary vector at most one site per step. -/
theorem boundaryKrylov_eq_zero {A : Matrix (Fin (m + 1)) (Fin (m + 1)) F}
    (hband : ∀ i j, j.val + 1 < i.val → A i j = 0) (r : ℕ) (i : Fin (m + 1))
    (hi : r < i.val) : boundaryKrylov A r i = 0 := by
  induction r generalizing i with
  | zero =>
      have hne : i ≠ 0 := by
        intro heq
        subst i
        simp at hi
      simp [boundaryKrylov, hne]
  | succ r ih =>
      rw [boundaryKrylov_succ]
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : r < j.val
      · rw [ih j hj, mul_zero]
      · rw [hband i j (by omega), zero_mul]

/-- At the rightmost site it reaches, the Krylov vector has the product of the traversed bonds. -/
theorem boundaryKrylov_edge {A : Matrix (Fin (m + 1)) (Fin (m + 1)) F}
    (hband : ∀ i j, j.val + 1 < i.val → A i j = 0) (j : Fin m) :
    boundaryKrylov A (j.val + 1) j.succ =
      A j.succ j.castSucc * boundaryKrylov A j.val j.castSucc := by
  rw [boundaryKrylov_succ]
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_single_of_mem j.castSucc (Finset.mem_univ _) fun i _ hne => ?_
  have hivi : i.val ≠ j.val := fun heq => hne (Fin.ext heq)
  by_cases hi : j.val < i.val
  · rw [boundaryKrylov_eq_zero hband _ _ hi, mul_zero]
  · have hh : i.val + 1 < j.succ.val := by simp only [Fin.val_succ]; omega
    rw [hband _ _ hh, zero_mul]

/-- Nonzero successive bonds make all of the rightmost Krylov coefficients nonzero. -/
theorem boundaryKrylov_diag_ne_zero {A : Matrix (Fin (m + 1)) (Fin (m + 1)) F}
    (hband : ∀ i j, j.val + 1 < i.val → A i j = 0)
    (hedge : ∀ i : Fin m, A i.succ i.castSucc ≠ 0) (i : Fin (m + 1)) :
    boundaryKrylov A i.val i ≠ 0 := by
  induction i using Fin.induction with
  | zero => simp [boundaryKrylov]
  | succ j ih =>
      rw [Fin.val_succ, boundaryKrylov_edge hband]
      exact mul_ne_zero (hedge j) ih

/-- The first `q` boundary powers are exactly a spanning family for the first `q` coordinates. -/
theorem exists_boundaryKrylov_coefficients
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) F}
    (hband : ∀ i j, j.val + 1 < i.val → A i j = 0)
    (hedge : ∀ i : Fin m, A i.succ i.castSucc ≠ 0)
    {q : ℕ} (hq : q ≤ m + 1) (x : Fin (m + 1) → F) :
    (∀ i, q ≤ i.val → x i = 0) ↔
      ∃ c : Fin q → F, x = ∑ j : Fin q, c j • boundaryKrylov A j.val := by
  classical
  constructor
  · intro hx
    let K : Matrix (Fin q) (Fin q) F :=
      Matrix.of fun i j => boundaryKrylov A j.val (i.castLE hq)
    have hK : K.IsUpperTriangular := by
      intro i j hij
      exact boundaryKrylov_eq_zero hband _ _ hij
    have hdet : IsUnit K.det := isUnit_iff_ne_zero.mpr <|
      hK.det_ne_zero_iff.mpr fun i => boundaryKrylov_diag_ne_zero hband hedge (i.castLE hq)
    let y : Fin q → F := fun i => x (i.castLE hq)
    let c : Fin q → F := K⁻¹ *ᵥ y
    have hc : K *ᵥ c = y := by
      rw [show c = K⁻¹ *ᵥ y from rfl, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv K hdet,
        Matrix.one_mulVec]
    refine ⟨c, funext fun i => ?_⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hi : i.val < q
    · let t : Fin q := ⟨i.val, hi⟩
      have he : t.castLE hq = i := Fin.ext rfl
      have hh := congrFun hc t
      simp only [y, Matrix.mulVec, dotProduct, K, Matrix.of_apply, he] at hh
      simpa only [mul_comm] using hh.symm
    · have hz : q ≤ i.val := Nat.le_of_not_gt hi
      rw [hx i hz]
      symm
      exact Finset.sum_eq_zero fun j _ => by
        rw [boundaryKrylov_eq_zero hband _ _ (j.isLt.trans_le hz), mul_zero]
  · rintro ⟨c, rfl⟩ i hi
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_eq_zero fun j _ => by
      rw [boundaryKrylov_eq_zero hband _ _ (j.isLt.trans_le hi), mul_zero]

/-- Apply a bounded-degree polynomial of the Jacobi matrix to the boundary vector. -/
def boundaryPolynomial (A : Matrix (Fin (m + 1)) (Fin (m + 1)) F)
    {q : ℕ} (p : Polynomial F) : Fin (m + 1) → F :=
  ∑ r : Fin q, p.coeff r.val • boundaryKrylov A r.val

/-- Boundary-supported vectors have precisely the polynomial representation in Appendix B.1. -/
theorem exists_boundaryPolynomial
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) F}
    (hband : ∀ i j, j.val + 1 < i.val → A i j = 0)
    (hedge : ∀ i : Fin m, A i.succ i.castSucc ≠ 0)
    {q : ℕ} (hq : q ≤ m + 1) (x : Fin (m + 1) → F) :
    (∀ i, q ≤ i.val → x i = 0) ↔
      ∃ p : Polynomial F, p ∈ degreeLT F q ∧ x = boundaryPolynomial (q := q) A p := by
  rw [exists_boundaryKrylov_coefficients hband hedge hq]
  constructor
  · rintro ⟨c, hc⟩
    let p := (degreeLTEquiv F q).symm c
    have hp (i : Fin q) : (p : Polynomial F).coeff i.val = c i :=
      congrFun ((degreeLTEquiv F q).apply_symm_apply c) i
    refine ⟨p, p.property, ?_⟩
    simpa only [boundaryPolynomial, hp] using hc
  · rintro ⟨p, _, hp⟩
    exact ⟨fun i => p.coeff i.val, hp⟩

/-- In a diagonalizing coordinate, a bounded boundary polynomial evaluates at that frequency. -/
theorem boundaryPolynomial_modal (A : Matrix (Fin (m + 1)) (Fin (m + 1)) F)
    (φ : (Fin (m + 1) → F) →ₗ[F] F) (frequency : F)
    (hφ : ∀ v, φ (A *ᵥ v) = frequency * φ v)
    {q : ℕ} {p : Polynomial F} (hp : p ∈ degreeLT F q) :
    φ (boundaryPolynomial (q := q) A p) = p.eval frequency * φ (Pi.single 0 1) := by
  have hpower (r : ℕ) : φ (boundaryKrylov A r) = frequency ^ r * φ (Pi.single 0 1) := by
    induction r with
    | zero => simp only [boundaryKrylov, pow_zero, one_mulVec, one_mul]
    | succ r hr => rw [boundaryKrylov_succ, hφ, hr, pow_succ', mul_assoc]
  simp only [boundaryPolynomial, map_sum, map_smul, hpower, smul_eq_mul, ← mul_assoc]
  rw [← Finset.sum_mul, Polynomial.eval_eq_sum_degreeLTEquiv hp frequency]
  rfl

end C113
