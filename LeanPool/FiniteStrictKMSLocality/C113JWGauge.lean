/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113JWExponential
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! The diagonal gauge relating thermal conjugation and a Jacobi exponential. -/

@[expose] public section

open scoped BigOperators Matrix Matrix.Norms.Operator
open NormedSpace

noncomputable section

namespace C113
namespace JW

/-- The zero-based phase profile of Appendix A.2. -/
def phase {ι : ℕ} (i : Fin ι) : ℂ := Complex.I ^ i.val

theorem phase_ne_zero {ι : ℕ} (i : Fin ι) : phase i ≠ 0 :=
  pow_ne_zero _ Complex.I_ne_zero

theorem phase_succ {m : ℕ} (r : Fin m) : phase r.succ = phase r.castSucc * Complex.I :=
  pow_succ _ _

private def phaseUnit (m : ℕ) : (Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)ˣ where
  val := Matrix.diagonal phase
  inv := Matrix.diagonal fun i => (phase i)⁻¹
  val_inv := by simp [phase_ne_zero]
  inv_val := by simp [phase_ne_zero]

private theorem gaugeSingle {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d e : ι → ℂ) (a b : ι) (z : ℂ) :
    Matrix.diagonal d * Matrix.single a b z * Matrix.diagonal e =
      Matrix.single a b (d a * z * e b) := by
  ext i j
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.single_apply]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    rfl
  · simp

private theorem inverseI : Complex.I⁻¹ = -Complex.I := by
  apply inv_eq_of_mul_eq_one_left
  rw [neg_mul, Complex.I_mul_I, neg_neg]

private theorem down_phase_scalar {m : ℕ} (r : Fin m) (z : ℂ) :
    phase r.succ * z * (phase r.castSucc)⁻¹ = Complex.I * z := by
  rw [phase_succ]
  have h := phase_ne_zero r.castSucc
  field_simp

private theorem up_phase_scalar {m : ℕ} (r : Fin m) (z : ℂ) :
    phase r.castSucc * z * (phase r.succ)⁻¹ = -(Complex.I * z) := by
  rw [phase_succ, mul_inv_rev, inverseI]
  have h := phase_ne_zero r.castSucc
  field_simp

/-- Entrywise complexification of a real matrix as a ring map. -/
def complexify {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Matrix ι ι ℝ →+* Matrix ι ι ℂ :=
  Complex.ofRealHom.mapMatrix

private theorem complexify_exp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) :
    complexify (exp A) = exp (complexify A) := by
  exact NormedSpace.map_exp (complexify (ι := ι))
    (continuous_matrix fun i j => Complex.continuous_ofReal.comp
      ((continuous_apply j).comp (continuous_apply i))) A

theorem skewJacobi_eq_diagonal_gauge {m : ℕ} (γ : Fin m → ℝ) (β : ℝ) :
    skewJacobi γ β =
      Matrix.diagonal phase * complexify (jacobi γ β) *
        Matrix.diagonal (fun i => (phase i)⁻¹) := by
  rw [jacobi, map_sum, Matrix.mul_sum, Matrix.sum_mul, skewJacobi]
  apply Finset.sum_congr rfl
  intro r hr
  rw [map_add]
  change _ = Matrix.diagonal phase *
    ((Matrix.single r.succ r.castSucc (β * γ r)).map Complex.ofRealHom +
      (Matrix.single r.castSucc r.succ (β * γ r)).map Complex.ofRealHom) *
    Matrix.diagonal (fun i => (phase i)⁻¹)
  simp only [Matrix.map_single, Complex.ofRealHom_eq_coe, Complex.ofReal_mul,
    Matrix.mul_add, Matrix.add_mul, gaugeSingle, down_phase_scalar,
    up_phase_scalar, Matrix.single_neg, sub_eq_add_neg]
  rw [mul_assoc Complex.I]

/-- Exact diagonal gauge in A.2, with the exponential of the real Jacobi matrix. -/
theorem gibbs_coefficient_eq_diagonal_gauge {m : ℕ} (γ : Fin m → ℝ) (β : ℝ) :
    exp (skewJacobi γ β) =
      Matrix.diagonal phase * (exp (jacobi γ β)).map Complex.ofReal *
        Matrix.diagonal (fun i => (phase i)⁻¹) := by
  rw [skewJacobi_eq_diagonal_gauge]
  change exp ((phaseUnit m : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) *
    complexify (jacobi γ β) * ((phaseUnit m)⁻¹ : (Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)ˣ)) =
      (phaseUnit m : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) * complexify (exp (jacobi γ β)) *
        ((phaseUnit m)⁻¹ : (Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)ˣ)
  rw [Matrix.exp_units_conj, complexify_exp]

theorem gibbs_coefficient_entry {m : ℕ} (γ : Fin m → ℝ) (β : ℝ) (i j : Fin (m + 1)) :
    exp (skewJacobi γ β) i j =
      phase i * (exp (jacobi γ β) i j : ℂ) * (phase j)⁻¹ := by
  rw [gibbs_coefficient_eq_diagonal_gauge, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rfl

/-- The ordered minors differ by nonzero row and column phases, as in Appendix A. -/
theorem gibbs_coefficient_minor {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ : Fin m → ℝ) (β : ℝ) (I J : ι → Fin (m + 1)) :
    ((exp (skewJacobi γ β)).submatrix I J).det =
      (∏ i, phase (I i)) * (((exp (jacobi γ β)).submatrix I J).det : ℂ) *
        (∏ j, (phase (J j))⁻¹) := by
  have h :
      (exp (skewJacobi γ β)).submatrix I J =
        Matrix.diagonal (fun i => phase (I i)) *
          ((exp (jacobi γ β)).submatrix I J).map Complex.ofReal *
          Matrix.diagonal (fun j => (phase (J j))⁻¹) := by
    ext i j
    rw [Matrix.submatrix_apply, gibbs_coefficient_entry, Matrix.mul_diagonal,
      Matrix.diagonal_mul, Matrix.map_apply, Matrix.submatrix_apply]
  rw [h, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
  have hdet : (((exp (jacobi γ β)).submatrix I J).map Complex.ofReal).det =
      (((exp (jacobi γ β)).submatrix I J).det : ℂ) :=
    (Complex.ofRealHom.map_det _).symm
  rw [hdet]

theorem gibbs_coefficient_minor_ne_zero {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ : Fin m → ℝ) (β : ℝ) (I J : ι → Fin (m + 1))
    (h : ((exp (jacobi γ β)).submatrix I J).det ≠ 0) :
    ((exp (skewJacobi γ β)).submatrix I J).det ≠ 0 := by
  rw [gibbs_coefficient_minor]
  exact mul_ne_zero (mul_ne_zero
    (Finset.prod_ne_zero_iff.mpr fun i _ => phase_ne_zero (I i))
    (Complex.ofReal_ne_zero.mpr h))
    (Finset.prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (phase_ne_zero (J i)))

theorem jacobi_transpose {m : ℕ} (γ : Fin m → ℝ) (β : ℝ) :
    (jacobi γ β)ᵀ = jacobi γ β := by
  change Matrix.transposeAddEquiv _ _ _ (jacobi γ β) = _
  unfold jacobi
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro r hr
  let z := β * γ r
  change (Matrix.single r.succ r.castSucc z + Matrix.single r.castSucc r.succ z)ᵀ =
    Matrix.single r.succ r.castSucc z + Matrix.single r.castSucc r.succ z
  rw [Matrix.transpose_add, Matrix.transpose_single, Matrix.transpose_single]
  exact add_comm _ _

theorem jacobi_entry_zero {m : ℕ} (γ : Fin m → ℝ) (β : ℝ) {i j : Fin (m + 1)}
    (h : ¬ (i.val + 1 = j.val ∨ j.val + 1 = i.val)) :
    jacobi γ β i j = 0 := by
  unfold jacobi
  rw [Matrix.sum_apply]
  apply Finset.sum_eq_zero
  intro r hr
  rw [Matrix.add_apply, Matrix.single_apply, Matrix.single_apply,
    ite_eq_right, ite_eq_right, add_zero]
  · rintro ⟨rfl, rfl⟩
    exact h (Or.inl rfl)
  · rintro ⟨rfl, rfl⟩
    exact h (Or.inr rfl)

theorem jacobi_down_entry {m : ℕ} (γ : Fin m → ℝ) (β : ℝ) (r : Fin m) :
    jacobi γ β r.succ r.castSucc = β * γ r := by
  unfold jacobi
  rw [Matrix.sum_apply, Finset.sum_eq_single r]
  · rw [Matrix.add_apply, Matrix.single_apply_same, Matrix.single_apply, ite_eq_right, add_zero]
    rintro ⟨h, _⟩
    exact Nat.ne_of_lt (Nat.lt_succ_self r.val) (congrArg Fin.val h)
  · intro t ht htr
    rw [Matrix.add_apply, Matrix.single_apply, Matrix.single_apply, ite_eq_right,
      ite_eq_right, add_zero]
    · rintro ⟨h₁, h₂⟩
      have h₁' := congrArg Fin.val h₁
      have h₂' := congrArg Fin.val h₂
      simp only [Fin.val_castSucc, Fin.val_succ] at h₁' h₂'
      omega
    · rintro ⟨h, _⟩
      exact htr (Fin.succ_injective _ h)
  · simp

theorem jacobi_entry_pos {m : ℕ} (γ : Fin m → ℝ) (β : ℝ)
    (hγ : ∀ r, 0 < γ r) (hβ : 0 < β) {i j : Fin (m + 1)}
    (h : i.val + 1 = j.val ∨ j.val + 1 = i.val) :
    0 < jacobi γ β i j := by
  have down (i j : Fin (m + 1)) (hij : j.val + 1 = i.val) :
      0 < jacobi γ β i j := by
    let r : Fin m := ⟨j.val, by omega⟩
    have hi : i = r.succ := Fin.ext hij.symm
    have hj : j = r.castSucc := Fin.ext rfl
    rw [hi, hj, jacobi_down_entry]
    exact mul_pos hβ (hγ r)
  rcases h with h | h
  · rw [← jacobi_transpose γ β]
    exact down j i h
  · exact down i j h

end JW
end C113
