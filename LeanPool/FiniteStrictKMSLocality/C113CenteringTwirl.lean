/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113DiamondCalculus
public import Mathlib.LinearAlgebra.Matrix.Permutation

/-! Concrete finite unitary averaging for the Critic2 centered-defect bound. -/

@[expose] public section

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder BigOperators Matrix.Norms.L2Operator Kronecker
namespace C113.SchattenOne.Centering
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The sign selected by the Boolean coordinate at a basis index. -/
def phase (s : n → Bool) (i : n) : ℂ := if s i then -1 else 1

/-- The involution that flips one Boolean coordinate. -/
def flip (i : n) : (n → Bool) ≃ (n → Bool) where
  toFun s := Function.update s i (!(s i))
  invFun s := Function.update s i (!(s i))
  left_inv s := by ext a; by_cases h : a = i <;> simp [h]
  right_inv s := by ext a; by_cases h : a = i <;> simp [h]

omit [Fintype n] in
@[simp] lemma phase_flip_same (s : n → Bool) (i : n) :
    phase (flip i s) i = -phase s i := by
  simp [phase, flip]; cases s i <;> simp

omit [Fintype n] in
lemma phase_flip_other (s : n → Bool) {i j : n} (h : j ≠ i) :
    phase (flip i s) j = phase s j := by simp [phase, flip, h]

omit [Fintype n] [DecidableEq n] in
@[simp] lemma phase_sq (s : n → Bool) (i : n) : phase s i * phase s i = 1 := by
  unfold phase; cases s i <;> simp

omit [Fintype n] [DecidableEq n] in
@[simp] lemma star_phase (s : n → Bool) (i : n) : star (phase s i) = phase s i := by
  unfold phase; cases s i <;> simp

lemma phase_sum_offdiag {i j : n} (h : i ≠ j) :
    ∑ s : n → Bool, phase s i * phase s j = 0 := by
  have he := Fintype.sum_equiv (flip i)
    (fun s => phase s i * phase s j)
    (fun s => -(phase s i * phase s j)) (by
      intro s
      rw [phase_flip_same, phase_flip_other s h.symm]
      ring)
  rw [Finset.sum_neg_distrib] at he
  linear_combination (1 / 2 : ℂ) * he

/-- The diagonal matrix of the selected signs. -/
def signMatrix (s : n → Bool) : Matrix n n ℂ := Matrix.diagonal (phase s)

/-- A permutation and a choice of signs for every basis coordinate. -/
abbrev twirlIndex (n : Type*) := (Equiv.Perm n) × (n → Bool)

/-- The signed permutation matrix for a twirl index. -/
def twirlMatrix (a : twirlIndex n) : Matrix n n ℂ :=
  a.1⁻¹.permMatrix ℂ * signMatrix a.2

omit [Fintype n] in
lemma signMatrix_star (s : n → Bool) : (signMatrix s)ᴴ = signMatrix s := by
  ext i j; simp [signMatrix, Matrix.conjTranspose_apply, Matrix.diagonal_apply, phase]
  split_ifs <;> simp_all

lemma signMatrix_mul_self (s : n → Bool) : signMatrix s * signMatrix s = 1 := by
  simp [signMatrix, Matrix.diagonal_mul_diagonal, phase_sq]

lemma signMatrix_norm_le (s : n → Bool) : ‖signMatrix s‖ ≤ 1 := by
  rw [signMatrix, Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
  intro i; unfold phase; cases s i <;> simp

lemma twirlMatrix_norm_le (a : twirlIndex n) : ‖twirlMatrix a‖ ≤ 1 := by
  exact (norm_mul_le _ _).trans (by
    have hp := Matrix.permMatrix_l2_opNorm_le (𝕜 := ℂ) a.1⁻¹
    have hs := signMatrix_norm_le a.2
    nlinarith [_root_.norm_nonneg (a.1⁻¹.permMatrix ℂ), _root_.norm_nonneg (signMatrix a.2)])

lemma twirlMatrix_star_norm_le (a : twirlIndex n) : ‖(twirlMatrix a)ᴴ‖ ≤ 1 := by
  simpa only [Matrix.l2_opNorm_conjTranspose] using twirlMatrix_norm_le a

lemma twirlMatrix_mul_star (a : twirlIndex n) : twirlMatrix a * (twirlMatrix a)ᴴ = 1 := by
  rw [twirlMatrix, Matrix.conjTranspose_mul, signMatrix_star,
    Matrix.conjTranspose_permMatrix]
  simp only [inv_inv]
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (signMatrix a.2), signMatrix_mul_self,
    Matrix.one_mul, ← Matrix.permMatrix_mul]
  simp

lemma permMatrix_mul_apply (p : Equiv.Perm n) (A : Matrix n n ℂ) (i j : n) :
    (p.permMatrix ℂ * A) i j = A (p i) j := by
  simp [Equiv.Perm.permMatrix, Matrix.mul_apply, PEquiv.toMatrix_apply]

lemma mul_permMatrix_apply (p : Equiv.Perm n) (A : Matrix n n ℂ) (i j : n) :
    (A * p.permMatrix ℂ) i j = A i (p⁻¹ j) := by
  rw [← Matrix.conjTranspose_conjTranspose (A * p.permMatrix ℂ), Matrix.conjTranspose_mul,
    Matrix.conjTranspose_permMatrix]
  simp [Matrix.conjTranspose_apply, permMatrix_mul_apply]

lemma twirl_conjugate_apply (a : twirlIndex n) (A : Matrix n n ℂ) (i j : n) :
    ((twirlMatrix a)ᴴ * A * twirlMatrix a) i j =
      phase a.2 i * A (a.1 i) (a.1 j) * phase a.2 j := by
  rw [twirlMatrix, Matrix.conjTranspose_mul, signMatrix_star,
    Matrix.conjTranspose_permMatrix]
  simp only [inv_inv]
  have he : (signMatrix a.2 * a.1.permMatrix ℂ * A *
      (a.1⁻¹.permMatrix ℂ * signMatrix a.2)) =
      signMatrix a.2 * (a.1.permMatrix ℂ * A * a.1⁻¹.permMatrix ℂ) * signMatrix a.2 := by
    simp only [Matrix.mul_assoc]
  rw [he]
  simp only [signMatrix, Matrix.diagonal_mul, Matrix.mul_diagonal]
  rw [mul_permMatrix_apply, permMatrix_mul_apply]
  simp

/-- The average of unitary conjugations over all signed permutations. -/
def twirl (A : Matrix n n ℂ) : Matrix n n ℂ :=
  (Fintype.card (twirlIndex n) : ℂ)⁻¹ •
    ∑ a : twirlIndex n, (twirlMatrix a)ᴴ * A * twirlMatrix a

lemma twirl_offdiag (A : Matrix n n ℂ) {i j : n} (h : i ≠ j) : twirl A i j = 0 := by
  simp only [twirl, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    twirl_conjugate_apply, Fintype.sum_prod_type]
  suffices hs : (∑ p : Equiv.Perm n, ∑ s : n → Bool,
      phase s i * A (p i) (p j) * phase s j) = 0 by rw [hs, mul_zero]
  apply Finset.sum_eq_zero
  intro p _
  have he : (∑ s : n → Bool, phase s i * A (p i) (p j) * phase s j) =
      A (p i) (p j) * ∑ s : n → Bool, phase s i * phase s j := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro s _; ring
  rw [he, phase_sum_offdiag h, mul_zero]

lemma twirl_diagonal_eq (A : Matrix n n ℂ) (i j : n) : twirl A i i = twirl A j j := by
  have he := Fintype.sum_equiv (Equiv.mulRight (Equiv.swap i j))
    (fun p : Equiv.Perm n => A (p j) (p j))
    (fun p : Equiv.Perm n => A (p i) (p i)) (by intro p; simp)
  simp only [twirl, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    twirl_conjugate_apply, Fintype.sum_prod_type]
  have hs (p : Equiv.Perm n) (a : n) :
      (∑ s : n → Bool, phase s a * A (p a) (p a) * phase s a) =
      (Fintype.card (n → Bool) : ℂ) * A (p a) (p a) := by
    have ht (s : n → Bool) : phase s a * A (p a) (p a) * phase s a = A (p a) (p a) := by
      calc
        _ = (phase s a * phase s a) * A (p a) (p a) := by ring
        _ = _ := by rw [phase_sq, one_mul]
    simp_rw [ht]; simp
  simp_rw [hs, ← Finset.mul_sum]
  rw [he]

lemma twirl_trace (A : Matrix n n ℂ) : Matrix.trace (twirl A) = Matrix.trace A := by
  have hc : (Fintype.card (twirlIndex n) : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (twirlIndex n) ≠ 0)
  have he (a : twirlIndex n) :
      Matrix.trace ((twirlMatrix a)ᴴ * A * twirlMatrix a) = Matrix.trace A := by
    rw [Matrix.trace_mul_cycle, twirlMatrix_mul_star, Matrix.one_mul]
  simp only [twirl, Matrix.trace_smul, Matrix.trace_sum, he, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, smul_eq_mul]
  field_simp

lemma twirl_scalar [Nonempty n] (A : Matrix n n ℂ) :
    twirl A = (Matrix.trace A / (Fintype.card n : ℂ)) • (1 : Matrix n n ℂ) := by
  classical
  let i : n := Classical.arbitrary n
  have hd : (Fintype.card n : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card n ≠ 0)
  have ht : Matrix.trace (twirl A) = (Fintype.card n : ℂ) * twirl A i i := by
    simp only [Matrix.trace, Matrix.diag]
    simp_rw [twirl_diagonal_eq A _ i]
    simp
  rw [twirl_trace] at ht
  have hi : twirl A i i = Matrix.trace A / (Fintype.card n : ℂ) := by
    rw [ht]; field_simp
  ext a b
  by_cases hab : a = b
  · subst b; simpa using (twirl_diagonal_eq A a i).trans hi
  · simp [twirl_offdiag A hab, hab]

end C113.SchattenOne.Centering
