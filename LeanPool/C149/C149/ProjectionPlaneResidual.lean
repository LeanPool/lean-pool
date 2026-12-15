/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.ProjectionPlaneBasis

/-! A low-only diagonalization of the actual residual compression. The active
columns are fixed pointwise, including repeated eigenvalues. -/

@[expose] public section

noncomputable section
open Matrix

namespace C149.ProjectionPlaneResidual

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem active_column (L : Matrix n n ℂ) (r c : n → ℝ)
    (hinter : L * diagonal (fun i => (r i : ℂ)) =
      diagonal (fun i => (r i : ℂ)) * diagonal (fun i => (c i : ℂ)))
    (i j : n) (hj : r j ≠ 0) : L i j = if i = j then (c j : ℂ) else 0 := by
  have h := congrArg (fun A : Matrix n n ℂ => A i j) hinter
  have hr : (r j : ℂ) ≠ 0 := by exact_mod_cast hj
  by_cases hij : i = j
  · subst j
    simp only [mul_diagonal, diagonal_apply_eq, ↓reduceIte] at h ⊢
    apply (mul_right_cancel₀ hr)
    simpa only [mul_comm] using h
  · have hzero : L i j * (r j : ℂ) = 0 := by
      simpa only [mul_diagonal, diagonal_apply_ne _ hij, zero_mul] using h
    rw [ite_eq_right hij]
    exact (mul_eq_zero.mp hzero).resolve_right hr

omit [Fintype n] in
/-- All coupled coordinates and the residual compression separate in the actual
low matrix. This follows from its column equations and Hermitian symmetry. -/
theorem active_split (L : Matrix n n ℂ) (r c : n → ℝ) (hL : L.IsHermitian)
    (hcol : ∀ i j, r j ≠ 0 → L i j = if i = j then (c j : ℂ) else 0) :
    let e := Equiv.sumCompl (fun i => r i ≠ 0)
    L.submatrix e e =
      fromBlocks (diagonal (fun i : {i // r i ≠ 0} => (c i : ℂ))) 0 0
        (L.submatrix (fun i : {i // ¬r i ≠ 0} => i.val) Subtype.val) := by
  classical
  dsimp only
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · by_cases hij : i = j
    · subst j
      simpa only [Matrix.submatrix_apply, Equiv.sumCompl_apply_inl,
        Matrix.fromBlocks_apply₁₁, diagonal_apply_eq, ↓reduceIte] using hcol i i i.property
    · have hij' : (i : n) ≠ (j : n) := fun h => hij (Subtype.ext h)
      simpa only [Matrix.submatrix_apply, Equiv.sumCompl_apply_inl,
        Matrix.fromBlocks_apply₁₁, diagonal_apply_ne _ hij, ite_eq_right hij']
        using hcol i j j.property
  · have hij : (j : n) ≠ (i : n) := fun h => j.property (h.symm ▸ i.property)
    have hz : L j i = 0 := by simpa [hij] using hcol j i i.property
    simp [Matrix.submatrix_apply, Matrix.fromBlocks, ← hL.apply i j, hz]
  · have hij : (i : n) ≠ (j : n) := fun h => i.property (h.symm ▸ j.property)
    simpa [Matrix.submatrix_apply, Matrix.fromBlocks, hij] using hcol i j j.property
  · rfl

/-- The residual matrix is obtained by compression of the actual low block;
idempotence is derived from the actual low projection equation. -/
theorem residual_isHermitian_idempotent
    (L : Matrix n n ℂ) (r c : n → ℝ) (hL : L.IsHermitian)
    (hproj : L * L + diagonal (fun i => (r i : ℂ) ^ 2) = L)
    (hcol : ∀ i j, r j ≠ 0 → L i j = if i = j then (c j : ℂ) else 0) :
    let Z := {i // ¬ r i ≠ 0}
    let T : Matrix Z Z ℂ := L.submatrix Subtype.val Subtype.val
    T.IsHermitian ∧ T * T = T := by
  classical
  dsimp only
  refine ⟨hL.submatrix _, ?_⟩
  let e := Equiv.sumCompl (fun i => r i ≠ 0)
  have hs := active_split L r c hL hcol
  change L.submatrix e e = _ at hs
  have hrzero (i : {i // ¬r i ≠ 0}) : r i = 0 := not_ne_iff.mp i.property
  have hp := congrArg (fun A : Matrix n n ℂ => A.submatrix e e) hproj
  change (L * L).submatrix e e + (diagonal (fun i => (r i : ℂ) ^ 2)).submatrix e e =
    L.submatrix e e at hp
  rw [← Matrix.submatrix_mul_equiv L L e e e, hs] at hp
  let Z := {i // ¬r i ≠ 0}
  let T : Matrix Z Z ℂ := L.submatrix Subtype.val Subtype.val
  have hd : Matrix.toBlocks₂₂ ((diagonal (fun i => (r i : ℂ) ^ 2)).submatrix e e) =
      (0 : Matrix Z Z ℂ) := by
    ext i j
    change (diagonal (fun i => (r i : ℂ) ^ 2)) (e (Sum.inr i)) (e (Sum.inr j)) = 0
    simp only [e, Equiv.sumCompl_apply_inr]
    by_cases hij : i = j
    · subst j
      simp only [diagonal_apply_eq, hrzero, Complex.ofReal_zero, zero_pow (by decide : 2 ≠ 0)]
    · have hij' : (i : n) ≠ (j : n) := fun h => hij (Subtype.ext h)
      exact diagonal_apply_ne _ hij'
  have h22 := congrArg Matrix.toBlocks₂₂ hp
  rw [fromBlocks_multiply] at h22
  change ((0 : Matrix Z {i // r i ≠ 0} ℂ) * (0 : Matrix {i // r i ≠ 0} Z ℂ) + T * T) +
    Matrix.toBlocks₂₂ ((diagonal (fun i => (r i : ℂ) ^ 2)).submatrix e e) = T at h22
  simpa only [hd, Matrix.zero_mul, zero_add, add_zero] using h22

/-- Every eigenvalue of the genuine residual compression is an endpoint. -/
theorem idempotent_eigenvalues {m : Type*} [Fintype m] [DecidableEq m]
    (T : Matrix m m ℂ) (hT : T.IsHermitian) (hid : T * T = T) (i : m) :
    hT.eigenvalues i = 0 ∨ hT.eigenvalues i = 1 := by
  let R : Matrix m m ℂ := hT.eigenvectorUnitary
  let D : Matrix m m ℂ := diagonal (fun i => (hT.eigenvalues i : ℂ))
  have hD : Rᴴ * T * R = D := by
    simpa only [R, D, Function.comp_def, RCLike.ofReal_eq_complex_ofReal,
      Unitary.conjStarAlgAut_star_apply, star_eq_conjTranspose] using
      hT.conjStarAlgAut_star_eigenvectorUnitary
  have hRR : R * Rᴴ = 1 := Unitary.coe_mul_star_self hT.eigenvectorUnitary
  have hDD : D * D = D := by
    rw [← hD]
    calc
      Rᴴ * T * R * (Rᴴ * T * R) = Rᴴ * (T * (R * Rᴴ) * T) * R := by
        noncomm_ring
      _ = Rᴴ * T * R := by rw [hRR, mul_one, hid]
  have hz := congrArg (fun A : Matrix m m ℂ => (A i i).re) hDD
  have hs : (hT.eigenvalues i) ^ 2 = hT.eigenvalues i := by
    simpa [D, diagonal_mul_diagonal, pow_two] using hz
  exact (mul_eq_zero.mp (show hT.eigenvalues i * (hT.eigenvalues i - 1) = 0 by nlinarith)).imp
    id (fun h => by linarith)

omit [Fintype n] [DecidableEq n] in
/-- Equality can be checked after reindexing by any equivalence. -/
theorem eq_of_submatrix_equiv {m : Type*} (e : m ≃ n)
    {A B : Matrix n n ℂ} (h : A.submatrix e e = B.submatrix e e) : A = B := by
  ext i j
  simpa only [Matrix.submatrix_apply, Equiv.apply_symm_apply] using
    congrArg (fun M : Matrix m m ℂ => M (e.symm i) (e.symm j)) h

/-- The residual spectral rotation fixes the active coordinates pointwise and
preserves the actual cross block. Singleton low eigenvalues are proved 0/1. -/
theorem exists_low_only_rotation
    (L : Matrix n n ℂ) (r c : n → ℝ) (hL : L.IsHermitian)
    (hproj : L * L + diagonal (fun i => (r i : ℂ) ^ 2) = L)
    (hcol : ∀ i j, r j ≠ 0 → L i j = if i = j then (c j : ℂ) else 0) :
    ∃ (Q : Matrix.unitaryGroup n ℂ) (l : n → ℝ),
      (Q : Matrix n n ℂ)ᴴ * L * Q = diagonal (fun i => (l i : ℂ)) ∧
      diagonal (fun i => (r i : ℂ)) * Q = diagonal (fun i => (r i : ℂ)) ∧
      (∀ i, r i ≠ 0 → l i = c i) ∧
      (∀ i, r i = 0 → l i = 0 ∨ l i = 1) := by
  classical
  let A := {i // r i ≠ 0}
  let Z := {i // ¬r i ≠ 0}
  let e : A ⊕ Z ≃ n := Equiv.sumCompl (fun i => r i ≠ 0)
  let T : Matrix Z Z ℂ := L.submatrix Subtype.val Subtype.val
  obtain ⟨hT, hTid⟩ := residual_isHermitian_idempotent L r c hL hproj hcol
  change T.IsHermitian at hT
  change T * T = T at hTid
  let R : Matrix.unitaryGroup Z ℂ := hT.eigenvectorUnitary
  let Q0 : Matrix (A ⊕ Z) (A ⊕ Z) ℂ := fromBlocks 1 0 0 R
  have hQ0 : Q0 ∈ Matrix.unitaryGroup (A ⊕ Z) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    simp only [Q0, star_eq_conjTranspose, fromBlocks_conjTranspose,
      conjTranspose_one, conjTranspose_zero, fromBlocks_multiply,
      one_mul]
    rw [← Matrix.star_eq_conjTranspose, Unitary.coe_star_mul_self]
    simpa only [Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one,
      add_zero, zero_add] using Matrix.fromBlocks_one (l := A) (m := Z) (α := ℂ)
  let Q : Matrix.unitaryGroup n ℂ :=
    ⟨Q0.submatrix e.symm e.symm, Matrix.submatrix_equiv_mem_unitary.mpr hQ0⟩
  let l0 : A ⊕ Z → ℝ := Sum.elim (fun i => c i) hT.eigenvalues
  let l : n → ℝ := l0 ∘ e.symm
  have hQ : (Q : Matrix n n ℂ).submatrix e e = Q0 := by
    ext i j
    simp [Q, Matrix.submatrix_apply]
  have hsplit := active_split L r c hL hcol
  change L.submatrix e e = fromBlocks (diagonal (fun i : A => (c i : ℂ))) 0 0 T at hsplit
  have hdiag : (diagonal (fun i => (l i : ℂ))).submatrix e e =
      fromBlocks (diagonal (fun i : A => (c i : ℂ))) 0 0
        (diagonal (fun i : Z => (hT.eigenvalues i : ℂ))) := by
    rw [Matrix.submatrix_diagonal_equiv, Matrix.fromBlocks_diagonal]
    congr 1
    funext i
    simp only [Function.comp_apply, l, Equiv.symm_apply_apply, l0]
    cases i <;> rfl
  have hspec : (R : Matrix Z Z ℂ)ᴴ * T * R =
      diagonal (fun i => (hT.eigenvalues i : ℂ)) := by
    simpa only [R, Unitary.conjStarAlgAut_star_apply, star_eq_conjTranspose,
      Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using
      hT.conjStarAlgAut_star_eigenvectorUnitary
  refine ⟨Q, l, ?_, ?_, ?_, ?_⟩
  · apply eq_of_submatrix_equiv e
    rw [← Matrix.submatrix_mul_equiv ((Q : Matrix n n ℂ)ᴴ * L) (Q : Matrix n n ℂ) e e e,
      ← Matrix.submatrix_mul_equiv (Q : Matrix n n ℂ)ᴴ L e e e,
      ← Matrix.conjTranspose_submatrix, hQ, hsplit, hdiag]
    simpa [Q0, fromBlocks_conjTranspose, fromBlocks_multiply] using
      congrArg (fun X : Matrix Z Z ℂ =>
        fromBlocks (diagonal (fun i : A => (c i : ℂ))) 0 0 X) hspec
  · have hrzero (i : Z) : r i = 0 := not_ne_iff.mp i.property
    have hrsplit : (diagonal (fun i => (r i : ℂ))).submatrix e e =
        fromBlocks (diagonal (fun i : A => (r i : ℂ))) 0 0 (0 : Matrix Z Z ℂ) := by
      have hz : (0 : Matrix Z Z ℂ) = diagonal (fun _ => (0 : ℂ)) := by simp
      rw [hz, Matrix.fromBlocks_diagonal, Matrix.submatrix_diagonal_equiv]
      congr 1
      funext i
      rcases i with i | i
      · rfl
      · change (r i : ℂ) = 0
        exact_mod_cast hrzero i
    apply eq_of_submatrix_equiv e
    rw [← Matrix.submatrix_mul_equiv (diagonal (fun i => (r i : ℂ)))
      (Q : Matrix n n ℂ) e e e, hQ, hrsplit]
    simp [Q0, fromBlocks_multiply]
  · intro i hi
    change l0 (e.symm i) = c i
    rw [show e.symm i = Sum.inl ⟨i, hi⟩ from
      Equiv.sumCompl_symm_apply_of_pos (p := fun i : n => r i ≠ 0) hi]
    rfl
  · intro i hi
    have hn : ¬ r i ≠ 0 := by simp only [hi, ne_eq, not_true_eq_false, not_false_eq_true]
    change l0 (e.symm i) = 0 ∨ l0 (e.symm i) = 1
    rw [show e.symm i = Sum.inr ⟨i, hn⟩ from
      Equiv.sumCompl_symm_apply_of_neg (p := fun i : n => r i ≠ 0) hn]
    exact idempotent_eigenvalues T hT hTid (⟨i, hn⟩ : Z)


end C149.ProjectionPlaneResidual
