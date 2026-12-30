/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.GroupTheory.Perm.Fin

/-!
# Lieb's block permanent inequality and permanent algebra

This file develops elementary algebraic properties of `Matrix.permanent` and proves Lieb's
permanental inequality (Lieb 1966, Theorem 1) together with its immediate consequences:

* `permanent_submatrix_equiv`, `permanent_updateCol_add`, `permanent_updateRow_add`, and Laplace
  expansion (`permanent_eq_sum_minor`, `permanent_eq_sum_minor_col`).
* `permanent_eq_sum_symm_sq`: symmetric-tensor sum-of-squares formula for the permanent of a Gram
  matrix `A i j = ∑ r, u i r * star (u j r)`.
* `permanent_im_eq_zero_of_posSemidef`, `permanent_nonneg_of_posSemidef`: real nonnegativity of the
  permanent of a complex positive semidefinite matrix.
* `permanent_add_posSemidef_ge`, `permanent_add_ge_add_of_posSemidef`, `permanent_mono_of_le`:
  Loewner monotonicity of the permanent on positive semidefinite matrices.
* `permanent_sum_block_le`, `permanent_block_le`, `permanent_fin_add_block_le`: Lieb's block
  permanent inequality `per(B) * per(D) ≤ per(A)` for complex positive semidefinite block matrices.
* `prod_diag_le_permanent_of_posSemidef`, `one_le_permanent_of_corr`: Marcus–Newman diagonal
  bound `∏ i, (A i i).re ≤ A.permanent.re` and `1 ≤ A.permanent.re` for correlation matrices.
-/

public section

open Matrix Equiv Finset
open scoped ComplexOrder

namespace Lieb

/-! ### Permanent algebra and Laplace expansion -/

section PermanentAlgebra

variable {R : Type*} [CommSemiring R]

/-- Reindexing rows and columns by the same equivalence preserves the permanent. -/
theorem permanent_submatrix_equiv {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (M : Matrix β β R) :
    (M.submatrix e e).permanent = M.permanent := by
  unfold Matrix.permanent
  refine Fintype.sum_equiv (Equiv.permCongr e) _ _ fun σ => ?_
  refine Fintype.prod_equiv e _ _ fun i => ?_
  simp only [Matrix.submatrix_apply, Equiv.permCongr_apply, Equiv.symm_apply_apply]

/-- Updating a column with a sum splits the permanent additively. -/
theorem permanent_updateCol_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι R) (j : ι) (u v : ι → R) :
    (M.updateCol j (u + v)).permanent =
      (M.updateCol j u).permanent + (M.updateCol j v).permanent := by
  simp only [Matrix.permanent, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  have h1 : ∀ i ∈ Finset.univ.erase j,
      M.updateCol j (u + v) (σ i) i = M.updateCol j u (σ i) i := fun i hi => by
    simp [Matrix.updateCol_ne (Finset.ne_of_mem_erase hi)]
  have h2 : ∀ i ∈ Finset.univ.erase j,
      M.updateCol j (u + v) (σ i) i = M.updateCol j v (σ i) i := fun i hi => by
    simp [Matrix.updateCol_ne (Finset.ne_of_mem_erase hi)]
  rw [Finset.prod_congr rfl h1, ← Finset.prod_congr rfl h1, Finset.prod_congr rfl h2]
  simp only [Matrix.updateCol_self, Pi.add_apply, add_mul]

/-- Updating a row with a sum splits the permanent additively. -/
theorem permanent_updateRow_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι R) (i : ι) (u v : ι → R) :
    (M.updateRow i (u + v)).permanent =
      (M.updateRow i u).permanent + (M.updateRow i v).permanent := by
  rw [← Matrix.permanent_transpose, ← Matrix.updateCol_transpose, permanent_updateCol_add]
  simp only [Matrix.updateCol_transpose, Matrix.permanent_transpose]

/-- Laplace expansion of the permanent along column `0`. -/
theorem permanent_succ_column_zero {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    A.permanent = ∑ i : Fin (n + 1), A i 0 * (A.submatrix i.succAbove Fin.succ).permanent := by
  rw [Matrix.permanent, Finset.univ_perm_fin_succ, ← Finset.univ_product_univ]
  simp only [Finset.sum_map, Equiv.toEmbedding_apply, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ => Fin.cases ?_ (fun i => ?_) i
  · simp only [Fin.prod_univ_succ, Matrix.permanent, Finset.mul_sum,
      Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_succ,
      Fin.succAbove_zero, Matrix.submatrix_apply, Equiv.swap_self, Equiv.coe_refl, id_eq]
  · rw [← Matrix.permanent_permute_cols (Fin.cycleRange i)
        (A.submatrix (Fin.succ i).succAbove Fin.succ)]
    simp only [Matrix.permanent, Finset.mul_sum, Fin.prod_univ_succ,
      Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_succ,
      Matrix.submatrix_apply, id_eq]
    refine Finset.sum_congr rfl fun σ _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [Fin.succAbove_cycleRange]

/-- Laplace expansion of the permanent along row `0`. -/
theorem permanent_succ_row_zero {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    A.permanent = ∑ j : Fin (n + 1), A 0 j * (A.submatrix Fin.succ j.succAbove).permanent := by
  rw [← Matrix.permanent_transpose A, permanent_succ_column_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Matrix.permanent_transpose]
  simp only [Matrix.transpose_apply, Matrix.transpose_submatrix, Matrix.transpose_transpose]

/-- Laplace expansion of the permanent along row `i`. -/
theorem permanent_eq_sum_minor {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (i : Fin (n + 1)) :
    A.permanent = ∑ j : Fin (n + 1), A i j * (A.submatrix i.succAbove j.succAbove).permanent := by
  rw [← Matrix.permanent_permute_cols i.cycleRange⁻¹ A, permanent_succ_row_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.submatrix_apply, Matrix.submatrix_submatrix, Function.id_comp, id_eq]
  congr 1
  · simp [Fin.cycleRange_symm_zero]
  · congr 1
    ext k l
    simp [Fin.cycleRange_symm_succ]

/-- Laplace expansion of the permanent along column `j`. -/
theorem permanent_eq_sum_minor_col {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (j : Fin (n + 1)) :
    A.permanent = ∑ i : Fin (n + 1), A i j * (A.submatrix i.succAbove j.succAbove).permanent := by
  rw [← Matrix.permanent_transpose, permanent_eq_sum_minor _ j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Matrix.permanent_transpose]
  simp only [Matrix.transpose_apply, Matrix.transpose_submatrix, Matrix.transpose_transpose]

end PermanentAlgebra

/-! ### Gram factorization and symmetric-tensor sum-of-squares formula -/

section GramPermanent

/-- Every complex positive semidefinite matrix admits a Gram factorization
`A i j = ∑ r, u i r * star (u j r)`. -/
theorem exists_gram_of_posSemidef {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    ∃ u : ι → ι → ℂ, ∀ i j, A i j = ∑ r : ι, u i r * star (u j r) := by
  classical
  let U : Matrix ι ι ℂ := (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)
  refine ⟨fun i r => U i r * (Real.sqrt (hA.isHermitian.eigenvalues r) : ℂ), fun i j => ?_⟩
  have hspec := congr_fun (congr_fun hA.isHermitian.spectral_theorem i) j
  rw [hspec]
  simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.diagonal_apply,
    Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hnn : 0 ≤ hA.isHermitian.eigenvalues r := hA.eigenvalues_nonneg r
  have hsq :
      (Real.sqrt (hA.isHermitian.eigenvalues r) : ℂ) *
        star (Real.sqrt (hA.isHermitian.eigenvalues r) : ℂ) =
      (hA.isHermitian.eigenvalues r : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hnn]
  simp only [U, star_mul]
  calc
    U i r * (hA.isHermitian.eigenvalues r : ℂ) * star (U j r)
        = U i r * ((Real.sqrt (hA.isHermitian.eigenvalues r) : ℂ) *
            star (Real.sqrt (hA.isHermitian.eigenvalues r) : ℂ)) * star (U j r) := by rw [hsq]
    _ = U i r * (Real.sqrt (hA.isHermitian.eigenvalues r) : ℂ) *
          (star (Real.sqrt (hA.isHermitian.eigenvalues r) : ℂ) * star (U j r)) := by ring

private lemma complex_mul_star_self (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- General symmetric-tensor sum-of-squares identity for the permanent of a Gram matrix over
arbitrary finite index types `ι` and `κ`. -/
theorem permanent_eq_sum_symm_sq_of_gram {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {A : Matrix ι ι ℂ} (u : ι → κ → ℂ)
    (hA : ∀ i j, A i j = ∑ r : κ, u i r * star (u j r)) :
    A.permanent =
      ((Fintype.card ι).factorial : ℂ)⁻¹ *
        ∑ f : ι → κ, ((‖∑ σ : Equiv.Perm ι, ∏ i : ι, u i (f (σ i))‖ ^ 2 : ℝ) : ℂ) := by
  have hfact : ((Fintype.card ι).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  suffices hmain :
      ∑ f : ι → κ, ((‖∑ σ : Equiv.Perm ι, ∏ i : ι, u i (f (σ i))‖ ^ 2 : ℝ) : ℂ) =
        ((Fintype.card ι).factorial : ℂ) * A.permanent by
    rw [hmain, inv_mul_cancel_left₀ hfact]
  calc
    ∑ f : ι → κ, ((‖∑ σ : Equiv.Perm ι, ∏ i : ι, u i (f (σ i))‖ ^ 2 : ℝ) : ℂ)
        = ∑ f : ι → κ,
            (∑ σ : Equiv.Perm ι, ∏ i : ι, u i (f (σ i))) *
              star (∑ τ : Equiv.Perm ι, ∏ i : ι, u i (f (τ i))) := by
          refine Finset.sum_congr rfl fun f _ => (complex_mul_star_self _).symm
    _ = ∑ f : ι → κ, ∑ τ : Equiv.Perm ι, ∑ σ : Equiv.Perm ι,
            (∏ i : ι, u i (f (σ i))) * star (∏ i : ι, u i (f (τ i))) := by
          refine Finset.sum_congr rfl fun f _ => ?_
          rw [star_sum, Finset.sum_mul, Finset.sum_comm]
          refine Finset.sum_congr rfl fun τ _ => Finset.mul_sum _ _ _
    _ = ∑ τ : Equiv.Perm ι, ∑ σ : Equiv.Perm ι, ∑ f : ι → κ,
            (∏ i : ι, u i (f (σ i))) * star (∏ i : ι, u i (f (τ i))) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun τ _ => Finset.sum_comm
    _ = ∑ τ : Equiv.Perm ι, ∑ ρ : Equiv.Perm ι, ∑ g : ι → κ,
            (∏ i : ι, u i (g (ρ i))) * star (∏ i : ι, u i (g i)) := by
          refine Finset.sum_congr rfl fun τ _ => ?_
          refine Fintype.sum_equiv (Equiv.mulLeft τ).symm _ _ fun σ => ?_
          refine Fintype.sum_equiv (Equiv.arrowCongr τ (Equiv.refl κ)).symm _ _ fun f => ?_
          have h1 : ∀ i : ι,
              ((Equiv.arrowCongr τ (Equiv.refl κ)).symm f) (((Equiv.mulLeft τ).symm σ) i) =
                f (σ i) := fun i => by
            simp [Equiv.Perm.mul_apply]
          have h2 : ∀ i : ι,
              ((Equiv.arrowCongr τ (Equiv.refl κ)).symm f) i = f (τ i) := fun i => by
            simp
          simp_rw [h1, h2]
    _ = ∑ _τ : Equiv.Perm ι, ∑ ρ : Equiv.Perm ι, ∏ j : ι, A (ρ⁻¹ j) j := by
          refine Finset.sum_congr rfl fun τ _ => ?_
          refine Finset.sum_congr rfl fun ρ _ => ?_
          have hprod : ∀ g : ι → κ,
              (∏ i : ι, u i (g (ρ i))) * star (∏ i : ι, u i (g i)) =
                ∏ j : ι, u (ρ⁻¹ j) (g j) * star (u j (g j)) := fun g => by
            rw [star_prod]
            have hre : ∏ i : ι, u i (g (ρ i)) = ∏ j : ι, u (ρ⁻¹ j) (g j) := by
              refine Fintype.prod_equiv ρ _ _ fun i => ?_
              have hinv : ρ⁻¹ (ρ i) = i := by simp
              rw [hinv]
            rw [hre, ← Finset.prod_mul_distrib]
          simp_rw [hprod]
          rw [← Fintype.prod_sum (fun j r => u (ρ⁻¹ j) r * star (u j r))]
          refine Finset.prod_congr rfl fun j _ => (hA (ρ⁻¹ j) j).symm
    _ = ∑ _τ : Equiv.Perm ι, A.permanent := by
          refine Finset.sum_congr rfl fun τ _ => ?_
          rw [Matrix.permanent]
          exact Fintype.sum_equiv (Equiv.inv (Equiv.Perm ι)) _ _ fun ρ => rfl
    _ = ((Fintype.card ι).factorial : ℂ) * A.permanent := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]

/-- Symmetric-tensor sum-of-squares formula for the permanent of an `n × n` Gram matrix
`A i j = ∑ r : Fin m, u i r * star (u j r)`. -/
theorem permanent_eq_sum_symm_sq {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (u : Fin n → Fin m → ℂ)
    (hA : ∀ i j, A i j = ∑ r : Fin m, u i r * star (u j r)) :
    A.permanent =
      (n.factorial : ℂ)⁻¹ *
        ∑ f : Fin n → Fin m,
          ((‖∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, u i (f (σ i))‖ ^ 2 : ℝ) : ℂ) := by
  simpa only [Fintype.card_fin] using permanent_eq_sum_symm_sq_of_gram u hA

/-- The permanent of a complex positive semidefinite matrix has zero imaginary part. -/
theorem permanent_im_eq_zero_of_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    A.permanent.im = 0 := by
  obtain ⟨u, hu⟩ := exists_gram_of_posSemidef hA
  rw [permanent_eq_sum_symm_sq_of_gram u hu]
  have hcast :
      ((Fintype.card ι).factorial : ℂ)⁻¹ *
          ∑ f : ι → ι, ((‖∑ σ : Equiv.Perm ι, ∏ i : ι, u i (f (σ i))‖ ^ 2 : ℝ) : ℂ) =
        ((((Fintype.card ι).factorial : ℝ)⁻¹ *
          ∑ f : ι → ι, ‖∑ σ : Equiv.Perm ι, ∏ i : ι, u i (f (σ i))‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hcast, Complex.ofReal_im]

/-- The permanent of a complex positive semidefinite matrix has nonnegative real part. -/
theorem permanent_nonneg_of_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    0 ≤ A.permanent.re := by
  obtain ⟨u, hu⟩ := exists_gram_of_posSemidef hA
  rw [permanent_eq_sum_symm_sq_of_gram u hu]
  have hcast :
      ((Fintype.card ι).factorial : ℂ)⁻¹ *
          ∑ f : ι → ι, ((‖∑ σ : Equiv.Perm ι, ∏ i : ι, u i (f (σ i))‖ ^ 2 : ℝ) : ℂ) =
        ((((Fintype.card ι).factorial : ℝ)⁻¹ *
          ∑ f : ι → ι, ‖∑ σ : Equiv.Perm ι, ∏ i : ι, u i (f (σ i))‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hcast, Complex.ofReal_re]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

end GramPermanent

/-! ### Loewner monotonicity of the permanent -/

section LoewnerMonotonicity

private lemma permanent_re_eq_sum_symm_sq_of_gram {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] {A : Matrix ι ι ℂ} (u : ι → κ → ℂ)
    (hA : ∀ i j, A i j = ∑ r : κ, u i r * star (u j r)) :
    A.permanent.re =
      ((Fintype.card ι).factorial : ℝ)⁻¹ *
        ∑ f : ι → κ, ‖∑ σ : Equiv.Perm ι, ∏ i : ι, u i (f (σ i))‖ ^ 2 := by
  rw [permanent_eq_sum_symm_sq_of_gram u hA]
  have hcast :
      ((Fintype.card ι).factorial : ℂ)⁻¹ *
          ∑ f : ι → κ, ((‖∑ σ : Equiv.Perm ι, ∏ i : ι, u i (f (σ i))‖ ^ 2 : ℝ) : ℂ) =
        ((((Fintype.card ι).factorial : ℝ)⁻¹ *
          ∑ f : ι → κ, ‖∑ σ : Equiv.Perm ι, ∏ i : ι, u i (f (σ i))‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hcast, Complex.ofReal_re]

/-- Adding a positive semidefinite matrix does not decrease the permanent. -/
theorem permanent_add_posSemidef_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    A.permanent.re ≤ (A + B).permanent.re := by
  obtain ⟨u, hu⟩ := exists_gram_of_posSemidef hA
  obtain ⟨v, hv⟩ := exists_gram_of_posSemidef hB
  let w : ι → ι ⊕ ι → ℂ := fun i => Sum.elim (u i) (v i)
  have hAB : ∀ i j, (A + B) i j = ∑ r : ι ⊕ ι, w i r * star (w j r) := fun i j => by
    rw [Matrix.add_apply, hu i j, hv i j, Fintype.sum_sum_type]
    rfl
  rw [permanent_re_eq_sum_symm_sq_of_gram u hu, permanent_re_eq_sum_symm_sq_of_gram w hAB]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
  let emb : (ι → ι) → (ι → ι ⊕ ι) := fun g => Sum.inl ∘ g
  have hemb : Function.Injective emb := fun g₁ g₂ h =>
    funext fun i => Sum.inl.inj (congr_fun h i)
  calc
    ∑ g : ι → ι, ‖∑ σ : Equiv.Perm ι, ∏ i : ι, u i (g (σ i))‖ ^ 2
        = ∑ g ∈ Finset.univ, ‖∑ σ : Equiv.Perm ι, ∏ i : ι, w i (emb g (σ i))‖ ^ 2 := by
          rfl
    _ = ∑ f ∈ Finset.univ.image emb, ‖∑ σ : Equiv.Perm ι, ∏ i : ι, w i (f (σ i))‖ ^ 2 := by
          rw [Finset.sum_image fun _ _ _ _ h => hemb h]
    _ ≤ ∑ f : ι → ι ⊕ ι, ‖∑ σ : Equiv.Perm ι, ∏ i : ι, w i (f (σ i))‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun _ _ _ => sq_nonneg _

/-- Superadditivity of the permanent on positive semidefinite matrices of positive order. -/
theorem permanent_add_ge_add_of_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    A.permanent.re + B.permanent.re ≤ (A + B).permanent.re := by
  obtain ⟨u, hu⟩ := exists_gram_of_posSemidef hA
  obtain ⟨v, hv⟩ := exists_gram_of_posSemidef hB
  let w : ι → ι ⊕ ι → ℂ := fun i => Sum.elim (u i) (v i)
  have hAB : ∀ i j, (A + B) i j = ∑ r : ι ⊕ ι, w i r * star (w j r) := fun i j => by
    rw [Matrix.add_apply, hu i j, hv i j, Fintype.sum_sum_type]
    rfl
  rw [permanent_re_eq_sum_symm_sq_of_gram u hu, permanent_re_eq_sum_symm_sq_of_gram v hv,
    permanent_re_eq_sum_symm_sq_of_gram w hAB, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
  let embL : (ι → ι) → (ι → ι ⊕ ι) := fun g => Sum.inl ∘ g
  let embR : (ι → ι) → (ι → ι ⊕ ι) := fun g => Sum.inr ∘ g
  have hembL : Function.Injective embL := fun g₁ g₂ h =>
    funext fun i => Sum.inl.inj (congr_fun h i)
  have hembR : Function.Injective embR := fun g₁ g₂ h =>
    funext fun i => Sum.inr.inj (congr_fun h i)
  have hdisj : Disjoint (Finset.univ.image embL) (Finset.univ.image embR) := by
    rw [Finset.disjoint_left]
    intro f hfL hfR
    rcases Finset.mem_image.mp hfL with ⟨g₁, _, rfl⟩
    rcases Finset.mem_image.mp hfR with ⟨g₂, _, h⟩
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact Sum.inl_ne_inr (congr_fun h i₀).symm
  calc
    (∑ g : ι → ι, ‖∑ σ : Equiv.Perm ι, ∏ i : ι, u i (g (σ i))‖ ^ 2) +
        (∑ g : ι → ι, ‖∑ σ : Equiv.Perm ι, ∏ i : ι, v i (g (σ i))‖ ^ 2)
        = (∑ f ∈ Finset.univ.image embL, ‖∑ σ : Equiv.Perm ι, ∏ i : ι, w i (f (σ i))‖ ^ 2) +
          (∑ f ∈ Finset.univ.image embR, ‖∑ σ : Equiv.Perm ι, ∏ i : ι, w i (f (σ i))‖ ^ 2) := by
          rw [Finset.sum_image fun _ _ _ _ h => hembL h,
            Finset.sum_image fun _ _ _ _ h => hembR h]
          rfl
    _ = ∑ f ∈ Finset.univ.image embL ∪ Finset.univ.image embR,
          ‖∑ σ : Equiv.Perm ι, ∏ i : ι, w i (f (σ i))‖ ^ 2 :=
          (Finset.sum_union hdisj).symm
    _ ≤ ∑ f : ι → ι ⊕ ι, ‖∑ σ : Equiv.Perm ι, ∏ i : ι, w i (f (σ i))‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun _ _ _ => sq_nonneg _

/-- Loewner monotonicity of the permanent: if `0 ≼ A ≼ B`, then
`A.permanent.re ≤ B.permanent.re`. -/
theorem permanent_mono_of_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hBA : (B - A).PosSemidef) :
    A.permanent.re ≤ B.permanent.re := by
  have h := permanent_add_posSemidef_ge hA hBA
  simpa only [add_sub_cancel] using h

end LoewnerMonotonicity

/-! ### Lieb's block permanent inequality and Marcus–Newman bound -/

section LiebBlockPermanent

private def sumToLeft {α β : Type*} : (x : α ⊕ β) → x.isLeft → α
  | Sum.inl a, _ => a
  | Sum.inr _, h => False.elim (Bool.noConfusion h)

private def sumToRight {α β : Type*} : (x : α ⊕ β) → ¬ x.isLeft → β
  | Sum.inl _, h => False.elim (h rfl)
  | Sum.inr b, _ => b

private lemma sum_inl_sumToLeft {α β : Type*} :
    ∀ (x : α ⊕ β) (hx : x.isLeft), Sum.inl (sumToLeft x hx) = x
  | Sum.inl _, _ => rfl
  | Sum.inr _, h => False.elim (Bool.noConfusion h)

private lemma sum_inr_sumToRight {α β : Type*} :
    ∀ (x : α ⊕ β) (hx : ¬ x.isLeft), Sum.inr (sumToRight x hx) = x
  | Sum.inl _, h => False.elim (h rfl)
  | Sum.inr _, _ => rfl

private def preimageLeftEquiv {α β : Type*} (σ : Equiv.Perm (α ⊕ β)) :
    {i : α // (σ.symm (Sum.inl i)).isLeft} ⊕
      {j : β // (σ.symm (Sum.inr j)).isLeft} ≃ α :=
  { toFun := fun x =>
      match x with
      | Sum.inl ⟨i, hi⟩ => sumToLeft (σ.symm (Sum.inl i)) hi
      | Sum.inr ⟨j, hj⟩ => sumToLeft (σ.symm (Sum.inr j)) hj
    invFun := fun a =>
      match h : σ (Sum.inl a) with
      | Sum.inl i => Sum.inl ⟨i, by simp [← h]⟩
      | Sum.inr j => Sum.inr ⟨j, by simp [← h]⟩
    left_inv := fun x => by
      cases x with
      | inl i =>
        rcases i with ⟨i, hi⟩
        have hσ : σ (Sum.inl (sumToLeft (σ.symm (Sum.inl i)) hi)) = Sum.inl i := by
          rw [sum_inl_sumToLeft, Equiv.apply_symm_apply]
        dsimp only
        split
        · rename_i i' hi'
          have heq : i' = i := Sum.inl.inj (hi'.symm.trans hσ)
          subst heq; rfl
        · rename_i j' hj'
          exact False.elim (Sum.inl_ne_inr (hσ.symm.trans hj'))
      | inr j =>
        rcases j with ⟨j, hj⟩
        have hσ : σ (Sum.inl (sumToLeft (σ.symm (Sum.inr j)) hj)) = Sum.inr j := by
          rw [sum_inl_sumToLeft, Equiv.apply_symm_apply]
        dsimp only
        split
        · rename_i i' hi'
          exact False.elim (Sum.inl_ne_inr (hi'.symm.trans hσ))
        · rename_i j' hj'
          have heq : j' = j := Sum.inr.inj (hj'.symm.trans hσ)
          subst heq; rfl
    right_inv := fun a => by
      dsimp only
      split <;> rename_i x hx heq <;> split at heq <;> cases heq
      · rename_i hσ
        exact Sum.inl.inj ((sum_inl_sumToLeft _ _).trans (by rw [← hσ, Equiv.symm_apply_apply]))
      · rename_i hσ
        exact Sum.inl.inj ((sum_inl_sumToLeft _ _).trans (by rw [← hσ, Equiv.symm_apply_apply])) }

private def preimageRightEquiv {α β : Type*} (σ : Equiv.Perm (α ⊕ β)) :
    {i : α // ¬ (σ.symm (Sum.inl i)).isLeft} ⊕
      {j : β // ¬ (σ.symm (Sum.inr j)).isLeft} ≃ β :=
  { toFun := fun x =>
      match x with
      | Sum.inl ⟨i, hi⟩ => sumToRight (σ.symm (Sum.inl i)) hi
      | Sum.inr ⟨j, hj⟩ => sumToRight (σ.symm (Sum.inr j)) hj
    invFun := fun b =>
      match h : σ (Sum.inr b) with
      | Sum.inl i => Sum.inl ⟨i, by simp [← h]⟩
      | Sum.inr j => Sum.inr ⟨j, by simp [← h]⟩
    left_inv := fun x => by
      cases x with
      | inl i =>
        rcases i with ⟨i, hi⟩
        have hσ : σ (Sum.inr (sumToRight (σ.symm (Sum.inl i)) hi)) = Sum.inl i := by
          rw [sum_inr_sumToRight, Equiv.apply_symm_apply]
        dsimp only
        split
        · rename_i i' hi'
          have heq : i' = i := Sum.inl.inj (hi'.symm.trans hσ)
          subst heq; rfl
        · rename_i j' hj'
          exact False.elim (Sum.inl_ne_inr (hσ.symm.trans hj'))
      | inr j =>
        rcases j with ⟨j, hj⟩
        have hσ : σ (Sum.inr (sumToRight (σ.symm (Sum.inr j)) hj)) = Sum.inr j := by
          rw [sum_inr_sumToRight, Equiv.apply_symm_apply]
        dsimp only
        split
        · rename_i i' hi'
          exact False.elim (Sum.inl_ne_inr (hi'.symm.trans hσ))
        · rename_i j' hj'
          have heq : j' = j := Sum.inr.inj (hj'.symm.trans hσ)
          subst heq; rfl
    right_inv := fun b => by
      dsimp only
      split <;> rename_i x hx heq <;> split at heq <;> cases heq
      · rename_i hσ
        exact Sum.inr.inj ((sum_inr_sumToRight _ _).trans (by rw [← hσ, Equiv.symm_apply_apply]))
      · rename_i hσ
        exact Sum.inr.inj ((sum_inr_sumToRight _ _).trans (by rw [← hσ, Equiv.symm_apply_apply])) }

/-- Key positivity lemma of Lieb (1966): for any symmetric complex functions `U` on `α → κ` and `V`
on `β → κ`, and any permutation `σ` of `α ⊕ β`, the inner product
`∑ f, U (f ∘ inl) * V (f ∘ inr) * star (U (f ∘ σ ∘ inl) * V (f ∘ σ ∘ inr))` is a sum of squared
norms and therefore has nonnegative real part. -/
private lemma sum_symm_tensor_perm_nonneg {α β κ : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Fintype κ]
    (U : (α → κ) → ℂ) (V : (β → κ) → ℂ)
    (hU : ∀ (g : α → κ) (π : Equiv.Perm α), U (g ∘ π) = U g)
    (hV : ∀ (h : β → κ) (ρ : Equiv.Perm β), V (h ∘ ρ) = V h)
    (σ : Equiv.Perm (α ⊕ β)) :
    0 ≤ (∑ f : α ⊕ β → κ,
      U (f ∘ Sum.inl) * V (f ∘ Sum.inr) *
        star (U (f ∘ σ ∘ Sum.inl) * V (f ∘ σ ∘ Sum.inr))).re := by
  let Pα : α → Prop := fun i => (σ.symm (Sum.inl i)).isLeft
  let Pβ : β → Prop := fun j => (σ.symm (Sum.inr j)).isLeft
  let A₁ := { i : α // Pα i }
  let A₂ := { i : α // ¬ Pα i }
  let B₁ := { j : β // Pβ j }
  let B₂ := { j : β // ¬ Pβ j }
  let α_from_left : A₁ ⊕ B₁ ≃ α := preimageLeftEquiv σ
  let β_from_right : A₂ ⊕ B₂ ≃ β := preimageRightEquiv σ
  have hα_inl : ∀ i₁ : A₁, σ (Sum.inl (α_from_left (Sum.inl i₁))) = Sum.inl i₁.val := by
    rintro ⟨i, hi⟩
    dsimp only [α_from_left, preimageLeftEquiv, Equiv.coe_fn_mk]
    rw [sum_inl_sumToLeft, Equiv.apply_symm_apply]
  have hα_inr : ∀ j₁ : B₁, σ (Sum.inl (α_from_left (Sum.inr j₁))) = Sum.inr j₁.val := by
    rintro ⟨j, hj⟩
    dsimp only [α_from_left, preimageLeftEquiv, Equiv.coe_fn_mk]
    rw [sum_inl_sumToLeft, Equiv.apply_symm_apply]
  have hβ_inl : ∀ i₂ : A₂, σ (Sum.inr (β_from_right (Sum.inl i₂))) = Sum.inl i₂.val := by
    rintro ⟨i, hi⟩
    dsimp only [β_from_right, preimageRightEquiv, Equiv.coe_fn_mk]
    rw [sum_inr_sumToRight, Equiv.apply_symm_apply]
  have hβ_inr : ∀ j₂ : B₂, σ (Sum.inr (β_from_right (Sum.inr j₂))) = Sum.inr j₂.val := by
    rintro ⟨j, hj⟩
    dsimp only [β_from_right, preimageRightEquiv, Equiv.coe_fn_mk]
    rw [sum_inr_sumToRight, Equiv.apply_symm_apply]
  let eα : A₁ ⊕ A₂ ≃ α := Equiv.sumCompl Pα
  let eβ : B₁ ⊕ B₂ ≃ β := Equiv.sumCompl Pβ
  have heα_inl : ∀ i₁ : A₁, eα (Sum.inl i₁) = i₁.val := fun _ => rfl
  have heα_inr : ∀ i₂ : A₂, eα (Sum.inr i₂) = i₂.val := fun _ => rfl
  have heβ_inl : ∀ j₁ : B₁, eβ (Sum.inl j₁) = j₁.val := fun _ => rfl
  have heβ_inr : ∀ j₂ : B₂, eβ (Sum.inr j₂) = j₂.val := fun _ => rfl
  have hcard : Fintype.card A₂ = Fintype.card B₁ := by
    have h1 : Fintype.card A₁ + Fintype.card A₂ = Fintype.card α := by
      rw [← Fintype.card_sum, Fintype.card_congr eα]
    have h2 : Fintype.card A₁ + Fintype.card B₁ = Fintype.card α := by
      rw [← Fintype.card_sum, Fintype.card_congr α_from_left]
    omega
  let φ : A₂ ≃ B₁ := Fintype.equivOfCardEq hcard
  let ψL : Equiv.Perm α :=
    eα.symm.trans ((Equiv.sumCongr (Equiv.refl A₁) φ).trans α_from_left)
  let ψR : Equiv.Perm β :=
    eβ.symm.trans ((Equiv.sumCongr φ.symm (Equiv.refl B₂)).trans β_from_right)
  let mkL : (A₁ → κ) → (A₂ → κ) → (α → κ) := fun f₁ f₂ i => Sum.elim f₁ f₂ (eα.symm i)
  let mkR : (A₂ → κ) → (B₂ → κ) → (β → κ) := fun h g₂ j => Sum.elim (h ∘ φ.symm) g₂ (eβ.symm j)
  let splitEquiv : ((A₁ → κ) × (B₂ → κ) × (A₂ → κ) × (A₂ → κ)) ≃ (α ⊕ β → κ) :=
    { toFun := fun ⟨f₁, g₂, f₂, h⟩ => Sum.elim (mkL f₁ f₂) (mkR h g₂)
      invFun := fun f =>
        (fun i₁ => f (Sum.inl i₁.val),
         fun j₂ => f (Sum.inr j₂.val),
         fun i₂ => f (Sum.inl i₂.val),
         fun i₂ => f (Sum.inr (φ i₂).val))
      left_inv := fun ⟨f₁, g₂, f₂, h⟩ => by
        refine Prod.ext (funext fun i₁ => ?_)
          (Prod.ext (funext fun j₂ => ?_) (Prod.ext (funext fun i₂ => ?_) (funext fun i₂ => ?_)))
        · simp only [Sum.elim_inl, mkL, ← heα_inl, Equiv.symm_apply_apply]
        · simp only [Sum.elim_inr, mkR, ← heβ_inr, Equiv.symm_apply_apply]
        · simp only [Sum.elim_inl, mkL, ← heα_inr, Equiv.symm_apply_apply, Sum.elim_inr]
        · simp only [Sum.elim_inr, mkR, ← heβ_inl, Equiv.symm_apply_apply, Sum.elim_inl,
            Function.comp_apply]
      right_inv := fun f => by
        funext x
        cases x with
        | inl i =>
          dsimp only [Sum.elim_inl, mkL]
          cases hx : eα.symm i with
          | inl i₁ =>
            have hEq : i₁.val = i := by
              rw [← heα_inl, ← hx, Equiv.apply_symm_apply]
            simp only [Sum.elim_inl, hEq]
          | inr i₂ =>
            have hEq : i₂.val = i := by
              rw [← heα_inr, ← hx, Equiv.apply_symm_apply]
            simp only [Sum.elim_inr, hEq]
        | inr j =>
          dsimp only [Sum.elim_inr, mkR]
          cases hy : eβ.symm j with
          | inl j₁ =>
            have hEq : (φ (φ.symm j₁)).val = j := by
              rw [Equiv.apply_symm_apply, ← heβ_inl, ← hy, Equiv.apply_symm_apply]
            simp only [Sum.elim_inl, Function.comp_apply, hEq]
          | inr j₂ =>
            have hEq : j₂.val = j := by
              rw [← heβ_inr, ← hy, Equiv.apply_symm_apply]
            simp only [Sum.elim_inr, hEq] }
  have hcompL : ∀ (f₁ : A₁ → κ) (g₂ : B₂ → κ) (f₂ h : A₂ → κ),
      splitEquiv (f₁, g₂, f₂, h) ∘ σ ∘ Sum.inl ∘ ψL = mkL f₁ h := by
    intro f₁ g₂ f₂ h
    funext i
    dsimp only [Function.comp_apply, ψL, Equiv.trans_apply, mkL]
    cases hx : eα.symm i with
    | inl i₁ =>
      simp only [Equiv.sumCongr_apply, Sum.map_inl, Equiv.refl_apply, hα_inl,
        splitEquiv, Equiv.coe_fn_mk, Sum.elim_inl, mkL]
      have : eα.symm i₁.val = Sum.inl i₁ := eα.symm_apply_apply (Sum.inl i₁)
      rw [this]
      rfl
    | inr i₂ =>
      simp only [Equiv.sumCongr_apply, Sum.map_inr, hα_inr,
        splitEquiv, Equiv.coe_fn_mk, Sum.elim_inr, mkR]
      have : eβ.symm (φ i₂).val = Sum.inl (φ i₂) := eβ.symm_apply_apply (Sum.inl (φ i₂))
      rw [this]
      simp
  have hcompR : ∀ (f₁ : A₁ → κ) (g₂ : B₂ → κ) (f₂ h : A₂ → κ),
      splitEquiv (f₁, g₂, f₂, h) ∘ σ ∘ Sum.inr ∘ ψR = mkR f₂ g₂ := by
    intro f₁ g₂ f₂ h
    funext j
    dsimp only [Function.comp_apply, ψR, Equiv.trans_apply, mkR]
    cases hy : eβ.symm j with
    | inl j₁ =>
      simp only [Equiv.sumCongr_apply, Sum.map_inl, hβ_inl,
        splitEquiv, Equiv.coe_fn_mk, Sum.elim_inl, mkL]
      have : eα.symm (φ.symm j₁).val = Sum.inr (φ.symm j₁) :=
        eα.symm_apply_apply (Sum.inr (φ.symm j₁))
      rw [this]
      rfl
    | inr j₂ =>
      simp only [Equiv.sumCongr_apply, Sum.map_inr, Equiv.refl_apply, hβ_inr,
        splitEquiv, Equiv.coe_fn_mk, Sum.elim_inr, mkR]
      have : eβ.symm j₂.val = Sum.inr j₂ := eβ.symm_apply_apply (Sum.inr j₂)
      rw [this]
      rfl
  have hsum :
      ∑ f : α ⊕ β → κ,
          U (f ∘ Sum.inl) * V (f ∘ Sum.inr) *
            star (U (f ∘ σ ∘ Sum.inl) * V (f ∘ σ ∘ Sum.inr)) =
        ∑ f₁ : A₁ → κ, ∑ g₂ : B₂ → κ,
          ((‖∑ f₂ : A₂ → κ, U (mkL f₁ f₂) * star (V (mkR f₂ g₂))‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Fintype.sum_equiv splitEquiv _ _ fun _ => rfl]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun f₁ _ => Finset.sum_congr rfl fun g₂ _ => ?_
    rw [← complex_mul_star_self, star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun f₂ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    have h1 : splitEquiv (f₁, g₂, f₂, h) ∘ Sum.inl = mkL f₁ f₂ := by
      funext i; rfl
    have h2 : splitEquiv (f₁, g₂, f₂, h) ∘ Sum.inr = mkR h g₂ := by
      funext j; rfl
    have h3 : U (splitEquiv (f₁, g₂, f₂, h) ∘ σ ∘ Sum.inl) = U (mkL f₁ h) := by
      rw [← hU _ ψL]
      exact congrArg U (hcompL f₁ g₂ f₂ h)
    have h4 : V (splitEquiv (f₁, g₂, f₂, h) ∘ σ ∘ Sum.inr) = V (mkR f₂ g₂) := by
      rw [← hV _ ψR]
      exact congrArg V (hcompR f₁ g₂ f₂ h)
    rw [h1, h2, h3, h4]
    simp only [star_mul, star_star]
    ring
  rw [hsum]
  have hcast :
      (∑ f₁ : A₁ → κ, ∑ g₂ : B₂ → κ,
          ((‖∑ f₂ : A₂ → κ, U (mkL f₁ f₂) * star (V (mkR f₂ g₂))‖ ^ 2 : ℝ) : ℂ)) =
        ((∑ f₁ : A₁ → κ, ∑ g₂ : B₂ → κ,
          ‖∑ f₂ : A₂ → κ, U (mkL f₁ f₂) * star (V (mkR f₂ g₂))‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hcast, Complex.ofReal_re]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma sum_perm_block_symmetrized {α β κ : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (u : α ⊕ β → κ → ℂ) (f : α ⊕ β → κ) :
    (∑ σ : Equiv.Perm (α ⊕ β),
      (∑ π : Equiv.Perm α, ∏ i : α, u (Sum.inl i) (f (σ (Sum.inl (π i))))) *
        (∑ ρ : Equiv.Perm β, ∏ j : β, u (Sum.inr j) (f (σ (Sum.inr (ρ j)))))) =
      ((Fintype.card α).factorial : ℂ) * ((Fintype.card β).factorial : ℂ) *
        (∑ τ : Equiv.Perm (α ⊕ β), ∏ x : α ⊕ β, u x (f (τ x))) := by
  let S : (α ⊕ β → κ) → ℂ := fun f => ∑ τ : Equiv.Perm (α ⊕ β), ∏ x : α ⊕ β, u x (f (τ x))
  calc
    _ = ∑ σ : Equiv.Perm (α ⊕ β), ∑ π : Equiv.Perm α, ∑ ρ : Equiv.Perm β,
            (∏ i : α, u (Sum.inl i) (f (σ (Sum.inl (π i))))) *
              (∏ j : β, u (Sum.inr j) (f (σ (Sum.inr (ρ j))))) := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun π _ => ?_
          rw [Finset.mul_sum]
    _ = ∑ π : Equiv.Perm α, ∑ ρ : Equiv.Perm β, ∑ σ : Equiv.Perm (α ⊕ β),
            ∏ x : α ⊕ β, u x (f ((σ * Equiv.sumCongr π ρ) x)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun π _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ => ?_
          rw [Fintype.prod_sum_type]
          rfl
    _ = ∑ _π : Equiv.Perm α, ∑ _ρ : Equiv.Perm β, S f := by
          refine Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun ρ _ => ?_
          exact Fintype.sum_equiv (Equiv.mulRight (Equiv.sumCongr π ρ)) _ _ fun _ => rfl
    _ = ((Fintype.card α).factorial : ℂ) * ((Fintype.card β).factorial : ℂ) * S f := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul,
            mul_assoc]

/-- **Lieb's block permanent inequality (Lieb 1966, Theorem 1)** for a block matrix indexed by
`α ⊕ β`: `per(A_{α,α}) * per(A_{β,β}) ≤ per(A)` for complex positive semidefinite `A`. -/
theorem permanent_sum_block_le {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {A : Matrix (α ⊕ β) (α ⊕ β) ℂ} (hA : A.PosSemidef) :
    (A.submatrix Sum.inl Sum.inl).permanent.re *
      (A.submatrix Sum.inr Sum.inr).permanent.re ≤
    A.permanent.re := by
  obtain ⟨u, hu⟩ := exists_gram_of_posSemidef hA
  let κ := α ⊕ β
  let B : Matrix α α ℂ := A.submatrix Sum.inl Sum.inl
  let D : Matrix β β ℂ := A.submatrix Sum.inr Sum.inr
  let U : (α → κ) → ℂ := fun g => ∑ π : Equiv.Perm α, ∏ i : α, u (Sum.inl i) (g (π i))
  let V : (β → κ) → ℂ := fun h => ∑ ρ : Equiv.Perm β, ∏ j : β, u (Sum.inr j) (h (ρ j))
  let W : (α ⊕ β → κ) → ℂ := fun f => U (f ∘ Sum.inl) * V (f ∘ Sum.inr)
  let S : (α ⊕ β → κ) → ℂ := fun f =>
    ∑ τ : Equiv.Perm (α ⊕ β), ∏ x : α ⊕ β, u x (f (τ x))
  have hU_symm : ∀ (g : α → κ) (π₀ : Equiv.Perm α), U (g ∘ π₀) = U g := fun g π₀ => by
    dsimp only [U]
    exact Fintype.sum_equiv (Equiv.mulLeft π₀) _ _ fun π => by
      simp [Function.comp_apply, Equiv.Perm.mul_apply]
  have hV_symm : ∀ (h : β → κ) (ρ₀ : Equiv.Perm β), V (h ∘ ρ₀) = V h := fun h ρ₀ => by
    dsimp only [V]
    exact Fintype.sum_equiv (Equiv.mulLeft ρ₀) _ _ fun ρ => by
      simp [Function.comp_apply, Equiv.Perm.mul_apply]
  have hsymm_W : ∀ f : α ⊕ β → κ,
      ∑ σ : Equiv.Perm (α ⊕ β), W (f ∘ σ) =
        ((Fintype.card α).factorial : ℂ) * ((Fintype.card β).factorial : ℂ) * S f :=
    sum_perm_block_symmetrized u
  -- Step 2: expand `∑ f, ‖∑ σ, W (f ∘ σ)‖^2` and cancel `(card (α ⊕ β))!`.
  have hmaster :
      (((Fintype.card α).factorial : ℂ) * ((Fintype.card β).factorial : ℂ)) ^ 2 * A.permanent =
        ∑ σ : Equiv.Perm (α ⊕ β), ∑ f : α ⊕ β → κ, W f * star (W (f ∘ σ)) := by
    have hfact_ab : ((Fintype.card (α ⊕ β)).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hS_norm :
        ∑ f : α ⊕ β → κ, ((‖S f‖ ^ 2 : ℝ) : ℂ) =
          ((Fintype.card (α ⊕ β)).factorial : ℂ) * A.permanent := by
      rw [permanent_eq_sum_symm_sq_of_gram u hu, mul_inv_cancel_left₀ hfact_ab]
    have hbig :
        ((Fintype.card (α ⊕ β)).factorial : ℂ) *
            ((((Fintype.card α).factorial : ℂ) * ((Fintype.card β).factorial : ℂ)) ^ 2 *
              A.permanent) =
          ((Fintype.card (α ⊕ β)).factorial : ℂ) *
            ∑ σ : Equiv.Perm (α ⊕ β), ∑ f : α ⊕ β → κ, W f * star (W (f ∘ σ)) := by
      calc
        ((Fintype.card (α ⊕ β)).factorial : ℂ) *
            ((((Fintype.card α).factorial : ℂ) * ((Fintype.card β).factorial : ℂ)) ^ 2 *
              A.permanent)
            = (((Fintype.card α).factorial : ℂ) * ((Fintype.card β).factorial : ℂ)) ^ 2 *
                (((Fintype.card (α ⊕ β)).factorial : ℂ) * A.permanent) := by ring
        _ = (((Fintype.card α).factorial : ℂ) * ((Fintype.card β).factorial : ℂ)) ^ 2 *
              ∑ f : α ⊕ β → κ, ((‖S f‖ ^ 2 : ℝ) : ℂ) := by rw [hS_norm]
        _ = ∑ f : α ⊕ β → κ,
              (((Fintype.card α).factorial : ℂ) * ((Fintype.card β).factorial : ℂ) * S f) *
                star (((Fintype.card α).factorial : ℂ) *
                  ((Fintype.card β).factorial : ℂ) * S f) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun f _ => ?_
              rw [← complex_mul_star_self]
              simp only [star_mul, star_natCast]
              ring
        _ = ∑ f : α ⊕ β → κ,
              (∑ σ₁ : Equiv.Perm (α ⊕ β), W (f ∘ σ₁)) *
                star (∑ σ₂ : Equiv.Perm (α ⊕ β), W (f ∘ σ₂)) := by
              refine Finset.sum_congr rfl fun f _ => by rw [hsymm_W]
        _ = ∑ σ₁ : Equiv.Perm (α ⊕ β), ∑ σ₂ : Equiv.Perm (α ⊕ β), ∑ f : α ⊕ β → κ,
              W (f ∘ σ₁) * star (W (f ∘ σ₂)) := by
              have hexp : ∀ f : α ⊕ β → κ,
                  (∑ σ₁ : Equiv.Perm (α ⊕ β), W (f ∘ σ₁)) *
                      star (∑ σ₂ : Equiv.Perm (α ⊕ β), W (f ∘ σ₂)) =
                    ∑ σ₁ : Equiv.Perm (α ⊕ β), ∑ σ₂ : Equiv.Perm (α ⊕ β),
                      W (f ∘ σ₁) * star (W (f ∘ σ₂)) := fun f => by
                rw [star_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun σ₁ _ => Finset.mul_sum _ _ _
              simp_rw [hexp]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun σ₁ _ => Finset.sum_comm
        _ = ∑ _σ₁ : Equiv.Perm (α ⊕ β), ∑ σ : Equiv.Perm (α ⊕ β), ∑ f : α ⊕ β → κ,
              W f * star (W (f ∘ σ)) := by
              refine Finset.sum_congr rfl fun σ₁ _ => ?_
              refine Fintype.sum_equiv (Equiv.mulLeft σ₁).symm _ _ fun σ₂ => ?_
              refine Fintype.sum_equiv (Equiv.arrowCongr σ₁ (Equiv.refl κ)).symm _ _ fun f => ?_
              have hf1 : (Equiv.arrowCongr σ₁ (Equiv.refl κ)).symm f = f ∘ σ₁ := by
                funext x; simp
              have hf2 : ((Equiv.arrowCongr σ₁ (Equiv.refl κ)).symm f) ∘
                  ((Equiv.mulLeft σ₁).symm σ₂) = f ∘ σ₂ := by
                funext x; simp
              rw [hf2, hf1]
        _ = ((Fintype.card (α ⊕ β)).factorial : ℂ) *
              ∑ σ : Equiv.Perm (α ⊕ β), ∑ f : α ⊕ β → κ, W f * star (W (f ∘ σ)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]
    exact mul_left_cancel₀ hfact_ab hbig
  -- Step 3: take real parts and keep the subgroup `Perm α × Perm β ↪ Perm (α ⊕ β)`.
  have hmaster_re :
      (((Fintype.card α).factorial : ℝ) * ((Fintype.card β).factorial : ℝ)) ^ 2 *
          A.permanent.re =
        ∑ σ : Equiv.Perm (α ⊕ β),
          (∑ f : α ⊕ β → κ, W f * star (W (f ∘ σ))).re := by
    have := congrArg Complex.re hmaster
    have hcoeff :
        ((((Fintype.card α).factorial : ℂ) * ((Fintype.card β).factorial : ℂ)) ^ 2 *
            A.permanent).re =
          (((Fintype.card α).factorial : ℝ) * ((Fintype.card β).factorial : ℝ)) ^ 2 *
            A.permanent.re := by
      have hcast :
          (((Fintype.card α).factorial : ℂ) * ((Fintype.card β).factorial : ℂ)) ^ 2 =
            (((((Fintype.card α).factorial : ℝ) *
              ((Fintype.card β).factorial : ℝ)) ^ 2 : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hcast, Complex.re_ofReal_mul]
    rw [hcoeff, Complex.re_sum] at this
    exact this
  let emb : Equiv.Perm α × Equiv.Perm β → Equiv.Perm (α ⊕ β) := fun p => Equiv.sumCongr p.1 p.2
  have hemb : Function.Injective emb := by
    rintro ⟨π₁, ρ₁⟩ ⟨π₂, ρ₂⟩ h
    ext i
    · have := congrArg (fun e : Equiv.Perm (α ⊕ β) => e (Sum.inl i)) h
      exact Sum.inl.inj this
    · have := congrArg (fun e : Equiv.Perm (α ⊕ β) => e (Sum.inr i)) h
      exact Sum.inr.inj this
  have hW_emb : ∀ (p : Equiv.Perm α × Equiv.Perm β) (f : α ⊕ β → κ),
      W (f ∘ emb p) = W f := fun ⟨π, ρ⟩ f => by
    dsimp only [W, emb]
    have hL : (f ∘ Equiv.sumCongr π ρ) ∘ Sum.inl = (f ∘ Sum.inl) ∘ π := by
      funext i; rfl
    have hR : (f ∘ Equiv.sumCongr π ρ) ∘ Sum.inr = (f ∘ Sum.inr) ∘ ρ := by
      funext j; rfl
    rw [hL, hR, hU_symm, hV_symm]
  have hdiag_val :
      (∑ f : α ⊕ β → κ, W f * star (W f)).re =
        ((Fintype.card α).factorial : ℝ) * ((Fintype.card β).factorial : ℝ) *
          (B.permanent.re * D.permanent.re) := by
    have hB : ∀ i j, B i j = ∑ r : κ, u (Sum.inl i) r * star (u (Sum.inl j) r) :=
      fun i j => hu (Sum.inl i) (Sum.inl j)
    have hD : ∀ i j, D i j = ∑ r : κ, u (Sum.inr i) r * star (u (Sum.inr j) r) :=
      fun i j => hu (Sum.inr i) (Sum.inr j)
    have hnormB :
        ∑ g : α → κ, ‖U g‖ ^ 2 = ((Fintype.card α).factorial : ℝ) * B.permanent.re := by
      rw [permanent_re_eq_sum_symm_sq_of_gram (fun i => u (Sum.inl i)) hB,
        mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
    have hnormD :
        ∑ h : β → κ, ‖V h‖ ^ 2 = ((Fintype.card β).factorial : ℝ) * D.permanent.re := by
      rw [permanent_re_eq_sum_symm_sq_of_gram (fun j => u (Sum.inr j)) hD,
        mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
    have hW_sum :
        (∑ f : α ⊕ β → κ, W f * star (W f)).re =
          (∑ g : α → κ, ‖U g‖ ^ 2) * (∑ h : β → κ, ‖V h‖ ^ 2) := by
      have h1 :
          (∑ f : α ⊕ β → κ, W f * star (W f)).re = ∑ f : α ⊕ β → κ, ‖W f‖ ^ 2 := by
        simp_rw [complex_mul_star_self]
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun f _ => Complex.ofReal_re _
      rw [h1]
      rw [← Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow α β κ).symm _ _ fun _ => rfl]
      rw [Fintype.sum_prod_type]
      have hterm : ∀ (g : α → κ) (h : β → κ),
          ‖W ((Equiv.sumArrowEquivProdArrow α β κ).symm (g, h))‖ ^ 2 =
            ‖U g‖ ^ 2 * ‖V h‖ ^ 2 := fun g h => by
        have hL : ((Equiv.sumArrowEquivProdArrow α β κ).symm (g, h)) ∘ Sum.inl = g := by
          funext i; rfl
        have hR : ((Equiv.sumArrowEquivProdArrow α β κ).symm (g, h)) ∘ Sum.inr = h := by
          funext j; rfl
        dsimp only [W]
        rw [hL, hR, norm_mul, mul_pow]
      simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [hW_sum, hnormB, hnormD]
    ring
  have hineq :
      (((Fintype.card α).factorial : ℝ) * ((Fintype.card β).factorial : ℝ)) ^ 2 *
          (B.permanent.re * D.permanent.re) ≤
        (((Fintype.card α).factorial : ℝ) * ((Fintype.card β).factorial : ℝ)) ^ 2 *
          A.permanent.re := by
    rw [hmaster_re]
    calc
      (((Fintype.card α).factorial : ℝ) * ((Fintype.card β).factorial : ℝ)) ^ 2 *
          (B.permanent.re * D.permanent.re)
          = ∑ p : Equiv.Perm α × Equiv.Perm β,
              (∑ f : α ⊕ β → κ, W f * star (W (f ∘ emb p))).re := by
            have hconst : ∀ p : Equiv.Perm α × Equiv.Perm β,
                (∑ f : α ⊕ β → κ, W f * star (W (f ∘ emb p))).re =
                  ((Fintype.card α).factorial : ℝ) * ((Fintype.card β).factorial : ℝ) *
                    (B.permanent.re * D.permanent.re) := fun p => by
              simp_rw [hW_emb p]
              exact hdiag_val
            simp_rw [hconst]
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_perm,
              Fintype.card_perm, nsmul_eq_mul, Nat.cast_mul]
            ring
      _ = ∑ σ ∈ Finset.univ.image emb,
            (∑ f : α ⊕ β → κ, W f * star (W (f ∘ σ))).re := by
            rw [Finset.sum_image fun _ _ _ _ h => hemb h]
      _ ≤ ∑ σ : Equiv.Perm (α ⊕ β),
            (∑ f : α ⊕ β → κ, W f * star (W (f ∘ σ))).re := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun σ _ _ => ?_
            exact sum_symm_tensor_perm_nonneg U V hU_symm hV_symm σ
  have hpos :
      (0 : ℝ) < (((Fintype.card α).factorial : ℝ) * ((Fintype.card β).factorial : ℝ)) ^ 2 := by
    positivity
  exact le_of_mul_le_mul_left hineq hpos

/-- **Lieb's block permanent inequality (Lieb 1966, Theorem 1)** for any subset `S : Finset (Fin n)`
and complex positive semidefinite `A : Matrix (Fin n) (Fin n) ℂ`. -/
theorem permanent_block_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) (S : Finset (Fin n)) :
    (A.submatrix (Subtype.val : S → Fin n) Subtype.val).permanent.re *
      (A.submatrix (Subtype.val : (Sᶜ : Finset (Fin n)) → Fin n) Subtype.val).permanent.re ≤
    A.permanent.re := by
  let e : S ⊕ (Sᶜ : Finset (Fin n)) ≃ Fin n :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun i =>
        if h : i ∈ S then Sum.inl ⟨i, h⟩ else Sum.inr ⟨i, Finset.mem_compl.mpr h⟩
      left_inv := fun x => by
        cases x with
        | inl i => simp [i.property]
        | inr i =>
          have hnot : i.val ∉ S := Finset.mem_compl.mp i.property
          simp [hnot]
      right_inv := fun i => by
        by_cases h : i ∈ S <;> simp [h] }
  have h := permanent_sum_block_le (hA.submatrix e)
  have hL : (A.submatrix e e).submatrix Sum.inl Sum.inl =
      A.submatrix (Subtype.val : S → Fin n) Subtype.val := by
    ext i j; rfl
  have hR : (A.submatrix e e).submatrix Sum.inr Sum.inr =
      A.submatrix (Subtype.val : (Sᶜ : Finset (Fin n)) → Fin n) Subtype.val := by
    ext i j; rfl
  rw [hL, hR, permanent_submatrix_equiv e A] at h
  exact h

/-- **Lieb's block permanent inequality (Lieb 1966, Theorem 1)** in `(k + m)` block form. -/
theorem permanent_fin_add_block_le {k m : ℕ} {A : Matrix (Fin (k + m)) (Fin (k + m)) ℂ}
    (hA : A.PosSemidef) :
    (A.submatrix (Fin.castAdd m) (Fin.castAdd m)).permanent.re *
      (A.submatrix (Fin.natAdd k) (Fin.natAdd k)).permanent.re ≤
    A.permanent.re := by
  have h := permanent_sum_block_le (hA.submatrix finSumFinEquiv)
  have hL : (A.submatrix finSumFinEquiv finSumFinEquiv).submatrix Sum.inl Sum.inl =
      A.submatrix (Fin.castAdd m) (Fin.castAdd m) := by
    ext i j; simp [Matrix.submatrix_apply, finSumFinEquiv_apply_left]
  have hR : (A.submatrix finSumFinEquiv finSumFinEquiv).submatrix Sum.inr Sum.inr =
      A.submatrix (Fin.natAdd k) (Fin.natAdd k) := by
    ext i j; simp [Matrix.submatrix_apply, finSumFinEquiv_apply_right]
  rw [hL, hR, permanent_submatrix_equiv finSumFinEquiv A] at h
  exact h

/-- Diagonal product bound (Marcus–Newman): for any complex positive semidefinite matrix `A`,
the product of its diagonal entries is at most its permanent. -/
theorem prod_diag_le_permanent_of_posSemidef :
    ∀ {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}, A.PosSemidef →
      ∏ i : Fin n, (A i i).re ≤ A.permanent.re
  | 0, A, _ => by simp [Matrix.permanent_isEmpty]
  | n + 1, A, hA => by
    let e : Unit ⊕ Fin n ≃ Fin (n + 1) :=
      { toFun := Sum.elim (fun _ => 0) Fin.succ
        invFun := Fin.cases (Sum.inl ()) Sum.inr
        left_inv := fun x => by
          cases x with
          | inl u => cases u; simp
          | inr i => simp
        right_inv := fun i => Fin.cases (by simp) (fun j => by simp) i }
    have hblock := permanent_sum_block_le (hA.submatrix e)
    rw [permanent_submatrix_equiv e A] at hblock
    have hL : ((A.submatrix e e).submatrix Sum.inl Sum.inl).permanent = A 0 0 := by
      rw [Matrix.permanent_unique]
      rfl
    have hR : (A.submatrix e e).submatrix Sum.inr Sum.inr = A.submatrix Fin.succ Fin.succ := by
      ext i j; rfl
    rw [hL, hR] at hblock
    have h0 : 0 ≤ (A 0 0).re := by
      have hpos := permanent_nonneg_of_posSemidef (hA.submatrix (fun _ : Unit => (0 : Fin (n + 1))))
      simpa [Matrix.permanent_unique] using hpos
    have hih := prod_diag_le_permanent_of_posSemidef (hA.submatrix Fin.succ)
    rw [Fin.prod_univ_succ]
    exact (mul_le_mul_of_nonneg_left hih h0).trans hblock

/-- **Marcus–Newman inequality**: every complex positive semidefinite correlation matrix
(`A.PosSemidef` with unit diagonal `A i i = 1`) has `1 ≤ A.permanent.re`. -/
theorem one_le_permanent_of_corr {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) (hdiag : ∀ i : Fin n, A i i = 1) :
    1 ≤ A.permanent.re := by
  have h := prod_diag_le_permanent_of_posSemidef hA
  simpa [hdiag] using h

end LiebBlockPermanent

end Lieb
