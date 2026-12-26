/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Cauchy interlacing and the Good-Set integration engine

This file proves Cauchy eigenvalue interlacing for principal submatrices of complex Hermitian
matrices, the spectral-to-Frobenius inequalities it yields for correlation matrices, and an
abstract integration engine that turns the Good-Set differential inequality in `paper/paper.tex`
into the integrated permanent bounds there. The engine is stated for an arbitrary function `L`
with derivative `L'`, so it is independent of any permanent calculus.

## Main statements

* `exists_reQuadForm_le_eigenvalues₀`, `exists_submodule_eigenvalues₀_le_reQuadForm`: the two
  halves of the Courant–Fischer min-max principle.
* `cauchy_interlacing`: `α (k + |Gᶜ|) ≤ β k ≤ α k` for the sorted eigenvalues `α` of `A` and `β`
  of `A[G, G]`.
* `sum_lowerTail_le_card_compl_add`, `sum_midTail_le_card_compl_add`, `sum_upperTail_le`:
  lower-tail, mid-range, and upper-tail spectral sums bounded by `|Gᶜ|` and
  `‖A[G, G] - I‖_F² = frobOffDiagSq A G`.
* `goodSet_engine`, `goodSet_engine_upper`: integration of the Good-Set differential inequality,
  with the audited constants `47/2000` (certified by three explicit linear pieces) and
  `(1/12) log (1 + (8/1029)(L - 1))`.
* `lower_tail_of_goodSet`, `row_norm_frobenius_of_goodSet`, `upper_tail_discrete_of_goodSet`,
  `mid_range_interlacing_of_goodSet`: the four integrated Good-Set bounds.

## Implementation notes

Eigenvalues enter the integrated bounds through Mathlib's unsorted `IsHermitian.eigenvalues`;
spectral sums are permutation invariant, and `sum_eigenvalues_comp` transfers them to the sorted
`IsHermitian.eigenvalues₀` used for interlacing. The constant `47/2000` is certified without a
Riemann sum: on `[0, 1/5]`, `[1/5, 3/10]`, `[3/10, 2/5]` with `ε = 1/40, 1/30, 1/40` the
min-form integrand is bounded below by `s t` with `s = 3/5, 9/25, 1/8`, whose integral
`203/8000` exceeds `47/2000`.
-/

public section

open Matrix Finset
open scoped ComplexOrder

namespace Lieb

section Spectral

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The real Hermitian form `x ↦ Re (xᴴ A x)`. -/
@[expose] noncomputable def reQuadForm (A : Matrix ι ι ℂ) (x : ι → ℂ) : ℝ := (star x ⬝ᵥ (A *ᵥ x)).re

omit [DecidableEq ι] [DecidableEq κ] in
private theorem star_mulVec_dotProduct_mulVec (M : Matrix ι κ ℂ) (A : Matrix ι ι ℂ) (y : κ → ℂ) :
    star (M *ᵥ y) ⬝ᵥ (A *ᵥ (M *ᵥ y)) = star y ⬝ᵥ ((Mᴴ * A * M) *ᵥ y) := by
  simp only [← mulVec_mulVec, star_mulVec, dotProduct_mulVec]

omit [DecidableEq ι] in
private theorem re_star_dotProduct_self (x : ι → ℂ) : (star x ⬝ᵥ x).re = ∑ i, ‖x i‖ ^ 2 := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def, Complex.conj_mul']
  norm_cast

private theorem reQuadForm_diagonal (d : ι → ℝ) (w : ι → ℂ) :
    reQuadForm (diagonal fun i => (d i : ℂ)) w = ∑ i, d i * ‖w i‖ ^ 2 := by
  simp only [reQuadForm, dotProduct, mulVec_diagonal, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show star (w i) * ((d i : ℂ) * w i) = ((d i * ‖w i‖ ^ 2 : ℝ) : ℂ) by
    rw [Complex.star_def, mul_left_comm, Complex.conj_mul']; push_cast; ring, Complex.ofReal_re]

omit [DecidableEq ι] in
private theorem sum_norm_sq_mulVec_of_isometry (M : Matrix ι κ ℂ) (hM : Mᴴ * M = 1) (y : κ → ℂ) :
    ∑ i, ‖(M *ᵥ y) i‖ ^ 2 = ∑ i, ‖y i‖ ^ 2 := by
  classical
  have h := star_mulVec_dotProduct_mulVec M 1 y
  rw [one_mulVec, Matrix.mul_one, hM, one_mulVec] at h
  rw [← re_star_dotProduct_self, ← re_star_dotProduct_self, h]

namespace HermitianSpectral

variable {A : Matrix ι ι ℂ} (hA : A.IsHermitian)

/-- The unitary matrix of eigenvectors, as a plain matrix. -/
private noncomputable abbrev U : Matrix ι ι ℂ := (hA.eigenvectorUnitary : Matrix ι ι ℂ)

private theorem U_mul_conjTranspose : U hA * (U hA)ᴴ = 1 := by
  rw [← star_eq_conjTranspose]; exact Unitary.coe_mul_star_self _

private theorem conjTranspose_mul_U : (U hA)ᴴ * U hA = 1 := by
  rw [← star_eq_conjTranspose]; exact Unitary.coe_star_mul_self _

private theorem eq_U_mul : A = U hA * diagonal (fun i => (hA.eigenvalues i : ℂ)) * (U hA)ᴴ := by
  conv_lhs => rw [hA.spectral_theorem]
  simp [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def]

private theorem reQuadForm_U_mul_diagonal (d : ι → ℝ) (x : ι → ℂ) :
    reQuadForm (U hA * diagonal (fun i => (d i : ℂ)) * (U hA)ᴴ) x =
      ∑ i, d i * ‖((U hA)ᴴ *ᵥ x) i‖ ^ 2 := by
  rw [← reQuadForm_diagonal, reQuadForm, reQuadForm, star_mulVec_dotProduct_mulVec,
    conjTranspose_conjTranspose]

private theorem reQuadForm_eq_sum (x : ι → ℂ) :
    reQuadForm A x = ∑ i, hA.eigenvalues i * ‖((U hA)ᴴ *ᵥ x) i‖ ^ 2 := by
  rw [← reQuadForm_diagonal, reQuadForm, reQuadForm, star_mulVec_dotProduct_mulVec,
    conjTranspose_conjTranspose,
    ← eq_U_mul]

private theorem sum_norm_sq_coord (x : ι → ℂ) :
    ∑ i, ‖((U hA)ᴴ *ᵥ x) i‖ ^ 2 = ∑ i, ‖x i‖ ^ 2 :=
  sum_norm_sq_mulVec_of_isometry _ (by rw [conjTranspose_conjTranspose, U_mul_conjTranspose]) x

end HermitianSpectral

open HermitianSpectral

omit [DecidableEq ι] in
private theorem sum_norm_sq_pos {y : ι → ℂ} (hy : y ≠ 0) : 0 < ∑ i, ‖y i‖ ^ 2 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  have hi' : 0 < ‖y i‖ := norm_pos_iff.mpr (by simpa using hi)
  exact Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ _, pow_pos hi' 2⟩

/-- Vectors `x` whose coordinates `(V *ᵥ x) i` vanish for every `i ∈ S`. -/
private noncomputable def coordKer (V : Matrix ι ι ℂ) (S : Finset ι) : Submodule ℂ (ι → ℂ) :=
  LinearMap.ker ((LinearMap.funLeft ℂ ℂ (Subtype.val : S → ι)) ∘ₗ V.mulVecLin)

omit [DecidableEq ι] in
private theorem mem_coordKer {V : Matrix ι ι ℂ} {S : Finset ι} {x : ι → ℂ} :
    x ∈ coordKer V S ↔ ∀ i ∈ S, (V *ᵥ x) i = 0 := by
  simp [coordKer, funext_iff, LinearMap.funLeft_apply]

omit [DecidableEq ι] in
private theorem card_sub_le_finrank_coordKer (V : Matrix ι ι ℂ) (S : Finset ι) :
    Fintype.card ι - S.card ≤ Module.finrank ℂ (coordKer V S) := by
  set f := (LinearMap.funLeft ℂ ℂ (Subtype.val : S → ι)) ∘ₗ V.mulVecLin
  have h1 := LinearMap.finrank_range_add_finrank_ker f
  have h2 := Submodule.finrank_le (LinearMap.range f)
  rw [Module.finrank_fintype_fun_eq_card] at h1 h2
  simp only [Fintype.card_coe] at h2
  change _ ≤ Module.finrank ℂ (LinearMap.ker f)
  omega

section CourantFischer

variable {A : Matrix ι ι ℂ} (hA : A.IsHermitian)

/-- **Courant–Fischer, upper half.** Every subspace of dimension `> k` contains a nonzero vector
whose Rayleigh quotient is at most the `k`-th largest eigenvalue. -/
theorem exists_reQuadForm_le_eigenvalues₀ (k : Fin (Fintype.card ι))
    (V : Submodule ℂ (ι → ℂ))
    (hV : (k : ℕ) < Module.finrank ℂ V) :
    ∃ x ∈ V, x ≠ 0 ∧ reQuadForm A x ≤ hA.eigenvalues₀ k * ∑ i, ‖x i‖ ^ 2 := by
  set e : Fin (Fintype.card ι) ≃ ι := Fintype.equivOfCardEq (Fintype.card_fin _)
  set W := coordKer (U hA)ᴴ ((Finset.Iio k).map e.toEmbedding)
  have hW : _ ≤ Module.finrank ℂ W := card_sub_le_finrank_coordKer _ _
  rw [Finset.card_map, Fin.card_Iio] at hW
  have hne : V ⊓ W ≠ ⊥ := by
    intro h
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq V W
    have h2 := Submodule.finrank_le (V ⊔ W)
    rw [h, finrank_bot] at h1
    rw [Module.finrank_fintype_fun_eq_card] at h2
    omega
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨x, hx.1, hx0, ?_⟩
  rw [reQuadForm_eq_sum, ← sum_norm_sq_coord hA x, Finset.mul_sum]
  · refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : e.symm i < k
    · have : ((U hA)ᴴ *ᵥ x) i = 0 :=
        mem_coordKer.1 hx.2 i (Finset.mem_map.2 ⟨e.symm i, Finset.mem_Iio.2 hi, by simp⟩)
      simp [this]
    · exact mul_le_mul_of_nonneg_right (hA.eigenvalues₀_antitone (not_lt.1 hi)) (by positivity)

/-- **Courant–Fischer, lower half.** There is a subspace of dimension `≥ k + 1` on which the
Rayleigh quotient is at least the `k`-th largest eigenvalue. -/
theorem exists_submodule_eigenvalues₀_le_reQuadForm (k : Fin (Fintype.card ι)) :
    ∃ W : Submodule ℂ (ι → ℂ), (k : ℕ) + 1 ≤ Module.finrank ℂ W ∧
      ∀ x ∈ W, hA.eigenvalues₀ k * ∑ i, ‖x i‖ ^ 2 ≤ reQuadForm A x := by
  set e : Fin (Fintype.card ι) ≃ ι := Fintype.equivOfCardEq (Fintype.card_fin _)
  refine ⟨coordKer (U hA)ᴴ ((Finset.Ioi k).map e.toEmbedding), ?_, fun x hx => ?_⟩
  · have hW := card_sub_le_finrank_coordKer (U hA)ᴴ ((Finset.Ioi k).map e.toEmbedding)
    rw [Finset.card_map, Fin.card_Ioi] at hW
    have := k.isLt
    omega
  · rw [reQuadForm_eq_sum, ← sum_norm_sq_coord hA x, Finset.mul_sum]
    · refine Finset.sum_le_sum fun i _ => ?_
      by_cases hi : k < e.symm i
      · have : ((U hA)ᴴ *ᵥ x) i = 0 :=
          mem_coordKer.1 hx i (Finset.mem_map.2 ⟨e.symm i, Finset.mem_Ioi.2 hi, by simp⟩)
        simp [this]
      · exact mul_le_mul_of_nonneg_right (hA.eigenvalues₀_antitone (not_lt.1 hi)) (by positivity)

end CourantFischer

/-- Zero extension from the coordinates in `G` to all of `ι`, as a matrix. -/
private noncomputable def extMat (G : Finset ι) : Matrix ι G ℂ :=
  (1 : Matrix ι ι ℂ).submatrix id Subtype.val

private theorem extMat_conjTranspose_mul_mul (G : Finset ι) (A : Matrix ι ι ℂ) :
    (extMat G)ᴴ * A * extMat G = A.submatrix Subtype.val Subtype.val := by
  rw [extMat, conjTranspose_submatrix, conjTranspose_one, Matrix.mul_assoc]
  ext g h
  simp only [Matrix.mul_apply, submatrix_apply, id, Matrix.one_apply]
  simp

private theorem extMat_conjTranspose_mul_self (G : Finset ι) : (extMat G)ᴴ * extMat G = 1 := by
  have h := extMat_conjTranspose_mul_mul G 1
  rw [Matrix.mul_one] at h
  rw [h, submatrix_one _ Subtype.val_injective]

omit [Fintype ι] in
private theorem injective_extMat_mulVec [Finite ι] (G : Finset ι) :
    Function.Injective (extMat G).mulVecLin := by
  let _ := Fintype.ofFinite ι
  intro y z h
  have := congrArg (fun v => (extMat G)ᴴ *ᵥ v) h
  simpa [mulVec_mulVec, extMat_conjTranspose_mul_self] using this

private theorem reQuadForm_extMat (G : Finset ι) (A : Matrix ι ι ℂ) (y : G → ℂ) :
    reQuadForm A (extMat G *ᵥ y) = reQuadForm (A.submatrix Subtype.val Subtype.val) y := by
  rw [reQuadForm, reQuadForm, star_mulVec_dotProduct_mulVec, extMat_conjTranspose_mul_mul]

private theorem sum_norm_sq_extMat (G : Finset ι) (y : G → ℂ) :
    ∑ i, ‖(extMat G *ᵥ y) i‖ ^ 2 = ∑ i, ‖y i‖ ^ 2 :=
  sum_norm_sq_mulVec_of_isometry _ (extMat_conjTranspose_mul_self G) y

omit [DecidableEq ι] in
theorem card_coe_le (G : Finset ι) : Fintype.card G ≤ Fintype.card ι :=
  (Fintype.card_coe G).trans_le G.card_le_univ

theorem add_card_compl_lt {G : Finset ι} (k : Fin (Fintype.card G)) :
    (k : ℕ) + Gᶜ.card < Fintype.card ι := by
  have hk : (k : ℕ) < G.card := k.isLt.trans_eq (Fintype.card_coe G)
  have := G.card_le_univ
  have := Finset.card_compl G
  omega

/-- **Cauchy interlacing, upper half.** The `k`-th largest eigenvalue of a principal submatrix is
at most the `k`-th largest eigenvalue of the full Hermitian matrix. -/
theorem eigenvalues₀_submatrix_le {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (G : Finset ι)
    (k : Fin (Fintype.card G)) :
    (hA.submatrix (Subtype.val : G → ι)).eigenvalues₀ k ≤
      hA.eigenvalues₀ (Fin.castLE (card_coe_le G) k) := by
  set hB := hA.submatrix (Subtype.val : G → ι)
  obtain ⟨T, hTdim, hT⟩ := exists_submodule_eigenvalues₀_le_reQuadForm hB k
  obtain ⟨x, hxV, hx0, hx⟩ := exists_reQuadForm_le_eigenvalues₀ hA (Fin.castLE (card_coe_le G) k)
    (T.map (extMat G).mulVecLin) (by
      rw [← (Submodule.equivMapOfInjective _ (injective_extMat_mulVec G) T).finrank_eq]
      simp only [Fin.val_castLE]
      omega)
  obtain ⟨y, hyT, rfl⟩ := Submodule.mem_map.1 hxV
  have hy0 : y ≠ 0 := by rintro rfl; simp at hx0
  rw [mulVecLin_apply, reQuadForm_extMat, sum_norm_sq_extMat] at hx
  exact le_of_mul_le_mul_right ((hT y hyT).trans hx) (sum_norm_sq_pos hy0)

/-- **Cauchy interlacing, lower half.** Deleting the `m = |Gᶜ|` coordinates outside `G` lowers the
`k`-th largest eigenvalue by at most `m` positions: `α (k + m) ≤ β k`. -/
theorem eigenvalues₀_le_eigenvalues₀_submatrix {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (G : Finset ι) (k : Fin (Fintype.card G)) :
    hA.eigenvalues₀ ⟨k + Gᶜ.card, add_card_compl_lt k⟩ ≤
      (hA.submatrix (Subtype.val : G → ι)).eigenvalues₀ k := by
  set hB := hA.submatrix (Subtype.val : G → ι)
  obtain ⟨T, hTdim, hT⟩ :=
    exists_submodule_eigenvalues₀_le_reQuadForm hA ⟨k + Gᶜ.card, add_card_compl_lt k⟩
  set f := (extMat G).mulVecLin
  have hdim : (k : ℕ) < Module.finrank ℂ (T.comap f) := by
    have e1 : Module.finrank ℂ (T.comap f) = Module.finrank ℂ ↥(LinearMap.range f ⊓ T) := by
      rw [← Submodule.map_comap_eq]
      exact (Submodule.equivMapOfInjective _ (injective_extMat_mulVec G) (T.comap f)).finrank_eq
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range f) T
    have h2 := Submodule.finrank_le (LinearMap.range f ⊔ T)
    rw [LinearMap.finrank_range_of_inj (injective_extMat_mulVec G),
      Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h1
    rw [Module.finrank_fintype_fun_eq_card] at h2
    have := G.card_le_univ
    have := Finset.card_compl G
    have hk : (k : ℕ) < G.card := k.isLt.trans_eq (Fintype.card_coe G)
    have h3 : ((⟨k + Gᶜ.card, add_card_compl_lt k⟩ : Fin (Fintype.card ι)) : ℕ) =
      k + Gᶜ.card := rfl
    omega
  obtain ⟨y, hyV, hy0, hy⟩ := exists_reQuadForm_le_eigenvalues₀ hB k (T.comap f) hdim
  have hx := hT _ (Submodule.mem_comap.1 hyV)
  rw [mulVecLin_apply, reQuadForm_extMat, sum_norm_sq_extMat] at hx
  exact le_of_mul_le_mul_right (hx.trans hy) (sum_norm_sq_pos hy0)


/-- **Cauchy interlacing.** For a Hermitian `A` with sorted eigenvalues `α₀ ≥ α₁ ≥ ⋯` and any
`G` with `m = |Gᶜ|`, the sorted eigenvalues `β` of `A[G, G]` satisfy `α (k + m) ≤ β k ≤ α k`. -/
theorem cauchy_interlacing {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (G : Finset ι)
    (k : Fin (Fintype.card G)) :
    hA.eigenvalues₀ ⟨k + Gᶜ.card, add_card_compl_lt k⟩ ≤
        (hA.submatrix (Subtype.val : G → ι)).eigenvalues₀ k ∧
      (hA.submatrix (Subtype.val : G → ι)).eigenvalues₀ k ≤
        hA.eigenvalues₀ (Fin.castLE (card_coe_le G) k) :=
  ⟨eigenvalues₀_le_eigenvalues₀_submatrix hA G k, eigenvalues₀_submatrix_le hA G k⟩

/-! ### Frobenius identities -/

omit [DecidableEq ι] in
private theorem re_trace_conjTranspose_mul_self (C : Matrix ι ι ℂ) :
    (trace (Cᴴ * C)).re = ∑ i, ∑ j, ‖C i j‖ ^ 2 := by
  simp only [trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, Complex.re_sum,
    Complex.star_def, Complex.conj_mul']
  rw [Finset.sum_comm]
  norm_cast

private theorem sum_norm_sq_U_mul_diagonal (V : Matrix ι ι ℂ) (hV : Vᴴ * V = 1) (d : ι → ℝ) :
    ∑ i, ∑ j, ‖(V * diagonal (fun i => (d i : ℂ)) * Vᴴ) i j‖ ^ 2 = ∑ i, d i ^ 2 := by
  set D := diagonal fun i => (d i : ℂ)
  have hD : Dᴴ = D := by
    simp only [D, diagonal_conjTranspose]
    congr 1
    funext i
    simp
  rw [← re_trace_conjTranspose_mul_self]
  have : (V * D * Vᴴ)ᴴ * (V * D * Vᴴ) = V * (D * D) * Vᴴ := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hD]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Vᴴ V, hV, Matrix.one_mul]
  rw [this, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, hV, Matrix.mul_one,
    diagonal_mul_diagonal, trace_diagonal, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.ofReal_mul, Complex.ofReal_re, sq]

namespace HermitianSpectral

variable {A : Matrix ι ι ℂ} (hA : A.IsHermitian)

private theorem sub_one_eq_U_mul :
    A - 1 = U hA * diagonal (fun i => ((hA.eigenvalues i - 1 : ℝ) : ℂ)) * (U hA)ᴴ := by
  have h1 : (1 : Matrix ι ι ℂ) = U hA * 1 * (U hA)ᴴ := by
    rw [Matrix.mul_one, U_mul_conjTranspose]
  have h2 : diagonal (fun i => ((hA.eigenvalues i - 1 : ℝ) : ℂ)) =
      diagonal (fun i => (hA.eigenvalues i : ℂ)) - 1 := by
    rw [← diagonal_one, diagonal_sub]
    congr 1
    funext i
    push_cast
    rfl
  conv_lhs => rw [eq_U_mul hA, h1]
  rw [h2, Matrix.mul_sub, Matrix.sub_mul]

private theorem mul_self_eq_U_mul :
    A * A = U hA * diagonal (fun i => ((hA.eigenvalues i * hA.eigenvalues i : ℝ) : ℂ)) *
      (U hA)ᴴ := by
  have h := eq_U_mul hA
  calc A * A = (U hA * diagonal (fun i => (hA.eigenvalues i : ℂ)) * (U hA)ᴴ) *
        (U hA * diagonal (fun i => (hA.eigenvalues i : ℂ)) * (U hA)ᴴ) := by rw [← h]
    _ = _ := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (U hA)ᴴ (U hA), conjTranspose_mul_U, Matrix.one_mul,
        ← Matrix.mul_assoc (diagonal _) (diagonal _), diagonal_mul_diagonal]
      congr 3
      funext i
      push_cast
      rfl

/-- The squared Frobenius distance from the identity is the sum of squared eigenvalue
deviations. -/
private theorem sum_sq_eigenvalues_sub_one_aux :
    ∑ i, (hA.eigenvalues i - 1) ^ 2 = ∑ i, ∑ j, ‖(A - 1) i j‖ ^ 2 := by
  rw [sub_one_eq_U_mul hA, sum_norm_sq_U_mul_diagonal _ (conjTranspose_mul_U hA)]

end HermitianSpectral

/-- For a Hermitian matrix, `∑ (α_i - 1)² = ‖A - I‖_F²`. -/
theorem sum_sq_eigenvalues_sub_one {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    ∑ i, (hA.eigenvalues i - 1) ^ 2 = ∑ i, ∑ j, ‖(A - 1) i j‖ ^ 2 :=
  HermitianSpectral.sum_sq_eigenvalues_sub_one_aux hA

theorem sum_eigenvalues_comp {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    ∑ i, f (hA.eigenvalues i) = ∑ k, f (hA.eigenvalues₀ k) :=
  Equiv.sum_comp (Fintype.equivOfCardEq (Fintype.card_fin _)).symm fun k => f (hA.eigenvalues₀ k)

theorem eigenvalues₀_nonneg {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (k : Fin (Fintype.card ι)) :
    0 ≤ hA.1.eigenvalues₀ k := by
  have h := hA.eigenvalues_nonneg ((Fintype.equivOfCardEq (Fintype.card_fin _)) k)
  simpa [IsHermitian.eigenvalues] using h

end Spectral

/-! ### Off-diagonal Frobenius masses -/

section Frobenius

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `frobOffDiagSq A G = ∑_{i ≠ j ∈ G} |A i j|²`, the squared Frobenius norm of the off-diagonal
part of the principal submatrix `A[G, G]`. For a correlation matrix this is
`‖A[G, G] - I_{|G|}‖_F²`. -/
@[expose] noncomputable def frobOffDiagSq (A : Matrix ι ι ℂ) (G : Finset ι) : ℝ :=
  ∑ i ∈ G, ∑ j ∈ G, if i = j then 0 else ‖A i j‖ ^ 2

/-- The off-diagonal squared row norm `∑_{j ≠ i} |A i j|²`. -/
@[expose] noncomputable def rowOffDiagSq (A : Matrix ι ι ℂ) (i : ι) : ℝ :=
  ∑ j, if i = j then 0 else ‖A i j‖ ^ 2

/-- `R_max = max_i ∑_{j ≠ i} |A i j|²` (equal to `0` for the empty index type). -/
@[expose] noncomputable def rowOffDiagSqMax (A : Matrix ι ι ℂ) : ℝ :=
  ⨆ i, rowOffDiagSq A i

omit [Fintype ι] in
theorem frobOffDiagSq_nonneg (A : Matrix ι ι ℂ) (G : Finset ι) : 0 ≤ frobOffDiagSq A G :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity

theorem frobOffDiagSq_univ (A : Matrix ι ι ℂ) :
    frobOffDiagSq A Finset.univ = ∑ i, rowOffDiagSq A i := rfl

theorem rowOffDiagSq_le_rowOffDiagSqMax (A : Matrix ι ι ℂ) (i : ι) :
    rowOffDiagSq A i ≤ rowOffDiagSqMax A :=
  le_ciSup (Set.finite_range _).bddAbove i

omit [Fintype ι] in
/-- For a matrix with unit diagonal, `‖A[G, G] - I‖_F² = frobOffDiagSq A G`. -/
theorem sum_norm_sq_submatrix_sub_one {A : Matrix ι ι ℂ} (hdiag : ∀ i, A i i = 1)
    (G : Finset ι) :
    ∑ g : G, ∑ h : G, ‖(A.submatrix (Subtype.val : G → ι) Subtype.val - 1) g h‖ ^ 2 =
      frobOffDiagSq A G := by
  rw [frobOffDiagSq, ← Finset.sum_coe_sort G]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← Finset.sum_coe_sort G]
  refine Finset.sum_congr rfl fun h _ => ?_
  by_cases hgh : g = h
  · subst hgh
    simp [hdiag]
  · have : (g : ι) ≠ h := fun e => hgh (Subtype.ext e)
    simp [Matrix.one_apply_ne hgh, this]

omit [Fintype ι] in
/-- For a Hermitian matrix with unit diagonal, the eigenvalues `β` of `A[G, G]` satisfy
`∑ (β - 1)² = frobOffDiagSq A G`. -/
theorem sum_sq_eigenvalues_submatrix_sub_one {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (hdiag : ∀ i, A i i = 1) (G : Finset ι) :
    ∑ g, ((hA.submatrix (Subtype.val : G → ι)).eigenvalues g - 1) ^ 2 = frobOffDiagSq A G := by
  rw [sum_sq_eigenvalues_sub_one, sum_norm_sq_submatrix_sub_one hdiag]

end Frobenius


/-! ### Spectral-to-Frobenius bounds via interlacing -/

section TailBounds

private theorem sum_fin_le_of_le_prefix {d c : ℕ} (hc : c ≤ d) (u : Fin d → ℝ) (v : Fin c → ℝ)
    (B : ℝ)
    (huv : ∀ (k : Fin c) (hk : (k : ℕ) < d), u ⟨k, hk⟩ ≤ v k) (hB : ∀ k, u k ≤ B) :
    ∑ k, u k ≤ ((d - c : ℕ) : ℝ) * B + ∑ k, v k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hc
  rw [Fin.sum_univ_add, Nat.add_sub_cancel_left]
  have h1 : ∑ i : Fin c, u (Fin.castAdd m i) ≤ ∑ k, v k :=
    Finset.sum_le_sum fun i _ => huv i _
  have h2 : ∑ i : Fin m, u (Fin.natAdd c i) ≤ m * B := by
    calc _ ≤ ∑ _i : Fin m, B := Finset.sum_le_sum fun i _ => hB _
      _ = m * B := by simp
  linarith

private theorem sum_fin_le_of_le_suffix {d c m : ℕ} (hd : m + c = d) (u : Fin d → ℝ) (v : Fin c → ℝ)
    (B : ℝ) (huv : ∀ (k : Fin c) (hk : m + k < d), u ⟨m + k, hk⟩ ≤ v k) (hB : ∀ k, u k ≤ B) :
    ∑ k, u k ≤ (m : ℝ) * B + ∑ k, v k := by
  subst hd
  rw [Fin.sum_univ_add]
  have h1 : ∑ i : Fin c, u (Fin.natAdd m i) ≤ ∑ k, v k :=
    Finset.sum_le_sum fun i _ => huv i _
  have h2 : ∑ i : Fin m, u (Fin.castAdd c i) ≤ m * B := by
    calc _ ≤ ∑ _i : Fin m, B := Finset.sum_le_sum fun i _ => hB _
      _ = m * B := by simp
  linarith

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Lower-tail interlacing bound.** For a positive semidefinite `A` and any `G`,
`∑_{α_j < 1} (1 - α_j)² ≤ |Gᶜ| + ∑ (β - 1)²`, where `β` are the eigenvalues of `A[G, G]`. -/
theorem sum_lowerTail_le_card_compl_add {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (G : Finset ι) :
    ∑ i, (if hA.1.eigenvalues i < 1 then (1 - hA.1.eigenvalues i) ^ 2 else 0) ≤
      (Gᶜ.card : ℝ) + ∑ g, ((hA.1.submatrix (Subtype.val : G → ι)).eigenvalues g - 1) ^ 2 := by
  rw [sum_eigenvalues_comp hA.1 (fun x => if x < 1 then (1 - x) ^ 2 else 0),
    sum_eigenvalues_comp (hA.1.submatrix _) (fun x => (x - 1) ^ 2)]
  have hcard : ((Fintype.card ι - Fintype.card G : ℕ) : ℝ) = (Gᶜ.card : ℝ) := by
    rw [Finset.card_compl, Fintype.card_coe]
  rw [← hcard, ← mul_one ((Fintype.card ι - Fintype.card G : ℕ) : ℝ)]
  refine sum_fin_le_of_le_prefix (card_coe_le G) _ _ 1 (fun k hk => ?_) (fun k => ?_)
  · have h := eigenvalues₀_submatrix_le hA.1 G k
    have he : (Fin.castLE (card_coe_le G) k) = ⟨k, hk⟩ := rfl
    rw [he] at h
    split_ifs with h1
    · nlinarith
    · positivity
  · have h0 := eigenvalues₀_nonneg hA k
    split_ifs with h1
    · nlinarith
    · norm_num

/-- **Mid-range interlacing bound** (upper side). For a Hermitian `A`, any `G`, and any `M`,
`∑_{1 < α_j ≤ M} (α_j - 1)² ≤ (M - 1)² |Gᶜ| + ∑ (β - 1)²`. -/
theorem sum_midTail_le_card_compl_add {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (G : Finset ι)
    (M : ℝ) :
    ∑ i, (if 1 < hA.eigenvalues i ∧ hA.eigenvalues i ≤ M then (hA.eigenvalues i - 1) ^ 2
      else 0) ≤
      (M - 1) ^ 2 * Gᶜ.card +
        ∑ g, ((hA.submatrix (Subtype.val : G → ι)).eigenvalues g - 1) ^ 2 := by
  rw [sum_eigenvalues_comp hA (fun x => if 1 < x ∧ x ≤ M then (x - 1) ^ 2 else 0),
    sum_eigenvalues_comp (hA.submatrix _) (fun x => (x - 1) ^ 2), mul_comm]
  have hd : Gᶜ.card + Fintype.card G = Fintype.card ι := by
    rw [Finset.card_compl, Fintype.card_coe]
    have := G.card_le_univ
    omega
  refine sum_fin_le_of_le_suffix hd _ _ _ (fun k hk => ?_) (fun k => ?_)
  · have h := eigenvalues₀_le_eigenvalues₀_submatrix hA G k
    have he : (⟨k + Gᶜ.card, add_card_compl_lt k⟩ : Fin (Fintype.card ι)) =
        ⟨Gᶜ.card + k, hk⟩ := Fin.ext (Nat.add_comm _ _)
    rw [he] at h
    split_ifs with h1
    · nlinarith [h1.1]
    · positivity
  · split_ifs with h1
    · nlinarith [h1.1, h1.2]
    · positivity

end TailBounds


/-! ### Upper-tail bound via the Loewner block inequality -/

section UpperTail

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [Fintype ι] in
private theorem extMat_mulVec_apply (G : Finset ι) (y : G → ℂ) (i : ι) :
    (extMat G *ᵥ y) i = if h : i ∈ G then y ⟨i, h⟩ else 0 := by
  simp only [extMat, mulVec, dotProduct, submatrix_apply, id, Matrix.one_apply]
  split_ifs with h
  · rw [Fintype.sum_eq_single ⟨i, h⟩]
    · simp
    · intro g hg
      have : i ≠ g := fun e => hg (Subtype.ext e.symm)
      simp [this]
  · refine Finset.sum_eq_zero fun g _ => ?_
    have : i ≠ g := fun e => h (e ▸ g.property)
    simp [this]

private theorem extMat_conjTranspose_mulVec_apply (G : Finset ι) (x : ι → ℂ) (g : G) :
    ((extMat G)ᴴ *ᵥ x) g = x g := by
  rw [extMat, conjTranspose_submatrix, conjTranspose_one]
  simp [mulVec, dotProduct, Matrix.one_apply]

private theorem extMat_add_extMat_compl (G : Finset ι) (x : ι → ℂ) :
    extMat G *ᵥ ((extMat G)ᴴ *ᵥ x) + extMat Gᶜ *ᵥ ((extMat Gᶜ)ᴴ *ᵥ x) = x := by
  funext i
  simp only [Pi.add_apply, extMat_mulVec_apply, extMat_conjTranspose_mulVec_apply]
  by_cases h : i ∈ G
  · simp [h]
  · simp [h]

private theorem sum_norm_sq_split (G : Finset ι) (x : ι → ℂ) :
    ∑ i, ‖x i‖ ^ 2 =
      ∑ g, ‖((extMat G)ᴴ *ᵥ x) g‖ ^ 2 + ∑ s, ‖((extMat Gᶜ)ᴴ *ᵥ x) s‖ ^ 2 := by
  simp only [extMat_conjTranspose_mulVec_apply]
  rw [Finset.sum_coe_sort G (fun i => ‖x i‖ ^ 2), Finset.sum_coe_sort Gᶜ (fun i => ‖x i‖ ^ 2),
    Finset.sum_add_sum_compl]

omit [DecidableEq ι] in
/-- The `θ = 1` Loewner block bound `A ≼ 2 A[G,G] ⊕ 2 A[Gᶜ,Gᶜ]`, in parallelogram form. -/
private theorem reQuadForm_add_le {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (a b : ι → ℂ) :
    reQuadForm A (a + b) ≤ 2 * reQuadForm A a + 2 * reQuadForm A b := by
  have h0 : 0 ≤ reQuadForm A (a - b) := hA.re_dotProduct_nonneg (a - b)
  have : reQuadForm A (a + b) + reQuadForm A (a - b) = 2 * reQuadForm A a + 2 * reQuadForm A b := by
    simp only [reQuadForm, star_add, star_sub, mulVec_add, mulVec_sub, add_dotProduct,
      dotProduct_add, sub_dotProduct, dotProduct_sub, Complex.add_re, Complex.sub_re]
    ring
  linarith

private theorem sum_norm_sq_single (j : ι) : ∑ i, ‖(Pi.single j (1 : ℂ) : ι → ℂ) i‖ ^ 2 = 1 := by
  rw [Fintype.sum_eq_single j (fun i hi => by simp [hi])]
  simp

namespace HermitianSpectral

variable {A : Matrix ι ι ℂ} (hA : A.IsHermitian)

private theorem conjTranspose_U_mulVec_U_mulVec_single (j : ι) :
    (U hA)ᴴ *ᵥ (U hA *ᵥ Pi.single j 1) = Pi.single j 1 := by
  rw [mulVec_mulVec, conjTranspose_mul_U, one_mulVec]

private theorem reQuadForm_U_mulVec_single (j : ι) :
    reQuadForm A (U hA *ᵥ Pi.single j 1) = hA.eigenvalues j := by
  rw [reQuadForm_eq_sum hA, conjTranspose_U_mulVec_U_mulVec_single,
    Fintype.sum_eq_single j (fun i hi => by simp [hi])]
  simp

private theorem sum_norm_sq_U_mulVec_single (j : ι) : ∑ i, ‖(U hA *ᵥ Pi.single j 1) i‖ ^ 2 = 1 := by
  rw [← sum_norm_sq_coord hA, conjTranspose_U_mulVec_U_mulVec_single, sum_norm_sq_single]

/-- Parseval's identity for the eigenvector columns. -/
private theorem sum_norm_sq_dotProduct_U_mulVec_single (x : ι → ℂ) :
    ∑ j, ‖star x ⬝ᵥ (U hA *ᵥ Pi.single j 1)‖ ^ 2 = ∑ i, ‖x i‖ ^ 2 := by
  rw [← sum_norm_sq_coord hA x]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dotProduct_mulVec, dotProduct_single, mul_one, ← conjTranspose_conjTranspose (U hA),
    ← star_mulVec, conjTranspose_conjTranspose, Pi.star_apply, norm_star]

private theorem coord_eq_star_dotProduct (y : ι → ℂ) (i : ι) :
    ((U hA)ᴴ *ᵥ y) i = star (U hA *ᵥ Pi.single i 1) ⬝ᵥ y := by
  rw [star_mulVec, ← dotProduct_mulVec]
  simp [single_dotProduct]

end HermitianSpectral

open HermitianSpectral

/-- A Bessel-type trace bound: for a Hermitian `B` and a family `y j` satisfying Bessel's
inequality, `∑_j (c ⟪y_j, B y_j⟫ - M₀ ‖y_j‖²) ≤ ∑_i (c ν_i - M₀)₊`. -/
private theorem sum_reQuadForm_sub_le_sum_max {B : Matrix κ κ ℂ} (hB : B.IsHermitian) (c M₀ : ℝ)
    {J : Type*} (s : Finset J) (y : J → κ → ℂ)
    (hbessel : ∀ z : κ → ℂ, ∑ j ∈ s, ‖star z ⬝ᵥ y j‖ ^ 2 ≤ ∑ a, ‖z a‖ ^ 2) :
    ∑ j ∈ s, (c * reQuadForm B (y j) - M₀ * ∑ a, ‖y j a‖ ^ 2) ≤
      ∑ i, max (c * hB.eigenvalues i - M₀) 0 := by
  have key : ∀ j, c * reQuadForm B (y j) - M₀ * ∑ a, ‖y j a‖ ^ 2 ≤
      ∑ i, max (c * hB.eigenvalues i - M₀) 0 * ‖((U hB)ᴴ *ᵥ y j) i‖ ^ 2 := by
    intro j
    rw [reQuadForm_eq_sum hB, ← sum_norm_sq_coord hB (y j), Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_assoc, ← sub_mul]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hcol : ∀ i, ∑ j ∈ s, ‖((U hB)ᴴ *ᵥ y j) i‖ ^ 2 ≤ 1 := by
    intro i
    simp_rw [coord_eq_star_dotProduct hB]
    exact (hbessel _).trans (sum_norm_sq_U_mulVec_single hB i).le
  calc ∑ j ∈ s, (c * reQuadForm B (y j) - M₀ * ∑ a, ‖y j a‖ ^ 2)
      ≤ ∑ j ∈ s, ∑ i, max (c * hB.eigenvalues i - M₀) 0 * ‖((U hB)ᴴ *ᵥ y j) i‖ ^ 2 :=
        Finset.sum_le_sum fun j _ => key j
    _ = ∑ i, max (c * hB.eigenvalues i - M₀) 0 * ∑ j ∈ s, ‖((U hB)ᴴ *ᵥ y j) i‖ ^ 2 := by
        rw [Finset.sum_comm]
        simp_rw [Finset.mul_sum]
    _ ≤ ∑ i, max (c * hB.eigenvalues i - M₀) 0 * 1 :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hcol i) (le_max_right _ _)
    _ = _ := by simp

/-- Bessel's inequality for the restrictions to `G` of an orthonormal eigenbasis. -/
private theorem bessel_restrict {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (G : Finset ι)
    (s : Finset ι)
    (z : G → ℂ) :
    ∑ j ∈ s, ‖star z ⬝ᵥ ((extMat G)ᴴ *ᵥ (U hA *ᵥ Pi.single j 1))‖ ^ 2 ≤ ∑ a, ‖z a‖ ^ 2 := by
  have hrw : ∀ w : ι → ℂ, star z ⬝ᵥ ((extMat G)ᴴ *ᵥ w) = star (extMat G *ᵥ z) ⬝ᵥ w := by
    intro w
    rw [dotProduct_mulVec, star_mulVec]
  simp_rw [hrw]
  calc _ ≤ ∑ j, ‖star (extMat G *ᵥ z) ⬝ᵥ (U hA *ᵥ Pi.single j 1)‖ ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity
    _ = _ := by rw [sum_norm_sq_dotProduct_U_mulVec_single, sum_norm_sq_extMat]

private theorem max_two_mul_sub_le (β L : ℝ) (hL : 1 < L) :
    max (2 * β - 2 * L) 0 ≤ (β - 1) ^ 2 / (2 * (L - 1)) := by
  rw [le_div_iff₀ (by linarith)]
  rcases le_total (2 * β - 2 * L) 0 with h | h
  · rw [max_eq_right h, zero_mul]
    positivity
  · rw [max_eq_left h]
    nlinarith [sq_nonneg (β - 2 * L + 1)]

/-- **Upper-tail spectral bound**. For a positive
semidefinite correlation matrix `A`, any `G`, and any `L > 1`,
`∑_{α_j > 2L} (α_j - 2L) ≤ 2 |Gᶜ| + ‖A[G, G] - I‖_F² / (2 (L - 1))`. -/
theorem sum_upperTail_le {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (hdiag : ∀ i, A i i = 1)
    (G : Finset ι) {L : ℝ} (hL : 1 < L) :
    ∑ i, (if 2 * L < hA.1.eigenvalues i then hA.1.eigenvalues i - 2 * L else 0) ≤
      2 * (Gᶜ.card : ℝ) + frobOffDiagSq A G / (2 * (L - 1)) := by
  set hH := hA.1
  set u : ι → ι → ℂ := fun j => U hH *ᵥ Pi.single j 1
  set J := Finset.univ.filter fun i => 2 * L < hH.eigenvalues i
  set yG : ι → G → ℂ := fun j => (extMat G)ᴴ *ᵥ u j
  set yS : ι → (Gᶜ : Finset ι) → ℂ := fun j => (extMat Gᶜ)ᴴ *ᵥ u j
  set AG := A.submatrix (Subtype.val : G → ι) Subtype.val
  set AS := A.submatrix (Subtype.val : (Gᶜ : Finset ι) → ι) Subtype.val
  have hj : ∀ j, hH.eigenvalues j - 2 * L ≤
      (2 * reQuadForm AG (yG j) - 2 * L * ∑ g, ‖yG j g‖ ^ 2) +
        (2 * reQuadForm AS (yS j) - 2 * L * ∑ s, ‖yS j s‖ ^ 2) := by
    intro j
    have h1 := reQuadForm_add_le hA (extMat G *ᵥ yG j) (extMat Gᶜ *ᵥ yS j)
    rw [extMat_add_extMat_compl, reQuadForm_extMat, reQuadForm_extMat,
      reQuadForm_U_mulVec_single] at h1
    have h2 := sum_norm_sq_split G (u j)
    rw [sum_norm_sq_U_mulVec_single] at h2
    nlinarith
  have hG := sum_reQuadForm_sub_le_sum_max (hH.submatrix (Subtype.val : G → ι)) 2 (2 * L) J yG
    (bessel_restrict hH G J)
  have hS := sum_reQuadForm_sub_le_sum_max (hH.submatrix (Subtype.val : (Gᶜ : Finset ι) → ι)) 2
    (2 * L) J yS (bessel_restrict hH Gᶜ J)
  have hG' : ∑ g, max (2 * (hH.submatrix (Subtype.val : G → ι)).eigenvalues g - 2 * L) 0 ≤
      frobOffDiagSq A G / (2 * (L - 1)) := by
    rw [← sum_sq_eigenvalues_submatrix_sub_one hH hdiag G, Finset.sum_div]
    exact Finset.sum_le_sum fun g _ => max_two_mul_sub_le _ _ hL
  have hS' : ∑ s, max (2 * (hH.submatrix (Subtype.val : (Gᶜ : Finset ι) → ι)).eigenvalues s -
      2 * L) 0 ≤ 2 * (Gᶜ.card : ℝ) := by
    set hHS := hH.submatrix (Subtype.val : (Gᶜ : Finset ι) → ι)
    have hnn : ∀ s, 0 ≤ hHS.eigenvalues s := fun s => (hA.submatrix _).eigenvalues_nonneg s
    have htr : ∑ s, hHS.eigenvalues s = (Gᶜ.card : ℝ) := by
      have h := hHS.trace_eq_sum_eigenvalues
      have h' : AS.trace = ((Gᶜ.card : ℕ) : ℂ) := by
        simp only [AS, trace, diag_apply, submatrix_apply, hdiag, Finset.sum_const,
          Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_one]
      rw [h'] at h
      have := congrArg Complex.re h
      simpa [Complex.re_sum] using this.symm
    calc _ ≤ ∑ s, 2 * hHS.eigenvalues s :=
          Finset.sum_le_sum fun s _ => max_le (by linarith [hnn s]) (by linarith [hnn s])
      _ = _ := by rw [← Finset.mul_sum, htr]
  rw [← Finset.sum_filter]
  calc ∑ j ∈ J, (hH.eigenvalues j - 2 * L)
      ≤ ∑ j ∈ J, ((2 * reQuadForm AG (yG j) - 2 * L * ∑ g, ‖yG j g‖ ^ 2) +
        (2 * reQuadForm AS (yS j) - 2 * L * ∑ s, ‖yS j s‖ ^ 2)) :=
        Finset.sum_le_sum fun j _ => hj j
    _ = _ := Finset.sum_add_distrib
    _ ≤ _ := add_le_add (hG.trans hG') (hS.trans hS')
    _ = _ := add_comm _ _

end UpperTail


/-! ### The Good-Set integration engine -/

section GoodSetEngine

open Set

/-- `γ(t, ε) = (1 - t)⁻¹ (2 - 2ε - (1 - t)⁻¹)`, the two-deletion lower bound
in `paper/paper.tex`. -/
@[expose] noncomputable def goodSetGamma (t ε : ℝ) : ℝ := (1 - t)⁻¹ * (2 - 2 * ε - (1 - t)⁻¹)

theorem goodSetGamma_anti {t b ε : ℝ} (ht : 0 ≤ t) (htb : t ≤ b) (hb : b < 1) (hε : 0 ≤ ε) :
    goodSetGamma b ε ≤ goodSetGamma t ε := by
  unfold goodSetGamma
  have hu : 1 ≤ (1 - t)⁻¹ := (one_le_inv₀ (by linarith)).2 (by linarith)
  have huv : (1 - t)⁻¹ ≤ (1 - b)⁻¹ := inv_anti₀ (by linarith) (by linarith)
  nlinarith [mul_nonneg (sub_nonneg.2 huv)
    (show 0 ≤ (1 - t)⁻¹ + (1 - b)⁻¹ - 2 + 2 * ε by linarith)]

/-- Mean-value comparison: if `g' ≤ f'` on `(a, b)`, then `g b - g a ≤ f b - f a`. -/
private theorem sub_le_sub_of_hasDerivAt {f g f' g' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hf' : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t) (hg' : ∀ t ∈ Ioo a b, HasDerivAt g (g' t) t)
    (hle : ∀ t ∈ Ioo a b, g' t ≤ f' t) : g b - g a ≤ f b - f a := by
  have hmono : MonotoneOn (fun t => f t - g t) (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b) (hf.sub hg)
    · rw [interior_Icc]
      intro t ht
      exact ((hf' t ht).sub (hg' t ht)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [((hf' t ht).sub (hg' t ht)).deriv]
      linarith [hle t ht]
  have := hmono ⟨le_refl a, hab⟩ ⟨hab, le_refl b⟩ hab
  simp only at this
  linarith

private theorem hasDerivAt_mul_sq_div_two (c t : ℝ) :
    HasDerivAt (fun t => c * t ^ 2 / 2) (c * t) t := by
  have := ((hasDerivAt_pow 2 t).const_mul c).div_const 2
  convert this using 1
  push_cast
  ring

variable {β : Type*} {X Y : β → ℝ} {L L' : ℝ → ℝ}

private theorem le_of_deriv_nonneg (hcont : ContinuousOn L (Icc 0 1))
    (hderiv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt L (L' t) t)
    (hnonneg : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ L' t) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    L a ≤ L b := by
  have := sub_le_sub_of_hasDerivAt (g := fun _ => (0 : ℝ)) (g' := fun _ => 0) hab
    (hcont.mono (Icc_subset_Icc ha hb)) continuousOn_const
    (fun t ht => hderiv t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    (fun t _ => hasDerivAt_const t 0)
    (fun t ht => hnonneg t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  linarith

/-- One linear piece of the Good-Set integration: on `[a, b] ⊆ [0, 1/2]` with a fixed `ε`, the
differential inequality yields `L' t ≥ s t T`, which integrates to `s T (b² - a²) / 2`. -/
private theorem goodSet_linear_piece {T : ℝ} (hcont : ContinuousOn L (Icc 0 1))
    (hderiv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt L (L' t) t)
    (hgood : ∀ t ∈ Ioo (0 : ℝ) (1 / 2), ∀ ε > 0, 0 < goodSetGamma t ε →
      ∃ G, ε / t * X G + t * (1 - t) * goodSetGamma t ε ^ 2 * Y G ≤ L' t)
    (hX : ∀ G, 0 ≤ X G) (hY : ∀ G, 0 ≤ Y G) (hT : ∀ G, T ≤ X G + Y G)
    {a b ε s : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1 / 2) (hε : 0 < ε)
    (hγ : 0 < goodSetGamma b ε) (hs0 : 0 ≤ s) (hs1 : s * b ^ 2 ≤ ε)
    (hs2 : s ≤ (1 - b) * goodSetGamma b ε ^ 2) :
    s * T * b ^ 2 / 2 - s * T * a ^ 2 / 2 ≤ L b - L a := by
  refine sub_le_sub_of_hasDerivAt (g := fun t => s * T * t ^ 2 / 2) (g' := fun t => s * T * t)
    hab (hcont.mono (Icc_subset_Icc ha (by linarith))) (by fun_prop)
    (fun t ht => hderiv t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    (fun t _ => hasDerivAt_mul_sq_div_two (s * T) t) (fun t ht => ?_)
  have ht0 : 0 < t := by linarith [ht.1]
  have htb : t ≤ b := ht.2.le
  have hγt : goodSetGamma b ε ≤ goodSetGamma t ε :=
    goodSetGamma_anti ht0.le htb (by linarith) hε.le
  obtain ⟨G, hG⟩ := hgood t ⟨ht0, by linarith [ht.2]⟩ ε hε (hγ.trans_le hγt)
  have c1 : s * t ≤ ε / t := by
    rw [le_div_iff₀ ht0]
    nlinarith [mul_le_mul htb htb ht0.le (by linarith)]
  have c2 : s * t ≤ t * (1 - t) * goodSetGamma t ε ^ 2 := by
    have h1 : (1 - b) * goodSetGamma b ε ^ 2 ≤ (1 - t) * goodSetGamma t ε ^ 2 :=
      mul_le_mul (by linarith) (pow_le_pow_left₀ hγ.le hγt 2) (by positivity) (by linarith)
    nlinarith
  calc s * T * t = s * t * T := by ring
    _ ≤ s * t * (X G + Y G) := mul_le_mul_of_nonneg_left (hT G) (by positivity)
    _ = s * t * X G + s * t * Y G := by ring
    _ ≤ ε / t * X G + t * (1 - t) * goodSetGamma t ε ^ 2 * Y G :=
        add_le_add (mul_le_mul_of_nonneg_right c1 (hX G)) (mul_le_mul_of_nonneg_right c2 (hY G))
    _ ≤ L' t := hG

/-- **Good-Set integration engine with the audited constant `47/2000`.** If `T ≤ X G + Y G` for
every `G`, then `(47/2000) T ≤ L 1`. The three linear pieces `[0, 1/5]`, `[1/5, 3/10]`,
`[3/10, 2/5]` (with `ε = 1/40, 1/30, 1/40`) certify `∫ ≥ 203/8000 > 47/2000`. -/
theorem goodSet_engine {T : ℝ} (hL0 : L 0 = 0) (hcont : ContinuousOn L (Icc 0 1))
    (hderiv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt L (L' t) t)
    (hnonneg : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ L' t)
    (hgood : ∀ t ∈ Ioo (0 : ℝ) (1 / 2), ∀ ε > 0, 0 < goodSetGamma t ε →
      ∃ G, ε / t * X G + t * (1 - t) * goodSetGamma t ε ^ 2 * Y G ≤ L' t)
    (hX : ∀ G, 0 ≤ X G) (hY : ∀ G, 0 ≤ Y G) (hT : ∀ G, T ≤ X G + Y G) :
    (47 / 2000 : ℝ) * T ≤ L 1 := by
  have hL1 : L (2 / 5) ≤ L 1 := le_of_deriv_nonneg hcont hderiv hnonneg (by norm_num)
    (by norm_num) le_rfl
  have hL01 : L 0 ≤ L (2 / 5) := le_of_deriv_nonneg hcont hderiv hnonneg le_rfl
    (by norm_num) (by norm_num)
  rcases lt_or_ge T 0 with hT0 | hT0
  · nlinarith
  have p1 := goodSet_linear_piece hcont hderiv hgood hX hY hT (a := 0) (b := 1 / 5)
    (ε := 1 / 40) (s := 3 / 5) le_rfl (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [goodSetGamma]) (by norm_num) (by norm_num) (by norm_num [goodSetGamma])
  have p2 := goodSet_linear_piece hcont hderiv hgood hX hY hT (a := 1 / 5) (b := 3 / 10)
    (ε := 1 / 30) (s := 9 / 25) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [goodSetGamma]) (by norm_num) (by norm_num) (by norm_num [goodSetGamma])
  have p3 := goodSet_linear_piece hcont hderiv hgood hX hY hT (a := 3 / 10) (b := 2 / 5)
    (ε := 1 / 40) (s := 1 / 8) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [goodSetGamma]) (by norm_num) (by norm_num) (by norm_num [goodSetGamma])
  linarith


/-- **Good-Set upper-tail engine**. If
`T ≥ 0` and `T ≤ 2 X G + Y G / (2 (L_thr - 1))` for every `G`, then
`(1/12) log (1 + (8/1029) (L_thr - 1)) T ≤ L 1`. -/
theorem goodSet_engine_upper {T Lt : ℝ} (hL0 : L 0 = 0) (hcont : ContinuousOn L (Icc 0 1))
    (hderiv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt L (L' t) t)
    (hnonneg : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ L' t)
    (hgood : ∀ t ∈ Ioo (0 : ℝ) (1 / 2), ∀ ε > 0, 0 < goodSetGamma t ε →
      ∃ G, ε / t * X G + t * (1 - t) * goodSetGamma t ε ^ 2 * Y G ≤ L' t)
    (hX : ∀ G, 0 ≤ X G) (hY : ∀ G, 0 ≤ Y G) (hLt : 1 < Lt) (hT0 : 0 ≤ T)
    (hT : ∀ G, T ≤ 2 * X G + Y G / (2 * (Lt - 1))) :
    (1 / 12 : ℝ) * Real.log (1 + (8 / 1029 : ℝ) * (Lt - 1)) * T ≤ L 1 := by
  set B : ℝ := 256 / 3087 * (Lt - 1) with hBdef
  have hB : 0 < B := mul_pos (by norm_num) (by linarith)
  have hBne : B ≠ 0 := hB.ne'
  have hLne : Lt - 1 ≠ 0 := by linarith
  -- the pointwise Good-Set bound at `ε = 1/3`, `γ ≥ γ(1/8, 1/3) = 32/147`
  have hpt : ∀ t ∈ Ioo (0 : ℝ) (1 / 8),
      ∃ G, 1 / 3 / t * X G + 128 / 3087 * t * Y G ≤ L' t := by
    intro t ht
    have hγt : goodSetGamma (1 / 8) (1 / 3) ≤ goodSetGamma t (1 / 3) :=
      goodSetGamma_anti ht.1.le ht.2.le (by norm_num) (by norm_num)
    have hγ8 : goodSetGamma (1 / 8) (1 / 3) = 32 / 147 := by norm_num [goodSetGamma]
    rw [hγ8] at hγt
    obtain ⟨G, hG⟩ := hgood t ⟨ht.1, by linarith [ht.2]⟩ (1 / 3) (by norm_num) (by linarith)
    refine ⟨G, le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (hY G))) hG⟩
    have h1 : (32 / 147 : ℝ) ^ 2 ≤ goodSetGamma t (1 / 3) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hγt 2
    have h2 : (7 / 8 : ℝ) * (32 / 147) ^ 2 ≤ (1 - t) * goodSetGamma t (1 / 3) ^ 2 :=
      mul_le_mul (by linarith [ht.2]) h1 (by norm_num) (by linarith [ht.2])
    nlinarith [ht.1]
  have hYk : ∀ G, B * Y G / (2 * (Lt - 1)) = 128 / 3087 * Y G := by
    intro G
    rw [hBdef]
    field_simp
    ring
  -- regime `B t² ≤ 1/6`: `L' t ≥ B t T`
  have P1 : ∀ t ∈ Ioo (0 : ℝ) (1 / 8), B * t ^ 2 ≤ 1 / 6 → B * T * t ≤ L' t := by
    intro t ht hBt
    obtain ⟨G, hG⟩ := hpt t ht
    have hc : 2 * B * t ≤ 1 / 3 / t := by
      rw [le_div_iff₀ ht.1]
      nlinarith
    calc B * T * t = B * t * T := by ring
      _ ≤ B * t * (2 * X G + Y G / (2 * (Lt - 1))) :=
          mul_le_mul_of_nonneg_left (hT G) (mul_pos hB ht.1).le
      _ = 2 * B * t * X G + t * (B * Y G / (2 * (Lt - 1))) := by ring
      _ ≤ 1 / 3 / t * X G + 128 / 3087 * t * Y G := by
          rw [hYk]
          nlinarith [mul_le_mul_of_nonneg_right hc (hX G)]
      _ ≤ L' t := hG
  -- regime `B t² ≥ 1/6`: `L' t ≥ T / (6 t)`
  have P2 : ∀ t ∈ Ioo (0 : ℝ) (1 / 8), 1 / 6 ≤ B * t ^ 2 → T / 6 * t⁻¹ ≤ L' t := by
    intro t ht hBt
    obtain ⟨G, hG⟩ := hpt t ht
    have hk : 0 ≤ Y G / (2 * (Lt - 1)) := div_nonneg (hY G) (by linarith)
    have hc : t⁻¹ / 6 ≤ B * t := by
      rw [div_le_iff₀ (by norm_num), inv_le_iff_one_le_mul₀ ht.1]
      nlinarith
    calc T / 6 * t⁻¹ ≤ (2 * X G + Y G / (2 * (Lt - 1))) / 6 * t⁻¹ :=
          mul_le_mul_of_nonneg_right (by linarith [hT G]) (inv_nonneg.2 ht.1.le)
      _ = 1 / 3 / t * X G + t⁻¹ / 6 * (Y G / (2 * (Lt - 1))) := by ring
      _ ≤ 1 / 3 / t * X G + B * t * (Y G / (2 * (Lt - 1))) := by
          nlinarith [mul_le_mul_of_nonneg_right hc hk]
      _ = 1 / 3 / t * X G + t * (B * Y G / (2 * (Lt - 1))) := by ring
      _ = 1 / 3 / t * X G + 128 / 3087 * t * Y G := by
          rw [hYk]
          ring
      _ ≤ L' t := hG
  have hL8 : L (1 / 8) ≤ L 1 :=
    le_of_deriv_nonneg hcont hderiv hnonneg (by norm_num) (by norm_num) le_rfl
  set x : ℝ := 8 / 1029 * (Lt - 1) with hxdef
  have hx : x = 3 * B / 32 := by
    rw [hxdef, hBdef]
    ring
  have hx0 : 0 < x := by rw [hx]; linarith
  by_cases hcase : B * (1 / 8) ^ 2 ≤ 1 / 6
  · have hp := sub_le_sub_of_hasDerivAt (g := fun t => B * T * t ^ 2 / 2)
      (g' := fun t => B * T * t) (a := 0) (b := 1 / 8) (by norm_num)
      (hcont.mono (Icc_subset_Icc le_rfl (by norm_num))) (by fun_prop)
      (fun t ht => hderiv t ⟨ht.1, by linarith [ht.2]⟩)
      (fun t _ => hasDerivAt_mul_sq_div_two (B * T) t)
      (fun t ht => P1 t ht (by nlinarith [ht.1, ht.2]))
    have hlog : Real.log (1 + x) ≤ x := by
      have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + x)
      linarith
    calc 1 / 12 * Real.log (1 + x) * T ≤ 1 / 12 * x * T :=
          mul_le_mul_of_nonneg_right (by linarith) hT0
      _ = B * T * (1 / 8) ^ 2 / 2 - B * T * 0 ^ 2 / 2 := by
          rw [hx]
          ring
      _ ≤ L (1 / 8) - L 0 := hp
      _ ≤ L 1 := by linarith
  · push Not at hcase
    set τ := Real.sqrt (1 / (6 * B)) with hτdef
    have h6B : 0 < 1 / (6 * B) := div_pos one_pos (by linarith)
    have hτ0 : 0 < τ := Real.sqrt_pos.2 h6B
    have hτsq : τ ^ 2 = 1 / (6 * B) := Real.sq_sqrt h6B.le
    have hBτ : B * τ ^ 2 = 1 / 6 := by
      rw [hτsq]
      field_simp
    have hτ8 : τ < 1 / 8 := by
      by_contra h
      push Not at h
      nlinarith [mul_le_mul h h (by norm_num) hτ0.le]
    have hpA := sub_le_sub_of_hasDerivAt (g := fun t => B * T * t ^ 2 / 2)
      (g' := fun t => B * T * t) (a := 0) (b := τ) hτ0.le
      (hcont.mono (Icc_subset_Icc le_rfl (by linarith))) (by fun_prop)
      (fun t ht => hderiv t ⟨ht.1, by linarith [ht.2]⟩)
      (fun t _ => hasDerivAt_mul_sq_div_two (B * T) t)
      (fun t ht => P1 t ⟨ht.1, by linarith [ht.2]⟩
        (by nlinarith [mul_le_mul ht.2.le ht.2.le ht.1.le hτ0.le]))
    have hpB := sub_le_sub_of_hasDerivAt (g := fun t => T / 6 * Real.log t)
      (g' := fun t => T / 6 * t⁻¹) (a := τ) (b := 1 / 8) hτ8.le
      (hcont.mono (Icc_subset_Icc hτ0.le (by norm_num)))
      (continuousOn_const.mul (Real.continuousOn_log.mono fun t ht => by
        simp only [mem_compl_iff, mem_singleton_iff]
        exact ne_of_gt (hτ0.trans_le ht.1)))
      (fun t ht => hderiv t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      (fun t ht => (Real.hasDerivAt_log (ne_of_gt (hτ0.trans ht.1))).const_mul (T / 6))
      (fun t ht => P2 t ⟨hτ0.trans ht.1, ht.2⟩
        (by nlinarith [mul_le_mul ht.1.le ht.1.le hτ0.le (hτ0.trans ht.1).le]))
    have hlogx : Real.log x = 2 * (Real.log (1 / 8) - Real.log τ) := by
      have : x = (1 / 8) ^ 2 / τ ^ 2 := by
        rw [hτsq, hx]
        field_simp
        ring
      rw [this, Real.log_div (by norm_num) (pow_pos hτ0 2).ne', Real.log_pow, Real.log_pow]
      push_cast
      ring
    have hx1 : 1 < x := by
      rw [hx]
      nlinarith
    have hlog1 : Real.log (1 + x) ≤ 1 + Real.log x := by
      have h := Real.log_le_sub_one_of_pos (div_pos (by linarith) hx0 : (0 : ℝ) < (1 + x) / x)
      rw [Real.log_div (by linarith) hx0.ne'] at h
      have : (1 + x) / x - 1 ≤ 1 := by
        rw [div_sub_one (ne_of_gt hx0), div_le_one hx0]
        linarith
      linarith
    calc 1 / 12 * Real.log (1 + x) * T ≤ 1 / 12 * (1 + Real.log x) * T :=
          mul_le_mul_of_nonneg_right (by linarith) hT0
      _ = (B * T * τ ^ 2 / 2 - B * T * 0 ^ 2 / 2) +
          (T / 6 * Real.log (1 / 8) - T / 6 * Real.log τ) := by
          rw [hlogx]
          linear_combination (-T / 2) * hBτ
      _ ≤ (L τ - L 0) + (L (1 / 8) - L τ) := add_le_add hpA hpB
      _ ≤ L 1 := by linarith

end GoodSetEngine

/-! ### Row norms of correlation matrices -/

section RowNorm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Splitting off-diagonal pairs along `(G, Gᶜ)`:
`‖E‖_F² ≤ ‖E[G, G]‖_F² + 2 ∑_{i ∈ Gᶜ} ∑_{j ≠ i} |a_ij|²`. -/
theorem frobOffDiagSq_univ_le {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (G : Finset ι) :
    frobOffDiagSq A Finset.univ ≤ frobOffDiagSq A G + 2 * ∑ i ∈ Gᶜ, rowOffDiagSq A i := by
  set f : ι → ι → ℝ := fun i j => if i = j then 0 else ‖A i j‖ ^ 2 with hfdef
  have hf0 : ∀ i j, 0 ≤ f i j := fun i j => by simp only [hfdef]; split_ifs <;> positivity
  have hsymm : ∀ i j, f i j = f j i := by
    intro i j
    simp only [hfdef]
    by_cases h : i = j
    · subst h
      rfl
    · simp only [h, Ne.symm h, ↓reduceIte]
      rw [← hA.apply i j, norm_star]
  have e3 : ∑ i ∈ G, ∑ j ∈ Gᶜ, f i j ≤ ∑ i ∈ Gᶜ, rowOffDiagSq A i :=
    calc ∑ i ∈ G, ∑ j ∈ Gᶜ, f i j ≤ ∑ i, ∑ j ∈ Gᶜ, f i j :=
          Finset.sum_le_univ_sum_of_nonneg fun i => Finset.sum_nonneg fun j _ => hf0 i j
      _ = ∑ j ∈ Gᶜ, ∑ i, f i j := Finset.sum_comm
      _ = ∑ j ∈ Gᶜ, ∑ i, f j i :=
          Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => hsymm i j
  have e4 : ∑ i ∈ Gᶜ, ∑ j ∈ G, f i j ≤ ∑ i ∈ Gᶜ, rowOffDiagSq A i :=
    Finset.sum_le_sum fun i _ =>
      Finset.sum_le_univ_sum_of_nonneg (f := fun j => f i j) fun j => hf0 i j
  have e1 : frobOffDiagSq A Finset.univ = ∑ i, ∑ j, f i j := rfl
  have e2 : ∑ i, ∑ j, f i j =
      (∑ i ∈ G, ∑ j ∈ G, f i j + ∑ i ∈ G, ∑ j ∈ Gᶜ, f i j) +
        (∑ i ∈ Gᶜ, ∑ j ∈ G, f i j + ∑ i ∈ Gᶜ, ∑ j ∈ Gᶜ, f i j) := by
    rw [← Finset.sum_add_sum_compl G, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    simp only [Finset.sum_add_sum_compl]
  have e5 : ∑ i ∈ Gᶜ, ∑ j ∈ Gᶜ, f i j ≤ ∑ i ∈ Gᶜ, ∑ j ∈ G, f i j + ∑ i ∈ Gᶜ, ∑ j ∈ Gᶜ, f i j :=
    le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hf0 i j)
  have e6 : ∑ i ∈ Gᶜ, ∑ j ∈ G, f i j + ∑ i ∈ Gᶜ, ∑ j ∈ Gᶜ, f i j =
      ∑ i ∈ Gᶜ, rowOffDiagSq A i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_add_sum_compl G _
  have : frobOffDiagSq A G = ∑ i ∈ G, ∑ j ∈ G, f i j := rfl
  linarith

private theorem reQuadForm_single (M : Matrix ι ι ℂ) (i : ι) :
    reQuadForm M (Pi.single i 1) = (M i i).re := by
  simp [reQuadForm]

/-- For a matrix with unit diagonal, `‖A - I‖_F² = frobOffDiagSq A univ`. -/
theorem sum_norm_sq_sub_one_eq_frobOffDiagSq {A : Matrix ι ι ℂ} (hdiag : ∀ i, A i i = 1) :
    ∑ i, ∑ j, ‖(A - 1) i j‖ ^ 2 = frobOffDiagSq A Finset.univ := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · subst h
    simp [hdiag]
  · simp [Matrix.one_apply_ne h, h]

/-- For a positive semidefinite correlation matrix, `R_max ≤ ‖A‖_op - 1 ≤ ‖E‖_F`. -/
theorem rowOffDiagSq_le_sqrt_frobOffDiagSq {A : Matrix ι ι ℂ} (hA : A.PosSemidef)
    (hdiag : ∀ i, A i i = 1) (i : ι) :
    rowOffDiagSq A i ≤ Real.sqrt (frobOffDiagSq A Finset.univ) := by
  set hH := hA.1
  have : Nonempty ι := ⟨i⟩
  obtain ⟨k0, hk0⟩ := Finite.exists_max hH.eigenvalues
  have hrow : ∑ j, ‖A i j‖ ^ 2 = 1 + rowOffDiagSq A i := by
    have : ∀ j, ‖A i j‖ ^ 2 =
        (if i = j then ‖A i j‖ ^ 2 else 0) + (if i = j then 0 else ‖A i j‖ ^ 2) := by
      intro j
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_add_distrib, Finset.sum_ite_eq]
    simp [hdiag, rowOffDiagSq]
  have hAA : reQuadForm (A * A) (Pi.single i 1) = 1 + rowOffDiagSq A i := by
    rw [reQuadForm_single, ← hrow, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hH.apply j i, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
      Complex.ofReal_re]
  have hA1 : reQuadForm A (Pi.single i 1) = 1 := by rw [reQuadForm_single, hdiag, Complex.one_re]
  have hquad : reQuadForm (A * A) (Pi.single i 1) ≤
      hH.eigenvalues k0 * reQuadForm A (Pi.single i 1) := by
    rw [HermitianSpectral.mul_self_eq_U_mul hH, HermitianSpectral.reQuadForm_U_mul_diagonal,
      HermitianSpectral.reQuadForm_eq_sum hH, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hk0 k) (hA.eigenvalues_nonneg k)) (by positivity)
  rw [hAA, hA1, mul_one] at hquad
  have hF : (hH.eigenvalues k0 - 1) ^ 2 ≤ frobOffDiagSq A Finset.univ := by
    rw [← sum_norm_sq_sub_one_eq_frobOffDiagSq hdiag,
      ← sum_sq_eigenvalues_sub_one hH]
    exact Finset.single_le_sum (f := fun k => (hH.eigenvalues k - 1) ^ 2)
      (fun k _ => by positivity) (Finset.mem_univ k0)
  calc rowOffDiagSq A i ≤ hH.eigenvalues k0 - 1 := by linarith
    _ ≤ |hH.eigenvalues k0 - 1| := le_abs_self _
    _ = Real.sqrt ((hH.eigenvalues k0 - 1) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (frobOffDiagSq A Finset.univ) := Real.sqrt_le_sqrt hF

end RowNorm


/-! ### The four integrated Good-Set theorems -/

private theorem ite_sq_le_add (a M : ℝ) :
    (if a ≤ M then (a - 1) ^ 2 else 0) ≤
      (if a < 1 then (1 - a) ^ 2 else 0) + (if 1 < a ∧ a ≤ M then (a - 1) ^ 2 else 0) := by
  by_cases h1 : a ≤ M
  · rcases lt_trichotomy a 1 with h | h | h
    · have h' : ¬ 1 < a := not_lt.2 h.le
      simp only [h1, h, h', false_and, ↓reduceIte, add_zero]
      exact le_of_eq (by ring)
    · subst h
      simp
    · have h' : ¬ a < 1 := not_lt.2 h.le
      simp only [h1, h, h', and_self, ↓reduceIte, zero_add, le_refl]
  · simp only [h1, ↓reduceIte]
    split_ifs <;> positivity

section GoodSetTheorems

open Set

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ} {L L' : ℝ → ℝ}

/-- **Lower-tail permanent bound**. Under the
Good-Set differential inequality for `L` (e.g. `L t = log per((1 - t) I + t A)`),
`(47/2000) ∑_{α_j < 1} (1 - α_j)² ≤ L 1`. -/
theorem lower_tail_of_goodSet (hA : A.PosSemidef) (hdiag : ∀ i, A i i = 1) (hL0 : L 0 = 0)
    (hcont : ContinuousOn L (Icc 0 1)) (hderiv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt L (L' t) t)
    (hnonneg : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ L' t)
    (hgood : ∀ t ∈ Ioo (0 : ℝ) (1 / 2), ∀ ε > 0, 0 < (1 - t)⁻¹ * (2 - 2 * ε - (1 - t)⁻¹) →
      ∃ G : Finset ι, (ε / t) * (Gᶜ.card : ℝ) +
        t * (1 - t) * ((1 - t)⁻¹ * (2 - 2 * ε - (1 - t)⁻¹)) ^ 2 * frobOffDiagSq A G ≤ L' t) :
    (47 / 2000 : ℝ) * ∑ j, (if hA.1.eigenvalues j < 1 then (1 - hA.1.eigenvalues j) ^ 2 else 0) ≤
      L 1 :=
  goodSet_engine (X := fun G : Finset ι => (Gᶜ.card : ℝ)) (Y := frobOffDiagSq A) hL0 hcont
    hderiv hnonneg hgood (fun _ => by positivity) (frobOffDiagSq_nonneg A) fun G => by
      have h := sum_lowerTail_le_card_compl_add hA G
      rwa [sum_sq_eigenvalues_submatrix_sub_one hA.1 hdiag G] at h

/-- **Row-norm/Frobenius permanent bound, general row bound**: for any `R`
dominating every off-diagonal squared row norm, `(47/2000) / max(1, 2R) · ‖E‖_F² ≤ L 1`. -/
theorem row_norm_frobenius_of_goodSet_of_le (hA : A.PosSemidef) (hL0 : L 0 = 0)
    (hcont : ContinuousOn L (Icc 0 1))
    (hderiv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt L (L' t) t)
    (hnonneg : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ L' t)
    (hgood : ∀ t ∈ Ioo (0 : ℝ) (1 / 2), ∀ ε > 0, 0 < (1 - t)⁻¹ * (2 - 2 * ε - (1 - t)⁻¹) →
      ∃ G : Finset ι, (ε / t) * (Gᶜ.card : ℝ) +
        t * (1 - t) * ((1 - t)⁻¹ * (2 - 2 * ε - (1 - t)⁻¹)) ^ 2 * frobOffDiagSq A G ≤ L' t)
    {R : ℝ} (hR : ∀ i, rowOffDiagSq A i ≤ R) :
    ((47 / 2000 : ℝ) / max 1 (2 * R)) * frobOffDiagSq A Finset.univ ≤ L 1 := by
  have hK : 0 < max 1 (2 * R) := lt_max_of_lt_left one_pos
  have h := goodSet_engine (X := fun G : Finset ι => (Gᶜ.card : ℝ)) (Y := frobOffDiagSq A)
    (T := frobOffDiagSq A Finset.univ / max 1 (2 * R)) hL0 hcont hderiv hnonneg hgood
    (fun _ => by positivity) (frobOffDiagSq_nonneg A) fun G => by
      rw [div_le_iff₀ hK]
      have h1 := frobOffDiagSq_univ_le hA.1 G
      have h2 : ∑ i ∈ Gᶜ, rowOffDiagSq A i ≤ R * Gᶜ.card := by
        calc _ ≤ ∑ _i ∈ Gᶜ, R := Finset.sum_le_sum fun i _ => hR i
          _ = R * Gᶜ.card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      have h3 : (2 * R) * (Gᶜ.card : ℝ) ≤ max 1 (2 * R) * Gᶜ.card :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      have h4 : frobOffDiagSq A G ≤ max 1 (2 * R) * frobOffDiagSq A G :=
        le_mul_of_one_le_left (frobOffDiagSq_nonneg A G) (le_max_left _ _)
      nlinarith
  calc (47 / 2000 : ℝ) / max 1 (2 * R) * frobOffDiagSq A Finset.univ
      = 47 / 2000 * (frobOffDiagSq A Finset.univ / max 1 (2 * R)) := by ring
    _ ≤ L 1 := h

/-- **Row-norm/Frobenius permanent bound**:
`(47/2000) / max(1, 2 R_max) · ‖E‖_F² ≤ L 1` and, using `R_max ≤ ‖E‖_F`,
`(47/4000) min(2 ‖E‖_F², ‖E‖_F) ≤ L 1`. -/
theorem row_norm_frobenius_of_goodSet (hA : A.PosSemidef) (hdiag : ∀ i, A i i = 1)
    (hL0 : L 0 = 0) (hcont : ContinuousOn L (Icc 0 1))
    (hderiv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt L (L' t) t)
    (hnonneg : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ L' t)
    (hgood : ∀ t ∈ Ioo (0 : ℝ) (1 / 2), ∀ ε > 0, 0 < (1 - t)⁻¹ * (2 - 2 * ε - (1 - t)⁻¹) →
      ∃ G : Finset ι, (ε / t) * (Gᶜ.card : ℝ) +
        t * (1 - t) * ((1 - t)⁻¹ * (2 - 2 * ε - (1 - t)⁻¹)) ^ 2 * frobOffDiagSq A G ≤ L' t) :
    ((47 / 2000 : ℝ) / max 1 (2 * rowOffDiagSqMax A)) * frobOffDiagSq A Finset.univ ≤ L 1 ∧
      (47 / 4000 : ℝ) * min (2 * frobOffDiagSq A Finset.univ)
        (Real.sqrt (frobOffDiagSq A Finset.univ)) ≤ L 1 := by
  refine ⟨row_norm_frobenius_of_goodSet_of_le hA hL0 hcont hderiv hnonneg hgood
    (rowOffDiagSq_le_rowOffDiagSqMax A), ?_⟩
  have h := row_norm_frobenius_of_goodSet_of_le hA hL0 hcont hderiv hnonneg hgood
    (rowOffDiagSq_le_sqrt_frobOffDiagSq hA hdiag)
  set F := frobOffDiagSq A Finset.univ
  set r := Real.sqrt F
  have hr : 0 ≤ r := Real.sqrt_nonneg F
  have hFr : r ^ 2 = F := Real.sq_sqrt (frobOffDiagSq_nonneg A Finset.univ)
  refine le_trans ?_ h
  rcases le_total (2 * r) 1 with h1 | h1
  · rw [max_eq_left h1, div_one]
    nlinarith [min_le_left (2 * F) r]
  · rw [max_eq_right h1, ← hFr]
    have hr0 : 0 < r := by linarith
    rw [show (47 / 2000 : ℝ) / (2 * r) * r ^ 2 = 47 / 4000 * r by field_simp; ring, hFr]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)

/-- **Discrete-threshold Good-Set upper-tail bound** (`paper/paper.tex`): for every `L_thr > 1`,
`(1/12) log (1 + (8/1029)(L_thr - 1)) ∑_{α_j > 2 L_thr} (α_j - 2 L_thr) ≤ L 1`. -/
theorem upper_tail_discrete_of_goodSet (hA : A.PosSemidef) (hdiag : ∀ i, A i i = 1)
    (hL0 : L 0 = 0) (hcont : ContinuousOn L (Icc 0 1))
    (hderiv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt L (L' t) t)
    (hnonneg : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ L' t)
    (hgood : ∀ t ∈ Ioo (0 : ℝ) (1 / 2), ∀ ε > 0, 0 < (1 - t)⁻¹ * (2 - 2 * ε - (1 - t)⁻¹) →
      ∃ G : Finset ι, (ε / t) * (Gᶜ.card : ℝ) +
        t * (1 - t) * ((1 - t)⁻¹ * (2 - 2 * ε - (1 - t)⁻¹)) ^ 2 * frobOffDiagSq A G ≤ L' t)
    {L_thr : ℝ} (hL_thr : 1 < L_thr) :
    (1 / 12 : ℝ) * Real.log (1 + (8 / 1029 : ℝ) * (L_thr - 1)) *
        ∑ j, (if 2 * L_thr < hA.1.eigenvalues j then hA.1.eigenvalues j - 2 * L_thr else 0) ≤
      L 1 :=
  goodSet_engine_upper (X := fun G : Finset ι => (Gᶜ.card : ℝ)) (Y := frobOffDiagSq A) hL0 hcont
    hderiv hnonneg hgood (fun _ => by positivity) (frobOffDiagSq_nonneg A) hL_thr
    (Finset.sum_nonneg fun j _ => by split_ifs with h <;> linarith)
    fun G => sum_upperTail_le hA hdiag G hL_thr

/-- **Cauchy-interlacing mid-range bound**: for every
`M ≥ 2`, `∑_{α_j ≤ M} (α_j - 1)² ≤ ((1 + (M - 1)²) / (47/2000)) L 1`. -/
theorem mid_range_interlacing_of_goodSet (hA : A.PosSemidef) (hdiag : ∀ i, A i i = 1)
    (hL0 : L 0 = 0) (hcont : ContinuousOn L (Icc 0 1))
    (hderiv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt L (L' t) t)
    (hnonneg : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ L' t)
    (hgood : ∀ t ∈ Ioo (0 : ℝ) (1 / 2), ∀ ε > 0, 0 < (1 - t)⁻¹ * (2 - 2 * ε - (1 - t)⁻¹) →
      ∃ G : Finset ι, (ε / t) * (Gᶜ.card : ℝ) +
        t * (1 - t) * ((1 - t)⁻¹ * (2 - 2 * ε - (1 - t)⁻¹)) ^ 2 * frobOffDiagSq A G ≤ L' t)
    {M : ℝ} (hM : 2 ≤ M) :
    ∑ j, (if hA.1.eigenvalues j ≤ M then (hA.1.eigenvalues j - 1) ^ 2 else 0) ≤
      ((1 + (M - 1) ^ 2) / (47 / 2000 : ℝ)) * L 1 := by
  set S := ∑ j, (if hA.1.eigenvalues j ≤ M then (hA.1.eigenvalues j - 1) ^ 2 else 0)
  set K := 1 + (M - 1) ^ 2
  have hM1 : 1 ≤ (M - 1) ^ 2 := by nlinarith
  have hK : 0 < K := by positivity
  have hKne : K ≠ 0 := hK.ne'
  have h := goodSet_engine (X := fun G : Finset ι => (Gᶜ.card : ℝ)) (Y := frobOffDiagSq A)
    (T := S / K) hL0 hcont hderiv hnonneg hgood (fun _ => by positivity)
    (frobOffDiagSq_nonneg A) fun G => by
      rw [div_le_iff₀ hK]
      have h1 := sum_lowerTail_le_card_compl_add hA G
      have h2 := sum_midTail_le_card_compl_add hA.1 G M
      rw [sum_sq_eigenvalues_submatrix_sub_one hA.1 hdiag G] at h1 h2
      have h3 : S ≤ ∑ i, (if hA.1.eigenvalues i < 1 then (1 - hA.1.eigenvalues i) ^ 2 else 0) +
          ∑ i, (if 1 < hA.1.eigenvalues i ∧ hA.1.eigenvalues i ≤ M then
            (hA.1.eigenvalues i - 1) ^ 2 else 0) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun i _ => ite_sq_le_add _ _
      have hY := frobOffDiagSq_nonneg A G
      have hX : (0 : ℝ) ≤ Gᶜ.card := by positivity
      nlinarith
  calc S = K / (47 / 2000) * (47 / 2000 * (S / K)) := by field_simp
    _ ≤ K / (47 / 2000) * L 1 := mul_le_mul_of_nonneg_left h (by positivity)

end GoodSetTheorems

end Lieb
