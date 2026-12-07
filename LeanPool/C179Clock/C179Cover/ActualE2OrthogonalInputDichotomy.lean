/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Cover.ActualE2BoostRowElimination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Appendix E: Actual E2 Orthogonal Input Dichotomy. -/

@[expose] public section
namespace C179Cover

open Matrix
open scoped MatrixGroups
noncomputable section

/-- The squared Euclidean norm of a two-dimensional spatial vector. -/
def c179E2SpatialNormSq (x : Fin 2 → ℝ) : ℝ := x 0 ^ 2 + x 1 ^ 2

private def c179E2SpatialDot (x y : Fin 2 → ℝ) : ℝ := x 0 * y 0 + x 1 * y 1

private theorem c179_E2_spatial_standard_norm (j : Fin 2) :
    c179E2SpatialNormSq (Pi.single j (1 : ℝ)) = 1 := by
  fin_cases j <;> norm_num [c179E2SpatialNormSq, Pi.single_apply]

private theorem c179_E2_spatial_sign_norm (x : Fin 2 → ℝ) :
    c179E2SpatialNormSq (-x) = c179E2SpatialNormSq x := by
  simp only [c179E2SpatialNormSq, Pi.neg_apply, neg_sq]

private theorem c179_E2_spatial_zero_of_sq_zero (x : Fin 2 → ℝ)
    (h : c179E2SpatialNormSq x = 0) : x = 0 := by
  change x 0 ^ 2 + x 1 ^ 2 = 0 at h
  have h₀ : x 0 = 0 := sq_eq_zero_iff.mp (by nlinarith only [h, sq_nonneg (x 1)])
  have h₁ : x 1 = 0 := sq_eq_zero_iff.mp (by nlinarith only [h, sq_nonneg (x 0)])
  funext j
  fin_cases j
  · exact h₀
  · exact h₁

private theorem c179_E2_spatial_gram_of_constant
    (A : Matrix (Fin 2) (Fin 2) ℝ) (k : ℝ)
    (h : ∀ x : Fin 2 → ℝ, c179E2SpatialNormSq x = 1 → c179E2SpatialNormSq (A.mulVec x) = k) :
    Aᵀ * A = k • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have h₀ : A 0 0 ^ 2 + A 1 0 ^ 2 = k := by
    simpa only [Matrix.mulVec_single_one, c179E2SpatialNormSq, Matrix.col, Matrix.transpose_apply]
      using h (Pi.single 0 1) (c179_E2_spatial_standard_norm 0)
  have h₁ : A 0 1 ^ 2 + A 1 1 ^ 2 = k := by
    simpa only [Matrix.mulVec_single_one, c179E2SpatialNormSq, Matrix.col, Matrix.transpose_apply]
      using h (Pi.single 1 1) (c179_E2_spatial_standard_norm 1)
  have hq := h (![3/5,4/5] : Fin 2 → ℝ) (by norm_num [c179E2SpatialNormSq])
  have hd : A 0 0 * A 0 1 + A 1 0 * A 1 1 = 0 := by
    norm_num [c179E2SpatialNormSq, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two] at hq
    nlinarith only [h₀,h₁,hq]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] <;>
    nlinarith only [h₀,h₁,hd]

theorem c179_E2_spatial_orthogonal_or_zero
    (B C : Matrix (Fin 2) (Fin 2) ℝ)
    (h : ∀ x y : Fin 2 → ℝ, c179E2SpatialNormSq x = 1 → c179E2SpatialNormSq y = 1 →
      c179E2SpatialNormSq (B.mulVec x + C.mulVec y) = 1) :
    Bᵀ * C = 0 ∧ ((Bᵀ * B = 1 ∧ C = 0) ∨ (B = 0 ∧ Cᵀ * C = 1)) := by
  have hOrth (x y : Fin 2 → ℝ) (hx : c179E2SpatialNormSq x = 1)
      (hy : c179E2SpatialNormSq y = 1) : c179E2SpatialDot (B.mulVec x) (C.mulVec y) = 0 := by
    have hp := h x y hx hy
    have hm := h x (-y) hx ((c179_E2_spatial_sign_norm y).trans hy)
    simp only [Matrix.mulVec_neg, c179E2SpatialNormSq, Pi.add_apply, Pi.neg_apply] at hp hm
    change (B.mulVec x) 0 * (C.mulVec y) 0 + (B.mulVec x) 1 * (C.mulVec y) 1 = 0
    nlinarith only [hp,hm]
  have hBC : Bᵀ * C = 0 := by
    apply Matrix.ext
    intro i j
    have hh := hOrth (Pi.single i 1) (Pi.single j 1)
      (c179_E2_spatial_standard_norm i) (c179_E2_spatial_standard_norm j)
    simpa [c179E2SpatialDot, Matrix.mulVec_single_one, Matrix.col, Matrix.transpose_apply,
      Matrix.mul_apply, Fin.sum_univ_two] using hh
  have hAdd (x y : Fin 2 → ℝ) (hx : c179E2SpatialNormSq x = 1)
      (hy : c179E2SpatialNormSq y = 1) :
      c179E2SpatialNormSq (B.mulVec x) + c179E2SpatialNormSq (C.mulVec y) = 1 := by
    have hu := h x y hx hy
    have hv := hOrth x y hx hy
    simp only [c179E2SpatialNormSq, c179E2SpatialDot, Pi.add_apply] at hu hv ⊢
    nlinarith only [hu,hv]
  let e : Fin 2 → ℝ := Pi.single 0 1
  have he : c179E2SpatialNormSq e = 1 := c179_E2_spatial_standard_norm 0
  let k := c179E2SpatialNormSq (B.mulVec e)
  let l := c179E2SpatialNormSq (C.mulVec e)
  have hSum : k + l = 1 := hAdd e e he he
  have hB (x : Fin 2 → ℝ) (hx : c179E2SpatialNormSq x = 1) :
      c179E2SpatialNormSq (B.mulVec x) = k := by
    have h₁ : c179E2SpatialNormSq (B.mulVec x) + l = 1 := hAdd x e hx he
    linarith only [h₁,hSum]
  have hC (y : Fin 2 → ℝ) (hy : c179E2SpatialNormSq y = 1) :
      c179E2SpatialNormSq (C.mulVec y) = l := by
    have h₁ : k + c179E2SpatialNormSq (C.mulVec y) = 1 := hAdd e y he hy
    linarith only [h₁,hSum]
  have hBB := c179_E2_spatial_gram_of_constant B k hB
  have hCC := c179_E2_spatial_gram_of_constant C l hC
  refine ⟨hBC,?_⟩
  by_cases hk : k = 0
  · have hZ (j : Fin 2) : B.col j = 0 := by
      apply c179_E2_spatial_zero_of_sq_zero
      simpa only [Matrix.mulVec_single_one, hk] using
        hB (Pi.single j 1) (c179_E2_spatial_standard_norm j)
    have hBZ : B = 0 := Matrix.ext (fun i j => congrArg (fun x : Fin 2 → ℝ => x i) (hZ j))
    have hl : l = 1 := by linarith only [hSum,hk]
    exact Or.inr ⟨hBZ, by simpa only [hl, one_smul] using hCC⟩
  · have hI : (k⁻¹ • Bᵀ) * B = 1 := by
      rw [Matrix.smul_mul, hBB, smul_smul, inv_mul_cancel₀ hk, one_smul]
    have hI' : B * (k⁻¹ • Bᵀ) = 1 := (_root_.mul_eq_one_comm).mp hI
    have hCZ : C = 0 := by
      calc
        C = (B * (k⁻¹ • Bᵀ)) * C := by rw [hI', one_mul]
        _ = 0 := by rw [mul_assoc, Matrix.smul_mul, hBC, smul_zero, mul_zero]
    have hl : l = 0 := by simp [l, hCZ, c179E2SpatialNormSq]
    have hk' : k = 1 := by linarith only [hSum,hl]
    exact Or.inl ⟨by simpa only [hk', one_smul] using hBB, hCZ⟩

/-- Exact x and y input coefficient matrices, on either actual output axis. -/
def c179E2XSpatialCoefficients (L : CoverMatrix →ₗ[ℝ] CoverMatrix) (row : Bool) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  !![c179E2TimeEntry row 1 (L (c179E2OffDiagonal 1 0 0 0)),
     c179E2TimeEntry row 1 (L (c179E2OffDiagonal 0 1 0 0));
     c179E2TimeEntry row 2 (L (c179E2OffDiagonal 1 0 0 0)),
     c179E2TimeEntry row 2 (L (c179E2OffDiagonal 0 1 0 0))]

/-- The spatial coefficient matrix for the chosen row or column family in the comparison. -/
def c179E2YSpatialCoefficients (L : CoverMatrix →ₗ[ℝ] CoverMatrix) (row : Bool) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  !![c179E2TimeEntry row 1 (L (c179E2OffDiagonal 0 0 1 0)),
     c179E2TimeEntry row 1 (L (c179E2OffDiagonal 0 0 0 1));
     c179E2TimeEntry row 2 (L (c179E2OffDiagonal 0 0 1 0)),
     c179E2TimeEntry row 2 (L (c179E2OffDiagonal 0 0 0 1))]

theorem c179_E2_spatial_coefficients_actual_read
    (L : CoverMatrix →ₗ[ℝ] CoverMatrix) (row : Bool) (x y : Fin 2 → ℝ) :
    (fun i : Fin 2 => c179E2TimeEntry row i.succ
      (L (c179E2OffDiagonal (x 0) (x 1) (y 0) (y 1)))) =
      (c179E2XSpatialCoefficients L row).mulVec x +
        (c179E2YSpatialCoefficients L row).mulVec y := by
  have hO : c179E2OffDiagonal (x 0) (x 1) (y 0) (y 1) =
      ((x 0) • c179E2OffDiagonal 1 0 0 0 + (x 1) • c179E2OffDiagonal 0 1 0 0) +
      ((y 0) • c179E2OffDiagonal 0 0 1 0 + (y 1) • c179E2OffDiagonal 0 0 0 1) := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [c179E2OffDiagonal, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  funext i
  rw [hO]
  cases row <;> fin_cases i <;>
    norm_num [c179E2XSpatialCoefficients, c179E2YSpatialCoefficients, c179E2TimeEntry,
      Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Matrix.mulVec_apply_eq_sum,
      Fin.sum_univ_two,
      Pi.add_apply, map_add, map_smul,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] <;> ring

theorem c179_E2_native_axis_orthogonal_or_zero
    (L : CoverMatrix →ₗ[ℝ] CoverMatrix)
    (h00 : ∀ X : CoverMatrix, L X 0 0 = X 0 0)
    (hLorentz : ∀ (A : A62U5.Deck.RGL), A.det.val = 1 → ∀ u v : CoverVector,
      let M := L (actualDeckMatrix (ProjGenLinGroup.mk A))
      lorentzPair (M.mulVec u) (M.mulVec v) = lorentzPair u v)
    (row : Bool) :
    let B := c179E2XSpatialCoefficients L row
    let C := c179E2YSpatialCoefficients L row
    Bᵀ * C = 0 ∧ ((Bᵀ * B = 1 ∧ C = 0) ∨ (B = 0 ∧ Cᵀ * C = 1)) := by
  apply c179_E2_spatial_orthogonal_or_zero
  intro x y hx hy
  rw [← c179_E2_spatial_coefficients_actual_read]
  cases row
  · exact (c179_E2_native_boost_time_column L h00 hLorentz (x 0) (x 1) (y 0) (y 1)
      hx hy).2.2.1
  · exact (c179_E2_native_boost_time_row L h00 hLorentz (x 0) (x 1) (y 0) (y 1)
      hx hy).2.2.1

end
end C179Cover
