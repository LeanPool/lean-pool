/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic

/-! # Airy close gap determinant -/

@[expose] public section

namespace PathLaws

noncomputable section

open Matrix

/-- The averaging and divided-difference matrix in Dauvergne–Virág, Proposition 5.4.
Its input columns are the `x` and `y` samples; its output rows are their average and
the normalized `x - y` difference. -/
def closeGapTransform (b δ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1/2, 1/2; (b*δ)⁻¹, -(b*δ)⁻¹]

/-- The four entries after applying the source transform on both sides, as computed in
Dauvergne–Virág, *Bulk properties of the Airy line ensemble*, Proposition 5.4. -/
theorem closeGapTransform_entry_formulas (b δ e f g h : ℝ) :
    closeGapTransform b δ * !![e, f; g, h] * (closeGapTransform b δ)ᵀ =
      !![(e + f + g + h) / 4,
          (e - f + g - h) / (2 * b * δ);
        (e + f - g - h) / (2 * b * δ),
          (e - f - g + h) / (b * δ)^2] := by
  -- Expand both two-term products entry by entry and collect the average and difference terms.
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [closeGapTransform, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      Matrix.of_apply] <;> ring

/-- Dauvergne–Virág, *Bulk properties of the Airy line ensemble*, Proposition 5.4:
the determinant rescales by the literal power `2*n`
under the value and divided-difference transform. This follows the exact-type-checked Kimi
draft `runs/OPEN-MATH-OS-PRODUCTION/paired-close-gap-determinant/Repaired2.lean.txt`. -/
theorem paired_close_gap_det {n : ℕ} {b δ : ℝ} (hb : 0 < b) (hδ : 0 < δ)
    (M : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℝ) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1/2, 1/2; (b*δ)⁻¹, -(b*δ)⁻¹]
    let B := Matrix.blockDiagonal (fun _ : Fin n => A)
    M.det = (b*δ)^(2*n) * (B * M * Bᵀ).det := by
  dsimp only
  have hbδ : b * δ ≠ 0 := ne_of_gt (mul_pos hb hδ)
  -- The averaging and normalized-difference matrix has determinant `-(bδ)⁻¹`.
  have hA :
      (!![1/2, 1/2; (b*δ)⁻¹, -(b*δ)⁻¹] : Matrix (Fin 2) (Fin 2) ℝ).det =
        -(b * δ)⁻¹ := by
    rw [Matrix.det_fin_two]
    change (1/2 : ℝ) * (-(b*δ)⁻¹) - (1/2) * (b*δ)⁻¹ = -(b*δ)⁻¹
    ring
  -- The block diagonal determinant is the product of the `n` identical determinants.
  have hB :
      (Matrix.blockDiagonal
        (fun _ : Fin n =>
          (!![1/2, 1/2; (b*δ)⁻¹, -(b*δ)⁻¹] : Matrix (Fin 2) (Fin 2) ℝ))).det =
        (-(b * δ)⁻¹) ^ n := by
    rw [Matrix.det_blockDiagonal]
    simp only [hA, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  -- Squaring the block determinant gives the inverse scale to exponent `2*n`.
  have hpow : (-(b * δ)⁻¹) ^ n * (-(b * δ)⁻¹) ^ n =
      ((b * δ)⁻¹) ^ (2 * n) := by
    rw [← mul_pow, neg_mul_neg, ← pow_two, pow_mul]
  -- Apply multiplicativity and invariance under transpose, then cancel the scale.
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hB]
  calc
    M.det = (b * δ) ^ (2 * n) * ((b * δ)⁻¹) ^ (2 * n) * M.det := by
      rw [← mul_pow]
      rw [mul_inv_cancel₀ hbδ, one_pow, one_mul]
    _ = (b * δ) ^ (2 * n) *
        ((-(b * δ)⁻¹) ^ n * M.det * (-(b * δ)⁻¹) ^ n) := by
      rw [← hpow]
      ring

/- The full paired kernel matrix sampled at `x` and `y`, with the pair coordinate first. -/
def pairedKernelMatrix {n : ℕ} (x y : Fin n → ℝ) (K : ℝ → ℝ → ℝ) :
    Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℝ :=
  fun p q => K (if p.1 = 0 then x p.2 else y p.2)
    (if q.1 = 0 then x q.2 else y q.2)

/-- In the proof of Dauvergne–Virág Proposition 5.4, the block-diagonal transform
acts on each sampled kernel block by `A` on the left and `Aᵀ` on the right. -/
theorem pairedKernelMatrix_block {n : ℕ} (x y : Fin n → ℝ) (K : ℝ → ℝ → ℝ)
    (b δ : ℝ) (i j : Fin n) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := closeGapTransform b δ
    let B := Matrix.blockDiagonal (fun _ : Fin n => A)
    (B * pairedKernelMatrix x y K * Bᵀ).submatrix
      (fun r : Fin 2 => (r, i)) (fun s : Fin 2 => (s, j)) =
      A * (!![K (x i) (x j), K (x i) (y j);
              K (y i) (x j), K (y i) (y j)] : Matrix (Fin 2) (Fin 2) ℝ) * Aᵀ := by
  dsimp only
  ext r s
  -- Expand the global matrix product while keeping both block coordinates arbitrary.
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply]
  -- Split each product index into its pair coordinate and sample coordinate.
  simp_rw [Fintype.sum_prod_type]
  -- The block diagonal factors force the sample indices to i and j.
  simp [Matrix.blockDiagonal_apply, pairedKernelMatrix, Finset.sum_ite_eq, eq_comm]

/-- The four entries of the transformed sampled kernel block in the proof of
Dauvergne–Virág Proposition 5.4. -/
theorem pairedKernelMatrix_entry_formulas {n : ℕ} (x y : Fin n → ℝ) (K : ℝ → ℝ → ℝ)
    (b δ : ℝ) (i j : Fin n) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := closeGapTransform b δ
    let B := Matrix.blockDiagonal (fun _ : Fin n => A)
    (B * pairedKernelMatrix x y K * Bᵀ).submatrix
      (fun r : Fin 2 => (r, i)) (fun s : Fin 2 => (s, j)) =
      !![(K (x i) (x j) + K (x i) (y j) + K (y i) (x j) + K (y i) (y j)) / 4,
         (K (x i) (x j) - K (x i) (y j) + K (y i) (x j) - K (y i) (y j)) / (2*b*δ);
        (K (x i) (x j) + K (x i) (y j) - K (y i) (x j) - K (y i) (y j)) / (2*b*δ),
         (K (x i) (x j) - K (x i) (y j) - K (y i) (x j) + K (y i) (y j)) / (b*δ)^2] := by
  -- Identify the full matrix block with its sampled 2×2 kernel block.
  dsimp only
  rw [pairedKernelMatrix_block]
  -- Apply the four scalar identities for average and normalized difference rows.
  simpa only [Matrix.of_apply] using closeGapTransform_entry_formulas b δ
    (K (x i) (x j)) (K (x i) (y j)) (K (y i) (x j)) (K (y i) (y j))

end
end PathLaws
