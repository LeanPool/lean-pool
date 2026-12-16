/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.Spectral
/-! # Sylvester in the approximate-group development -/

@[expose] public noncomputable section
namespace BGT.Spectral
open Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The diagonal projector retaining the eigenvalues of absolute value greater than the cutoff. -/
def cut (v : ι → ℝ) (t : ℝ) : Matrix ι ι ℝ :=
  diagonal (fun i => if t < |v i| then 1 else 0)

theorem cut_idem (v : ι → ℝ) (t : ℝ) : cut v t * cut v t = cut v t := by
  unfold cut
  rw [diagonal_mul_diagonal]
  congr 1
  funext i
  simp

omit [Fintype ι] in
theorem cut_star (v : ι → ℝ) (t : ℝ) : star (cut v t) = cut v t := by
  simp [cut, Matrix.star_eq_conjTranspose]

theorem separated_diag (v : ι → ℝ) (t b d : ℝ) (hd : 0 ≤ d)
    (sep : ∀ i, b < |v i| → t + d ≤ |v i|) (U : Matrix ι ι ℝ) :
    d ^ 2 * mass ((1 - cut v t) * U * cut v b) ≤
      mass (U * diagonal v - diagonal v * U) := by
  unfold mass
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [sub_mul, one_mul, cut, cut, Matrix.mul_diagonal, Matrix.sub_apply, Matrix.diagonal_mul,
      Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hi : t < |v i|
  · simp [hi, sq_nonneg]
  by_cases hj : b < |v j|
  · have low := le_of_not_gt hi
    have high := sep j hj
    have dist : d ≤ |v j - v i| := by linarith [abs_sub_abs_le_abs_sub (v j) (v i)]
    have bd := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd dist 2) (sq_nonneg (U i j))
    rw [sq_abs] at bd
    simp only [hi, hj, ite_true, ite_false, zero_mul, sub_zero, mul_one]
    exact bd.trans_eq (by ring)
  · simp [hj, sq_nonneg]

/-- Transfer an operator in the chosen orthonormal basis back to the original coordinates. -/
def back (U : Matrix.unitaryGroup ι ℝ) (M : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  U * M * star (U : Matrix ι ι ℝ)

theorem change_back (U : Matrix.unitaryGroup ι ℝ) (M : Matrix ι ι ℝ) :
    change U (back U M) = M := by
  simp only [change, back, ← Matrix.mul_assoc, U.property.1, one_mul]
  rw [Matrix.mul_assoc, U.property.1, mul_one]

theorem back_change (U : Matrix.unitaryGroup ι ℝ) (M : Matrix ι ι ℝ) :
    back U (change U M) = M := by
  simp only [change, back, ← Matrix.mul_assoc, U.property.2, one_mul]
  rw [Matrix.mul_assoc, U.property.2, mul_one]

theorem change_sub (U : Matrix.unitaryGroup ι ℝ) (M N : Matrix ι ι ℝ) :
    change U (M - N) = change U M - change U N := by simp [change, mul_sub, sub_mul]

theorem change_one (U : Matrix.unitaryGroup ι ℝ) : change U 1 = 1 := by
  simp [change]

/-- The spectral projection onto eigenspaces above the absolute-value cutoff. -/
def projection {M : Matrix ι ι ℝ} (h : M.IsHermitian) (t : ℝ) :=
  back h.eigenvectorUnitary (cut h.eigenvalues t)

theorem projection_laws {M : Matrix ι ι ℝ} (h : M.IsHermitian) (t : ℝ) :
    let P := projection h t
    P * P = P ∧ star P = P := by
  dsimp only [projection]
  constructor
  · apply (Function.LeftInverse.injective (back_change h.eigenvectorUnitary))
    rw [change_mul, change_back, cut_idem]
  · simp only [back, StarMul.star_mul, star_star, cut_star, Matrix.mul_assoc]

theorem separated {M : Matrix ι ι ℝ} (h : M.IsHermitian) (t b d : ℝ) (hd : 0 ≤ d)
    (sep : ∀ i, b < |h.eigenvalues i| → t + d ≤ |h.eigenvalues i|)
    (U : Matrix ι ι ℝ) :
    d ^ 2 * mass ((1 - projection h t) * U * projection h b) ≤ mass (U * M - M * U) := by
  let W := h.eigenvectorUnitary
  rw [← mass_change W ((1 - projection h t) * U * projection h b),
      ← mass_change W (U * M - M * U)]
  simp only [W, projection, change_mul, change_sub, change_one, change_back, diag_change h]
  exact separated_diag _ _ _ _ hd sep _

theorem sylvester {M : Matrix ι ι ℝ} (h : M.IsHermitian) (t d : ℝ) (hd : 0 ≤ d)
    (sep : ∀ i, |h.eigenvalues i| ≤ t ∨ t + d ≤ |h.eigenvalues i|)
    (U : Matrix ι ι ℝ) :
    d ^ 2 * mass ((1 - projection h t) * U * projection h t) ≤ mass (U * M - M * U) :=
  separated h t t d hd (fun i hi => (sep i).resolve_left (not_le.mpr hi)) U

end BGT.Spectral
