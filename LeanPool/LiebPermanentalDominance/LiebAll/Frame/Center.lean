/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Frame.Optimize
public import LeanPool.LiebPermanentalDominance.LiebAll.Bounds.Signed

/-! # Centering the weighted Gram matrix at half the frame bound -/

public section

namespace Lieb.Frame
open Matrix Finset Phase
open scoped ComplexConjugate ComplexOrder

variable {n : ℕ} {V : Mat n} {q : Fin n → ℝ} {M : ℝ}

theorem dot_energy (x : Fin n → ℂ) : (star x ⬝ᵥ x).re = energy x := by
  rw [dotProduct, Complex.re_sum]
  exact sum_congr rfl fun i _ => by
    rw [Pi.star_apply, mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]

theorem row_projector (V : Mat n) (z : Fin n → ℂ) (i : Fin n) :
    row V (vecMulVec z (star z)) i = ‖(V *ᵥ z) i‖^2 := by
  rw [row, mul_vecMulVec, vecMulVec_mul, ← star_mulVec, vecMulVec_apply,
    Pi.star_apply, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

theorem Capped.projector (h : Capped V q M) (z : Fin n → ℂ) :
    ∑ i, q i * ‖(V *ᵥ z) i‖^2 ≤ M * energy z := by
  have hz := h _ (posSemidef_vecMulVec_self_star z)
  simp_rw [row_projector, trace_vecMulVec, dotProduct_comm z, dot_energy] at hz
  exact hz

/-- Scales the rows of a factor matrix by the square roots of their respective weights. -/
@[expose] noncomputable def weighted (V : Mat n) (q : Fin n → ℝ) : Mat n :=
  diagonal (fun i => (Real.sqrt (q i) : ℂ)) * V

theorem Capped.weighted_energy (h : Capped V q M) (hq : ∀ i, 0 < q i)
    (z : Fin n → ℂ) : energy (weighted V q *ᵥ z) ≤ M * energy z := by
  refine le_trans (le_of_eq ?_) (h.projector z)
  rw [weighted, ← mulVec_mulVec, energy]
  refine sum_congr rfl fun i _ => ?_
  rw [mulVec_diagonal, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hq _).le]

theorem center_scalar (a x : ℂ) (M : ℝ) :
    ‖a - (↑(M/2 : ℝ) : ℂ) * x‖^2 =
      ‖a‖^2 + (M/2)^2 * ‖x‖^2 - M * (conj x * a).re := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
    Complex.conj_im]
  ring

theorem center_energy (A : Mat n) (M : ℝ) (x : Fin n → ℂ) :
    energy ((A - (↑(M/2 : ℝ) : ℂ) • (1 : Mat n)) *ᵥ x) =
    energy (A *ᵥ x) + (M/2)^2 * energy x - M * (star x ⬝ᵥ A *ᵥ x).re := by
  rw [sub_mulVec, Matrix.smul_mulVec, one_mulVec, dotProduct, Complex.re_sum]
  simp only [energy, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, center_scalar, sum_sub_distrib,
    sum_add_distrib, ← mul_sum, Pi.star_apply, Complex.star_def]

theorem centered_bound (W : Mat n)
    (hw : ∀ z, energy (W *ᵥ z) ≤ M * energy z) :
    Bounded (W * Wᴴ - (↑(M/2 : ℝ) : ℂ) • (1 : Mat n)) (M/2) := by
  intro x
  rw [center_energy, ← mulVec_mulVec, dotProduct_mulVec,
    show star x ᵥ* W = star (Wᴴ *ᵥ x) by rw [star_mulVec, conjTranspose_conjTranspose], dot_energy]
  linarith [hw (Wᴴ *ᵥ x)]

theorem weighted_gram (V : Mat n) (q : Fin n → ℝ) :
    weighted V q * (weighted V q)ᴴ = scale (V * Vᴴ) q := by
  rw [weighted, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc V]
  ext i j : 1
  rw [diagonal_conjTranspose, diagonal_mul, mul_diagonal]
  simp [scale, mul_assoc]


/-- Subtracts the reciprocal-weight diagonal used in the centered positive semidefinite estimate. -/
@[expose] noncomputable def shifted (A : Mat n) (q : Fin n → ℝ) (M : ℝ) :=
  A - diagonal (fun i => (↑(M/2 / q i : ℝ) : ℂ))

theorem scale_shifted (A : Mat n) (M : ℝ) (hq : ∀ i, 0 < q i) :
    scale (shifted A q M) q = scale A q - (↑(M/2 : ℝ) : ℂ) • (1 : Mat n) := by
  ext i j : 1
  by_cases hij : i = j
  · subst j
    simp only [scale, shifted, of_apply, Matrix.sub_apply, diagonal_apply_eq, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one]
    have h : (Real.sqrt (q i) : ℂ)^2 = q i := by exact_mod_cast Real.sq_sqrt (hq i).le
    have hh : (q i : ℂ) ≠ 0 := by exact_mod_cast (hq i).ne'
    rw [mul_sub, sub_mul, sub_right_inj, Complex.ofReal_div, mul_right_comm, ← sq, h]
    exact mul_div_cancel₀ _ hh
  · simp [scale, shifted, Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]

theorem Capped.signed (h : Capped V q M) (hm : 0 ≤ M) (hq : ∀ i, 0 < q i) :
    LiebAll.Cycles.SignedHypothesis (V * Vᴴ) (cost q) (frobSq (V * Vᴴ) q) M (saving n) := by
  apply Phase.signed (D := shifted (V * Vᴴ) q M) _ _ q hq _ hm
  · intro i j hij
    simp [shifted, diagonal_apply_ne _ hij]
  · intro i j
    have he := (isHermitian_mul_conjTranspose_self V).apply j i
    by_cases hij : i = j
    · subst j
      simp [shifted, ← Complex.star_def, he]
    · simp only [shifted, Matrix.sub_apply, diagonal_apply_ne _ hij,
        diagonal_apply_ne _ (Ne.symm hij), sub_zero]
      exact ((isHermitian_mul_conjTranspose_self V).apply i j).symm
  · rw [scale_shifted _ _ hq, ← weighted_gram]
    exact centered_bound _ (h.weighted_energy hq)

end Lieb.Frame
