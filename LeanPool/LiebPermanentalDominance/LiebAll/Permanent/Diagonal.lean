/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Permanent.Tilt

/-! # The permanent bound in covariance eigen-coordinates -/

public section

namespace Lieb.Frame
open Matrix Finset MeasureTheory
open scoped ComplexOrder
variable {n : ℕ} {V : Mat n} {p x : Fin n → ℝ}

/-- The entries of a frame row after scaling each column by the square root of its coordinate
weight. -/
@[expose] noncomputable def tiltedRow (V : Mat n) (x : Fin n → ℝ) (i j : Fin n) :=
  V i j * Real.sqrt (x j)

theorem row_energy (V : Mat n) (i : Fin n) : Phase.energy (V i) = ((V * Vᴴ) i i).re := by
  rw [Matrix.mul_apply, Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [conjTranspose_apply, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

theorem tilted_energy (V : Mat n) (hx : ∀ j, 0 < x j) (i : Fin n) :
    Phase.energy (tiltedRow V x i) = ∑ j, ‖V i j‖^2 * x j := by
  refine sum_congr rfl fun j _ => ?_
  rw [tiltedRow, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hx j).le]

theorem tilt_integral (V : Mat n) (hx : ∀ j, 0 < x j)
    (hp : ∀ i, 0 ≤ p i) (hu : ∀ i, p i ≤ 1) :
    ∫ z, (∏ j, tilt x j z) * ∏ i, factor (p i) (tiltedRow V x i) z
      ∂stdComplexGaussian (Fin n) = (thin (V * Vᴴ) p).permanent.re := by
  have hF : Measurable (integrand V p) := by
    unfold integrand mulVec dotProduct
    fun_prop
  rw [← (integral_thin V hp hu).2, integral_stdComplexGaussian_tilt hx hF]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [tilt, factor, tiltedRow, integrand, mulVec, dotProduct, mul_assoc]

theorem diagonal_lower (hd : ∀ i, (V * Vᴴ) i i = 1) (hx : ∀ j, 1 ≤ x j)
    (hp : ∀ i, 0 ≤ p i) (hu : ∀ i, p i ≤ 1) :
    (∑ j, (Real.log (x j) - (x j - 1))) +
      (∑ i, gain (p i) (∑ j, ‖V i j‖^2 * x j)) ≤ Real.log (V * Vᴴ).permanent.re := by
  have hx' (j) := one_pos.trans_le (hx j)
  have hw (i) : 0 < Phase.energy (tiltedRow V x i) := by
    have he : Phase.energy (V i) = 1 := by rw [row_energy, hd, Complex.one_re]
    rw [tilted_energy V hx']
    refine one_pos.trans_le (he.symm.trans_le ?_)
    exact sum_le_sum fun j _ => le_mul_of_one_le_right (sq_nonneg _) (hx j)
  have hf := fun i => log_factor (hp i) (hu i) (hw i)
  have hG := tilt_integral V hx' hp hu
  have hpos := one_pos.trans_le (one_le_permanent_of_corr (thin_psd V hu) (thin_diag hd hp))
  have h := product_jensen (μ := stdComplexGaussian (Fin n))
    (tilt x) (fun i => factor (p i) (tiltedRow V x i))
    (fun i => ae_of_all _ fun _ => mul_pos (hx' i) (Real.exp_pos _))
    (fun i => (hf i).1) (fun i => (log_tilt hx' i).1) (fun i => (hf i).2.1)
    (hpos.trans_eq hG.symm)
  simp_rw [hG, fun j => (log_tilt hx' j).2, fun i => (hf i).2.2, tilted_energy V hx'] at h
  exact h.trans (Real.log_le_log hpos (thin_le (posSemidef_self_mul_conjTranspose V) hd hp hu))

end Lieb.Frame
