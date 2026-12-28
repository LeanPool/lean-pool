/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.LinearAlgebra.Vandermonde

import Mathlib.Order.Interval.Finset.Fin

/-! # Vandermonde bound for the equispaced Karlin–McGregor determinant

For starting points `x i = ε i` the Karlin–McGregor determinant of unit-time Gaussian kernels
factors as a Vandermonde determinant in `u j = exp (ε y j)`. Combined with the drift tilt of the
package formula `PathLaws.drifted_chamber_survival_integral`, this gives the pointwise bound

`tilt(y) · det [p₁(ε i, y j)] ≤ (∏_{i<j} ε (y j - y i)) · ∏ j, p₁(ξ j + ε j, y j)`

on the ordered chamber, the computation behind [DZ, Lemma 4.3] and [Ham22, Proposition 3.1]. -/

public section

open MeasureTheory ProbabilityTheory Finset Real
open scoped NNReal

namespace KPZIdentification.DZ.Brownian

private theorem chamberVdm_exp_sub_exp_le {a b : ℝ} :
    exp b - exp a ≤ (b - a) * exp b := by
  have h := add_one_le_exp (a - b)
  calc exp b - exp a = exp b * (1 - exp (a - b)) := by
        rw [mul_sub, mul_one, ← exp_add, add_sub_cancel]
    _ ≤ exp b * (b - a) := mul_le_mul_of_nonneg_left (by linarith) (exp_pos b).le
    _ = (b - a) * exp b := mul_comm _ _

private theorem chamberVdm_entry (ε : ℝ) (i : ℕ) (y : ℝ) :
    gaussianPDFReal (ε * (i : ℝ)) 1 y =
      exp (-(ε * (i : ℝ)) ^ 2 / 2) *
        ((Real.sqrt (2 * π))⁻¹ * exp (-y ^ 2 / 2) * exp (ε * y) ^ i) := by
  rw [gaussianPDFReal_def, ← exp_natCast_mul]
  simp only [NNReal.coe_one, mul_one]
  rw [mul_left_comm, mul_assoc, ← exp_add, ← exp_add]
  congr 2
  ring

private theorem chamberVdm_prod_Ioi {n : ℕ} (f : Fin n → ℝ) :
    (∏ i : Fin n, ∏ j ∈ Ioi i, f j) = ∏ j : Fin n, f j ^ (j : ℕ) := by
  rw [Finset.prod_comm' (t' := univ) (s' := fun j => Iio j)]
  · apply Finset.prod_congr rfl
    intro j _
    rw [Finset.prod_const, Fin.card_Iio]
  · intro i j
    simp only [mem_univ, mem_Ioi, mem_Iio, true_and, and_true]

private theorem chamberVdm_factor (ε ξ y : ℝ) (j : ℕ) :
    exp (ξ * (y - ε * (j : ℝ)) - ξ ^ 2 * ((1 : ℝ≥0) : ℝ) / 2) *
        (exp (-(ε * (j : ℝ)) ^ 2 / 2) *
          ((Real.sqrt (2 * π))⁻¹ * exp (-y ^ 2 / 2)) * exp (ε * y) ^ j) =
      gaussianPDFReal (ξ + ε * (j : ℝ)) 1 y := by
  rw [gaussianPDFReal_def, ← exp_natCast_mul]
  simp only [NNReal.coe_one, mul_one]
  rw [show ∀ A B c C D : ℝ, exp A * (exp B * (c * exp C) * exp D) = c * exp (A + B + C + D) by
    intro A B c C D
    rw [exp_add, exp_add, exp_add]
    ring]
  congr 2
  ring

/-- The pointwise Karlin–McGregor bound for equispaced starting points on the ordered chamber. -/
theorem equispaced_chamber_det_le {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (ξ y : Fin n → ℝ)
    (hy : StrictMono y) :
    exp (∑ i, (ξ i * (y i - ε * ((i : ℕ) : ℝ)) - ξ i ^ 2 * ((1 : ℝ≥0) : ℝ) / 2)) *
        Matrix.det (Matrix.of fun i j : Fin n => gaussianPDFReal (ε * ((i : ℕ) : ℝ)) 1 (y j)) ≤
      (∏ i : Fin n, ∏ j ∈ Ioi i, (ε * (y j - y i))) *
        ∏ j : Fin n, gaussianPDFReal (ξ j + ε * ((j : ℕ) : ℝ)) 1 (y j) := by
  classical
  let r : Fin n → ℝ := fun i => exp (-(ε * ((i : ℕ) : ℝ)) ^ 2 / 2)
  let s : Fin n → ℝ := fun j => (Real.sqrt (2 * π))⁻¹ * exp (-y j ^ 2 / 2)
  let u : Fin n → ℝ := fun j => exp (ε * y j)
  let E : ℝ := exp (∑ i, (ξ i * (y i - ε * ((i : ℕ) : ℝ)) - ξ i ^ 2 * ((1 : ℝ≥0) : ℝ) / 2))
  -- Factor the determinant into row weights, column weights and a Vandermonde determinant.
  have hM : (Matrix.of fun i j : Fin n => gaussianPDFReal (ε * ((i : ℕ) : ℝ)) 1 (y j)) =
      Matrix.of fun i j => r i * (Matrix.of fun i j => s j *
        (Matrix.vandermonde u).transpose i j) i j := by
    ext i j
    simp only [Matrix.of_apply, Matrix.transpose_apply, Matrix.vandermonde_apply, r, s, u]
    rw [chamberVdm_entry]
  have hdet : Matrix.det (Matrix.of fun i j : Fin n =>
      gaussianPDFReal (ε * ((i : ℕ) : ℝ)) 1 (y j)) =
      (∏ i, r i) * ((∏ j, s j) * ∏ i : Fin n, ∏ j ∈ Ioi i, (u j - u i)) := by
    rw [hM, Matrix.det_mul_column, Matrix.det_mul_row, Matrix.det_transpose,
      Matrix.det_vandermonde]
  -- Bound each Vandermonde gap.
  have hgap : (∏ i : Fin n, ∏ j ∈ Ioi i, (u j - u i)) ≤
      ∏ i : Fin n, ∏ j ∈ Ioi i, (ε * (y j - y i) * u j) := by
    apply Finset.prod_le_prod₀
    · intro i _
      apply Finset.prod_nonneg
      intro j hj
      have hij : y i < y j := hy (mem_Ioi.1 hj)
      exact sub_nonneg.2 (exp_le_exp.2 (mul_le_mul_of_nonneg_left hij.le hε))
    · intro i _
      apply Finset.prod_le_prod₀
      · intro j hj
        have hij : y i < y j := hy (mem_Ioi.1 hj)
        exact sub_nonneg.2 (exp_le_exp.2 (mul_le_mul_of_nonneg_left hij.le hε))
      · intro j _
        have h := chamberVdm_exp_sub_exp_le (a := ε * y i) (b := ε * y j)
        simp only [u]
        calc exp (ε * y j) - exp (ε * y i) ≤ (ε * y j - ε * y i) * exp (ε * y j) := h
          _ = ε * (y j - y i) * exp (ε * y j) := by ring
  have hsplit : (∏ i : Fin n, ∏ j ∈ Ioi i, (ε * (y j - y i) * u j)) =
      (∏ i : Fin n, ∏ j ∈ Ioi i, (ε * (y j - y i))) * ∏ j : Fin n, u j ^ (j : ℕ) := by
    rw [← chamberVdm_prod_Ioi, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [Finset.prod_mul_distrib]
  -- The remaining Gaussian factors recombine into shifted Gaussian densities.
  have hgauss : E * ((∏ i, r i) * ((∏ j, s j) * ∏ j : Fin n, u j ^ (j : ℕ))) =
      ∏ j : Fin n, gaussianPDFReal (ξ j + ε * ((j : ℕ) : ℝ)) 1 (y j) := by
    simp only [E, exp_sum]
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    rw [← chamberVdm_factor ε (ξ j) (y j) (j : ℕ)]
    simp only [r, s, u]
    ring
  have hE : 0 ≤ E := (exp_pos _).le
  have hrs : 0 ≤ (∏ i, r i) * (∏ j, s j) :=
    mul_nonneg (Finset.prod_nonneg fun i _ => (exp_pos _).le)
      (Finset.prod_nonneg fun j _ => mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))
        (exp_pos _).le)
  change E * _ ≤ _
  rw [hdet, ← hgauss]
  calc E * ((∏ i, r i) * ((∏ j, s j) * ∏ i : Fin n, ∏ j ∈ Ioi i, (u j - u i)))
      = E * ((∏ i, r i) * (∏ j, s j)) * ∏ i : Fin n, ∏ j ∈ Ioi i, (u j - u i) := by ring
    _ ≤ E * ((∏ i, r i) * (∏ j, s j)) *
        ((∏ i : Fin n, ∏ j ∈ Ioi i, (ε * (y j - y i))) * ∏ j : Fin n, u j ^ (j : ℕ)) := by
      rw [← hsplit]
      exact mul_le_mul_of_nonneg_left hgap (mul_nonneg hE hrs)
    _ = _ := by ring

end KPZIdentification.DZ.Brownian
