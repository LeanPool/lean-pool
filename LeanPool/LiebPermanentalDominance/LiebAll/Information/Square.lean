/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Information.Minor
import Mathlib.Tactic.FieldSimp

/-! # Completing the square in the permanent Hessian

Retain the square discarded in `quadratic_prod_factor_ge` and pair it
with the missing Gaussian coordinate. Its cross term is a sum of
cofactors of the original matrix.
-/

public section
namespace Lieb.Information
open Matrix Finset MeasureTheory
open scoped ComplexConjugate

variable {n : ℕ} {c : ℝ}

/-- The linear complex score formed from the normalized coordinates. -/
@[expose] noncomputable def score (c : ℝ) (η u : Fin n → ℂ) :=
  ∑ j, η j / ((‖η j‖^2+c : ℝ) : ℂ) * star (u j)

/-- The diagonal correction term in the score-square expansion. -/
@[expose] noncomputable def correction (c : ℝ) (η u : Fin n → ℂ) :=
  c * ∑ j, ‖u j‖^2 * (weight c η / (‖η j‖^2+c)^2)

/-- The mixed cofactor term between one distinguished coordinate and the remaining coordinates. -/
@[expose] noncomputable def mixed (c : ℝ) (η : Fin (n + 1) → ℂ) (i : Fin (n + 1))
    (u : Fin n → ℂ) := ∑ j, star (u j) * cofactor c η (i.succAbove j) i

theorem quad_eq (hc : 0 < c) (η u : Fin n → ℂ) :
    (quad c η u).re = weight c η * ‖score c η u‖^2 + correction c η u := by
  unfold quad cofactor
  simp_rw [prod_factor_eq η hc]
  set w : Fin n → ℂ := fun l => ((‖η l‖ ^ 2 + c : ℝ) : ℂ) with hw
  set Wc : ℂ := ∏ l, w l with hWc
  have hwj : ∀ l, ((‖η l‖ ^ 2 + c : ℝ) : ℂ) = w l := fun l => rfl
  simp only [hwj]
  set S : ℂ := ∑ k, η k / w k * star (u k) with hS
  have hwne : ∀ l, w l ≠ 0 := fun l => by
    simp only [hw]; exact_mod_cast (by positivity : (0 : ℝ) < ‖η l‖ ^ 2 + c).ne'
  have hstarS : star S = ∑ k, star (η k / w k) * u k := by
    rw [hS, star_sum]
    exact sum_congr rfl fun k _ => by rw [star_mul', star_star, mul_comm]
  have h1 : ∀ j, ∑ k, (Wc * (η j / w j) * star (η k / w k) +
      (if j = k then (c : ℂ) * Wc / w j ^ 2 else 0)) * u k =
      Wc * (η j / w j) * star S + (c : ℂ) * Wc / w j ^ 2 * u j := fun j => by
    simp only [add_mul, sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, hstarS, Finset.mul_sum, mul_assoc]
  simp_rw [h1, mul_add, sum_add_distrib]
  have h2 : ∑ j, star (u j) * (Wc * (η j / w j) * star S) = Wc * S * star S := by
    simp only [hS, Finset.sum_mul, Finset.mul_sum]
    refine sum_congr rfl fun j _ => ?_; ring
  have hWreal : Wc = ((∏ l, (‖η l‖ ^ 2 + c) : ℝ) : ℂ) := by simp [hWc, hw]
  have h3 : ∀ j, star (u j) * ((c : ℂ) * Wc / w j ^ 2 * u j) =
      ((c * (‖u j‖ ^ 2 * ((∏ l, (‖η l‖ ^ 2 + c)) / (‖η j‖ ^ 2 + c) ^ 2)) : ℝ) : ℂ) := fun j => by
    rw [hWreal, hw]
    have : star (u j) * u j = (‖u j‖ : ℂ) ^ 2 := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
    push_cast
    rw [← this]; ring
  have h4 : Wc * S * star S = ((∏ l, (‖η l‖ ^ 2 + c)) * ‖S‖ ^ 2 : ℝ) := by
    rw [hWreal, mul_assoc, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; ring
  simp_rw [h2, h3, h4]
  rw [Complex.add_re, ← Complex.ofReal_sum, Complex.ofReal_re, Complex.ofReal_re, ← mul_sum]
  rfl

theorem mixed_eq (hc : 0 < c) (η : Fin (n + 1) → ℂ) (i : Fin (n + 1)) (u : Fin n → ℂ) :
    mixed c η i u = (weight c (η ∘ i.succAbove) : ℂ) *
      score c (η ∘ i.succAbove) u * star (η i) := by
  rw [mixed, score, mul_sum, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [cofactor, prod_factor_eq η hc, ite_eq_right (Fin.succAbove_ne i j), add_zero,
    ← Complex.ofReal_prod]
  change star (u j) * ((weight c η : ℂ) * _ * _) = _
  rw [weight_split η i, Complex.ofReal_mul, star_div₀, Complex.star_def,
    Complex.conj_ofReal]
  have hn : ((‖η i‖^2+c : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 0 < ‖η i‖^2+c).ne'
  simp only [Function.comp_apply]
  field_simp

theorem complete (x y : ℂ) (a : ℝ) :
    2*a*(x*star y).re - a^2*‖y‖^2 ≤ ‖x‖^2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.star_def, Complex.mul_re,
    Complex.conj_re, Complex.conj_im]
  linarith [sq_nonneg (x.re-a*y.re), sq_nonneg (x.im-a*y.im)]

theorem correction_le (hc : 0 < c) (η : Fin (n + 1) → ℂ) (i : Fin (n + 1)) (u : Fin n → ℂ)
    (a : ℝ) :
    correction c (η ∘ i.succAbove) u ≤ (quad c (η ∘ i.succAbove) u).re -
      2*a*(mixed c η i u).re + a^2*(weight c η - c*weight c (η ∘ i.succAbove)) := by
  rw [quad_eq hc, mixed_eq hc, mul_assoc (weight _ _ : ℂ), Complex.re_ofReal_mul,
    weight_split η i]
  linarith only [mul_le_mul_of_nonneg_left
    (complete (score c (η ∘ i.succAbove) u) (η i) a) (weight_nonneg hc (η ∘ i.succAbove))]

end Lieb.Information
