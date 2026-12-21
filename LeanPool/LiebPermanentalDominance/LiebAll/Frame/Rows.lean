/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Frame.Center

/-! # Squared row norms under the cap -/

public section

namespace Lieb.Frame
open Matrix Finset Phase Matching
open scoped ComplexConjugate
variable {n : ℕ} {V A : Mat n} {q : Fin n → ℝ} {M : ℝ}

/-- The squared magnitude of an off-diagonal entry, with zero on the diagonal. -/
@[expose] noncomputable def off (A : Mat n) (i j : Fin n) :=
  if i = j then 0 else ‖A i j‖^2

/-- The weighted squared magnitude of a column. -/
@[expose] noncomputable def load (A : Mat n) (q : Fin n → ℝ) (i : Fin n) :=
  ∑ j, q j * ‖A j i‖^2

/-- The retention-weighted off-diagonal mass of one row. -/
@[expose] noncomputable def rowSq (A : Mat n) (q : Fin n → ℝ) (i : Fin n) :=
  ∑ j, q i * q j * off A i j

/-- The total retention-weighted off-diagonal mass. -/
@[expose] noncomputable def mass (A : Mat n) (q : Fin n → ℝ) := ∑ i, rowSq A q i

/-- The factor that relates a coordinate to its retention weight. -/
@[expose] noncomputable def ratio (x : ℝ) := 2 / (1+x^2)

theorem retention_eq (x : ℝ) : retention x = x * ratio x := by
  rw [retention, ratio]; ring

theorem retention_le (x : ℝ) : retention x ≤ 1 := by
  rw [retention, div_le_one (by positivity)]
  nlinarith [sq_nonneg (1-x)]

theorem cost_nonneg (hq : ∀ i, 0 < q i) : 0 ≤ cost q := by
  apply neg_nonneg.mpr
  exact sum_nonpos fun i _ => Real.log_nonpos (retention_pos (hq i)).le (retention_le _)

theorem off_nonneg (A : Mat n) (i j : Fin n) : 0 ≤ off A i j := by
  unfold off; split <;> positivity

theorem off_symm (ha : A.IsHermitian) (i j : Fin n) : off A i j = off A j i := by
  unfold off
  rw [← ha.apply i j, norm_star]
  simp only [eq_comm (a := i)]

theorem rowSq_nonneg (A : Mat n) (hq : ∀ i, 0 ≤ q i) (i : Fin n) : 0 ≤ rowSq A q i :=
  sum_nonneg fun j _ => mul_nonneg (mul_nonneg (hq i) (hq j)) (off_nonneg A i j)

theorem rowSq_eq (ha : A.IsHermitian) (hd : ∀ i, A i i = 1) (q : Fin n → ℝ) (i : Fin n) :
    rowSq A q i = q i * (load A q i - q i) := by
  have h : load A q i = (∑ j, q j * off A i j) + q i := by
    conv_rhs => rhs; rw [← Fintype.sum_ite_eq i q]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · subst j; simp [off, hd]
    · simp only [off, ite_eq_right hij, ← ha.apply i j, norm_star, add_zero]
  rw [h, add_sub_cancel_right, mul_sum]
  exact sum_congr rfl fun _ _ => (mul_assoc _ _ _)

theorem load_lower (hd : ∀ i, A i i = 1) (hq : ∀ i, 0 ≤ q i) (i : Fin n) :
    q i ≤ load A q i := by
  have he : q i = q i * ‖A i i‖^2 := by simp [hd]
  exact he.trans_le (single_le_sum (f := fun j => q j * ‖A j i‖^2)
    (fun j _ => mul_nonneg (hq j) (sq_nonneg _)) (mem_univ i))

theorem Capped.load_le (h : Capped V q M) (hd : ∀ i, (V * Vᴴ) i i = 1) (i : Fin n) :
    load (V * Vᴴ) q i ≤ M := by
  have he : energy (star (V i)) = 1 := by
    have hu := congrArg Complex.re (hd i)
    rw [Matrix.mul_apply, Complex.re_sum, Complex.one_re] at hu
    refine Eq.trans ?_ hu
    refine sum_congr rfl fun j _ => ?_
    rw [Pi.star_apply, norm_star, conjTranspose_apply, Complex.star_def, Complex.mul_conj,
      Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hu := h.projector (star (V i))
  rw [he, mul_one] at hu
  exact hu

theorem frobSq_eq (A : Mat n) (q : Fin n → ℝ) :
    frobSq A q = mass A (fun i => retention (q i)) := by
  rw [frobSq, edges, sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases h : i = j <;> simp [off, edgeMass, h]

theorem frobSq_nonneg (A : Mat n) (hq : ∀ i, 0 < q i) : 0 ≤ frobSq A q := by
  rw [frobSq_eq]
  exact sum_nonneg fun i _ => rowSq_nonneg _ (fun j => (retention_pos (hq j)).le) i


theorem weighted_rowSq (ha : A.IsHermitian) (q w : Fin n → ℝ) :
    ∑ i, w i * rowSq A q i = ∑ i, ∑ j, ((w i + w j)/2) * (q i * q j * off A i j) := by
  let g := fun i j => w i * (q i * q j * off A i j)
  have h : (∑ i, ∑ j, g i j) = ∑ i, ∑ j, g j i := sum_comm
  have hg : (∑ i, w i * rowSq A q i) = ∑ i, ∑ j, g i j := by
    simp only [g, rowSq, mul_sum]
  rw [hg, show (∑ i, ∑ j, g i j) = ((∑ i, ∑ j, g i j) + ∑ i, ∑ j, g j i) / 2 by linarith]
  simp only [← sum_add_distrib, sum_div]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  unfold g
  rw [off_symm ha j i]
  ring

theorem frobSq_le_rows (ha : A.IsHermitian) (hq : ∀ i, 0 ≤ q i) :
    frobSq A q ≤ ∑ i, ratio (q i)^2 * rowSq A q i := by
  rw [frobSq_eq, weighted_rowSq ha]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  simp only [retention_eq]
  have h : ratio (q i) * ratio (q j) ≤ (ratio (q i)^2 + ratio (q j)^2)/2 := by
    nlinarith [sq_nonneg (ratio (q i) - ratio (q j))]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h
    (mul_nonneg (mul_nonneg (hq i) (hq j)) (off_nonneg A i j)))
  ring

theorem mass_thin (ha : A.IsHermitian) (hq : ∀ i, 0 ≤ q i)
    (t : Fin n → ℝ) {d : ℝ} (ht : ∀ i, t i ≤ d) :
    d^2 * mass A q - 2*d * (∑ i, (d - t i) * rowSq A q i) ≤
      mass A (fun i => q i * t i) := by
  have he : d^2 * mass A q - 2*d * (∑ i, (d - t i) * rowSq A q i) =
      ∑ i, (d^2 - 2*d*(d - t i)) * rowSq A q i := by
    simp only [mass, mul_sum, ← sum_sub_distrib, sub_mul, mul_assoc]
  rw [he, weighted_rowSq ha]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  have h : ((d^2 - 2*d*(d-t i)) + (d^2 - 2*d*(d-t j)))/2 ≤ t i * t j := by
    nlinarith [mul_nonneg (sub_nonneg.mpr (ht i)) (sub_nonneg.mpr (ht j))]
  refine (mul_le_mul_of_nonneg_right h
    (mul_nonneg (mul_nonneg (hq i) (hq j)) (off_nonneg A i j))).trans_eq ?_
  ring

end Lieb.Frame
