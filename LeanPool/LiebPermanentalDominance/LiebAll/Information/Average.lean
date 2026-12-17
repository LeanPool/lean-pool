/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Information.Row

/-! # Averaging the information inequality over ordered pairs -/

public section
namespace Lieb.Information
open Matrix Finset Lieb.Frame
open scoped ComplexOrder

variable {n : ℕ} {t l h m v R : ℝ}

/-- The rational deletion penalty at interpolation parameter h. -/
@[expose] noncomputable def penalty (h : ℝ) := 1 + 1/(1-2*h/5)

/-- The deletion-ratio constraint connecting single and double deletions along the interpolation
path. -/
@[expose] def Deletion (A : Mat (n + 2)) : Prop :=
  ∀ {t : ℝ}, 0 < t → t < 1 → ∀ (i : Fin (n+2)) (j : Fin (n+1)),
    1 - penalty t * (1 - (pathDelRatio A i t + pathDelRatio A (i.succAbove j) t)/2) ≤
      pathDelRatio₂ A i j t

/-- The scalar first-and-second-deletion comparison evaluated at two ratios. -/
@[expose] noncomputable def price (m v h x y : ℝ) :=
  (m+v) * (1-penalty h*((x+y)/2)) - v*(1-x)

/-- The sum of the deletion comparisons weighted by off-diagonal matrix mass. -/
@[expose] noncomputable def pairSum (A : Mat n) (f : Fin n → ℝ) (m v h : ℝ) :=
  ∑ i, ∑ j, off A i j * price m v h (f i) (f j)

/-- The off-diagonal row-mass average with weights supplied by the given function. -/
@[expose] noncomputable def moment (A : Mat n) (f : Fin n → ℝ) :=
  ∑ i, rowSq A 1 i * f i

theorem dot_rows (A : Mat n) (f : Fin n → ℝ) :
    ∑ i, ∑ j, off A i j * f i = moment A f := by
  simp only [moment, rowSq, Pi.one_apply, one_mul, sum_mul]

theorem dot_cols {A : Mat n} (ha : A.IsHermitian) (f : Fin n → ℝ) :
    ∑ i, ∑ j, off A i j * f j = moment A f := by
  rw [sum_comm, ← dot_rows]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [off_symm ha]

theorem pairSum_eq {A : Mat n} (ha : A.IsHermitian) (f : Fin n → ℝ) (m v h : ℝ) :
    pairSum A f m v h = m * mass A 1 + v * moment A f - (m+v)*penalty h * moment A f := by
  have he (i j : Fin n) : off A i j * price m v h (f i) (f j) =
      m * off A i j + v * (off A i j * f i) -
      (m+v)*penalty h/2 * (off A i j * f i + off A i j * f j) := by
    unfold price
    ring
  have hmass : ∑ i, ∑ j, off A i j = mass A 1 := by simp [mass, rowSq]
  simp only [pairSum, he, sum_sub_distrib, sum_add_distrib, ← mul_sum, dot_rows,
    dot_cols ha, hmass]
  ring

theorem deficit_nonneg {A : Mat (n + 1)} (ha : A.PosSemidef) (hd : ∀ i, A i i = 1)
    (ht : 0 < t) (hu : t < 1) (i : Fin (n + 1)) :
    0 ≤ deficit A t i := sub_nonneg.mpr (pathDelRatio_le_one ha hd ht.le hu.le i)

theorem pair_lower {A : Mat (n + 2)} (ha : A.PosSemidef) (hd : ∀ i, A i i = 1)
    (ht : 0 < t) (hh : t ≤ h) (hu : h < 1) (hdels : Deletion A)
    (hm : 0 ≤ m) (hv : 0 ≤ v) (i : Fin (n + 2)) :
    ∑ j, off A i j * price m v h (deficit A t i) (deficit A t j) ≤
    ∑ j, ‖offCol A i j‖^2 * ((m+v)*pathDelRatio₂ A i j t - v * pathDelRatio A i t) := by
  rw [Fin.sum_univ_succAbove _ i]
  simp only [off, ite_true, zero_mul, zero_add, Ne.symm (Fin.succAbove_ne i _),
    ite_false, offCol]
  refine sum_le_sum fun j _ => ?_
  have he := off_symm ha.isHermitian i (i.succAbove j)
  simp only [off, ite_eq_right (Fin.succAbove_ne i j).symm,
    ite_eq_right (Fin.succAbove_ne i j)] at he
  rw [he]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have hp : penalty t ≤ penalty h := by
    unfold penalty
    gcongr; linarith
  have hu' := hh.trans_lt hu
  have hj := hdels ht hu' i j
  have hd' := add_nonneg (deficit_nonneg ha hd ht hu' i)
    (deficit_nonneg ha hd ht hu' (i.succAbove j))
  unfold price
  rw [deficit, deficit, sub_sub_cancel]
  refine sub_le_sub ?_ le_rfl
  apply mul_le_mul_of_nonneg_left _ (add_nonneg hm hv)
  refine le_trans ?_ hj
  unfold deficit at hd'
  rw [show 1 - (pathDelRatio A i t + pathDelRatio A (i.succAbove j) t)/2 =
    ((1-pathDelRatio A i t)+(1-pathDelRatio A (i.succAbove j) t))/2 by ring]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right hp (div_nonneg hd' (by norm_num))) _

end Lieb.Information
