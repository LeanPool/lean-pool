/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.WalkLaw
public import LeanPool.EffectiveBGT.Bounds
public import Mathlib.Algebra.Order.Star.Real

/-! Euclidean length on the coordinate spaces of the spectral lemmas. -/

@[expose] public noncomputable section
namespace BGT.Walks
open Finset Matrix Spectral
open scoped Pointwise

variable {ι J G : Type} [Fintype ι]

/-- The Euclidean length of a vector on a finite coordinate set. -/
def len (v : ι → ℝ) : ℝ := Real.sqrt (normSq v)

theorem len_nn (v : ι → ℝ) : 0 ≤ len v := Real.sqrt_nonneg _

theorem len_sq (v : ι → ℝ) : len v ^ 2 = normSq v :=
  Real.sq_sqrt (normSq_nonneg _)

@[simp] theorem len_zero : len (0 : ι → ℝ) = 0 := by simp [len, normSq]

@[simp] theorem len_neg (x : ι → ℝ) : len (-x) = len x := by simp [len, normSq]

theorem dot_self (v : ι → ℝ) : v ⬝ᵥ v = len v ^ 2 := by
  rw [len_sq]; simp only [normSq, dotProduct, sq]

theorem dot_le (v w : ι → ℝ) : |v ⬝ᵥ w| ≤ len v * len w := by
  apply le_of_sq_le_sq _ (mul_nonneg (len_nn v) (len_nn w))
  rw [sq_abs, mul_pow, len_sq, len_sq]
  exact sum_mul_sq_le_sq_mul_sq univ v w

theorem len_add_sq (v w : ι → ℝ) :
    len (v + w) ^ 2 = len v ^ 2 + len w ^ 2 + 2 * (v ⬝ᵥ w) := by
  rw [← dot_self, add_dotProduct, dotProduct_add, dotProduct_add, dot_self, dot_self,
    dotProduct_comm w v]
  ring

theorem len_sub_sq (v w : ι → ℝ) :
    len (v - w) ^ 2 = len v ^ 2 + len w ^ 2 - 2 * (v ⬝ᵥ w) := by
  rw [sub_eq_add_neg, len_add_sq, len_neg, dotProduct_neg]
  ring

theorem len_add (v w : ι → ℝ) : len (v + w) ≤ len v + len w := by
  apply le_of_sq_le_sq _ (add_nonneg (len_nn v) (len_nn w))
  rw [len_add_sq]
  linarith only [(abs_le.mp (dot_le v w)).2]

theorem len_sub (v w : ι → ℝ) : len (v - w) ≤ len v + len w := by
  rw [sub_eq_add_neg]
  simpa only [len_neg] using len_add v (-w)

theorem len_comm (v w : ι → ℝ) : len (v - w) = len (w - v) := by
  rw [← len_neg, neg_sub]

theorem len_diff (v w : ι → ℝ) : len v - len w ≤ len (v - w) := by
  rw [sub_le_iff_le_add]
  simpa only [sub_add_cancel] using len_add (v - w) w

theorem len_smul (t : ℝ) (v : ι → ℝ) : len (t • v) = |t| * len v := by
  have a : normSq (t • v) = t ^ 2 * normSq v := by
    simp [normSq, mul_pow, mul_sum]
  rw [len, a, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, len]

theorem len_le {v : ι → ℝ} {a : ℝ} (ha : 0 ≤ a) (h : normSq v ≤ a ^ 2) : len v ≤ a :=
  le_of_sq_le_sq ((len_sq v).le.trans h) ha

theorem op_len {M : Matrix ι ι ℝ} {a : ℝ} (ha : 0 ≤ a) (h : OpSq M (a ^ 2)) (v : ι → ℝ) :
    len (M *ᵥ v) ≤ a * len v :=
  len_le (mul_nonneg ha (len_nn v)) (by rw [mul_pow, len_sq]; exact h v)

theorem len_one_sub {Q : Matrix ι ι ℝ} [DecidableEq ι] (id : Q * Q = Q) (st : star Q = Q)
    (v : ι → ℝ) : len (Q *ᵥ v) ^ 2 + len ((1 - Q) *ᵥ v) ^ 2 = len v ^ 2 := by
  have tr : Qᵀ = Q := by simpa [Matrix.star_eq_conjTranspose] using st
  have e : v ⬝ᵥ Q *ᵥ v = len (Q *ᵥ v) ^ 2 := by
    rw [← dot_self, dotProduct_mulVec (Q *ᵥ v), ← mulVec_transpose, tr, mulVec_mulVec, id,
      dotProduct_comm]
  rw [sub_mulVec, one_mulVec, len_sub_sq, e]
  ring

open Classical in
theorem len_proj {Q : Matrix ι ι ℝ} (id : Q * Q = Q) (st : star Q = Q)
    (v : ι → ℝ) : len (Q *ᵥ v) ≤ len v :=
  le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans_eq (len_one_sub id st v))
    (len_nn _)

/-- The normalized direction of a vector, using Lean's totalized inverse at zero. -/
def direction (v : ι → ℝ) : ι → ℝ := (len v)⁻¹ • v

theorem len_dir (v : ι → ℝ) : len (direction v) ≤ 1 := by
  rw [direction, len_smul, abs_of_nonneg (inv_nonneg.mpr (len_nn v))]
  rcases (len_nn v).eq_or_lt with h | h
  · rw [← h]; norm_num
  rw [inv_mul_cancel₀ h.ne']

theorem dot_dir (v w : ι → ℝ) : v ⬝ᵥ direction w = (v ⬝ᵥ w) / len w := by
  rw [direction, dotProduct_smul, smul_eq_mul, mul_comm, div_eq_mul_inv]

/-- The vector obtained by taking the mean of each coordinate. -/
def Law.meanVec (P : Law G) (f : G → ι → ℝ) : ι → ℝ := fun i => P.avg fun x => f x i

theorem Law.dot_mean (P : Law G) (v : ι → ℝ) (f : G → ι → ℝ) :
    v ⬝ᵥ P.meanVec f = P.avg (fun x => v ⬝ᵥ f x) := by
  simp only [dotProduct, P.sum, P.mul, Law.meanVec]

theorem Law.mean_mulVec (P : Law G) (M : Matrix J ι ℝ) (f : G → ι → ℝ) :
    P.meanVec (fun x => M *ᵥ f x) = M *ᵥ P.meanVec f := by
  funext i
  exact (P.dot_mean _ f).symm

variable [DecidableEq ι]

theorem moved_len (σ : Equiv.Perm ι) (v : ι → ℝ) : len (shift σ *ᵥ v) = len v := by
  unfold len normSq
  simp only [Local.Paths.shift_apply]
  exact congrArg Real.sqrt (Equiv.sum_comp σ.symm (fun i => v i ^ 2))

theorem moved_dot (σ : Equiv.Perm ι) (v w : ι → ℝ) :
    (shift σ *ᵥ v) ⬝ᵥ (shift σ *ᵥ w) = v ⬝ᵥ w := by
  simp only [dotProduct, Local.Paths.shift_apply]
  exact Equiv.sum_comp σ.symm (fun i => v i * w i)

theorem moved_adj (σ : Equiv.Perm ι) (v w : ι → ℝ) :
    (shift σ *ᵥ v) ⬝ᵥ w = v ⬝ᵥ (shift σ.symm *ᵥ w) := by
  have e : shift σ *ᵥ (shift σ.symm *ᵥ w) = w := by
    funext i
    simp [Local.Paths.shift_apply]
  exact (congrArg ((shift σ *ᵥ v) ⬝ᵥ ·) e.symm).trans (moved_dot σ v _)

end BGT.Walks
