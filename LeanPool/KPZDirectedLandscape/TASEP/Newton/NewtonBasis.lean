/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Newton.Pascal
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Roots

/-! Newton interpolation on consecutive integer sites. -/

public section

open Polynomial
open scoped BigOperators fwdDiff

namespace KPZDirectedLandscape.TASEP

private noncomputable def newtonInterpolant (d : ℕ) (f : ℤ → ℝ) (x : ℤ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (d + 1), C (Δ_[(1 : ℤ)]^[j] f x) * polyChoosePolynomial j

private theorem newtonInterpolant_natDegree_le (d : ℕ) (f : ℤ → ℝ) (x : ℤ) :
    (newtonInterpolant d f x).natDegree ≤ d := by
  unfold newtonInterpolant
  apply natDegree_sum_le_of_forall_le
  intro j hj
  exact (natDegree_C_mul_le _ _).trans
    ((polyChoosePolynomial_natDegree_le j).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))

private theorem intFwdDiff_iter_eq_sum (f : ℤ → ℝ) (j : ℕ) (x : ℤ) :
    Δ_[(1 : ℤ)]^[j] f x = ∑ i ∈ Finset.range (j + 1),
      (-1 : ℝ) ^ (j - i) * (j.choose i : ℝ) * f (x + i) := by
  rw [fwdDiff_iter_eq_sum_shift]
  simp only [nsmul_one, zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Int.cast_natCast]

private theorem newtonInterpolant_eval_natCast (d : ℕ) (f : ℤ → ℝ) (x : ℤ)
    (n : ℕ) (hn : n ≤ d) :
    (newtonInterpolant d f x).eval (n : ℝ) = f (x + n) := by
  have hb (j : ℕ) : (polyChoosePolynomial j).eval (n : ℝ) = (n.choose j : ℝ) := by
    simpa only [Int.cast_natCast, polyChoose_natCast] using
      eval_polyChoosePolynomial_intCast (n : ℤ) j
  simp only [newtonInterpolant, eval_finsetSum, eval_mul, eval_C, hb]
  have hsum := shift_eq_sum_fwdDiff_iter (1 : ℤ) f n x
  simp only [nsmul_eq_mul, mul_one, mul_comm (n.choose _ : ℝ)] at hsum
  rw [hsum]
  symm
  apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hn))
  intro j _ hj
  rw [Nat.choose_eq_zero_of_lt (by simpa only [Finset.mem_range, not_lt, Nat.succ_le_iff] using hj),
    Nat.cast_zero, mul_zero]

/-- A polynomial of degree at most `d` is given at every integer offset by its
first `d + 1` forward differences at the base point. -/
theorem eval_eq_sum_polyChoose (p : Polynomial ℝ) (d : ℕ) (hd : p.natDegree ≤ d) (x y : ℤ) :
    p.eval ((x : ℝ) + (y : ℝ)) =
      ∑ j ∈ Finset.range (d + 1), polyChoose y j *
        (∑ i ∈ Finset.range (j + 1),
          (-1 : ℝ) ^ (j - i) * (j.choose i : ℝ) * p.eval (↑(x + (i : ℤ)) : ℝ)) := by
  let f : ℤ → ℝ := fun z => p.eval (z : ℝ)
  have heq : p.comp (X + C (x : ℝ)) = newtonInterpolant d f x := by
    apply eq_of_natDegree_lt_card_of_eval_eq _ _
      (f := fun n : Fin (d + 1) => (n.val : ℝ))
      ((Nat.cast_injective (R := ℝ)).comp Fin.val_injective)
    · intro n
      rw [eval_comp, eval_add, eval_X, eval_C,
        newtonInterpolant_eval_natCast _ _ _ _ (Nat.le_of_lt_succ n.isLt)]
      simp only [f, Int.cast_add, Int.cast_natCast, add_comm]
    · rw [Fintype.card_fin]
      have hp : (p.comp (X + C (x : ℝ))).natDegree ≤ d := by
        exact natDegree_comp_le.trans (by rwa [natDegree_X_add_C, mul_one])
      exact Nat.lt_succ_of_le (max_le hp (newtonInterpolant_natDegree_le d f x))
  have h := congrArg (Polynomial.eval (y : ℝ)) heq
  simpa only [eval_comp, eval_add, eval_X, eval_C, add_comm (y : ℝ) (x : ℝ),
    newtonInterpolant, eval_finsetSum, eval_mul, eval_polyChoosePolynomial_intCast,
    intFwdDiff_iter_eq_sum, f, mul_comm] using h

end KPZDirectedLandscape.TASEP
