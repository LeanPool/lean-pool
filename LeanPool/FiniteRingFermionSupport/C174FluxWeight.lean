/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteRingFermionSupport.C174Flux
import Mathlib.Tactic

/-! Diagonal faithful targets turn the fixed-density weighted square into a
sum of positively weighted entrywise squares. -/

@[expose] public section

noncomputable section

namespace C174Flux

open Matrix
open scoped BigOperators

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem expected_adjoint_mul_diagonal (w : n → ℝ) (X Y : M n) :
    expected (diagonal fun i => (w i : ℂ)) (Xᴴ * Y) =
      ∑ i, (w i : ℂ) * ∑ j, star (X j i) * Y j i := by
  simp only [expected, trace, diag, diagonal_mul]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]

theorem weightedSquare_diagonal (w : n → ℝ) (V : M n) :
    weightedSquare (diagonal fun i => (w i : ℂ)) V =
      ((∑ i, w i * ∑ j, Complex.normSq (V j i) : ℝ) : ℂ) := by
  rw [weightedSquare, expected_adjoint_mul_diagonal]
  simp only [Complex.ofReal_sum, Complex.ofReal_mul]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  congr 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [mul_comm]
  exact Complex.mul_conj (V j i)

theorem weightedSquare_diagonal_nonneg (w : n → ℝ) (hw : ∀ i, 0 ≤ w i) (V : M n) :
    0 ≤ (weightedSquare (diagonal fun i => (w i : ℂ)) V).re := by
  rw [weightedSquare_diagonal, Complex.ofReal_re]
  exact Finset.sum_nonneg (fun i _ =>
    mul_nonneg (hw i) (Finset.sum_nonneg (fun j _ => Complex.normSq_nonneg (V j i))))

theorem weightedSquare_diagonal_eq_zero_iff (w : n → ℝ) (hw : ∀ i, 0 < w i) (V : M n) :
    weightedSquare (diagonal fun i => (w i : ℂ)) V = 0 ↔ V = 0 := by
  constructor
  · intro h
    have hsum : (∑ i, w i * ∑ j, Complex.normSq (V j i)) = 0 := by
      simpa only [weightedSquare_diagonal, Complex.ofReal_re, Complex.zero_re] using
        congrArg Complex.re h
    have hcol (i : n) : (∑ j, Complex.normSq (V j i)) = 0 := by
      have hi : w i * ∑ j, Complex.normSq (V j i) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
          mul_nonneg (le_of_lt (hw k))
            (Finset.sum_nonneg (fun j _ => Complex.normSq_nonneg (V j k))))).mp
          hsum i (Finset.mem_univ i)
      exact (mul_eq_zero.mp hi).resolve_left (ne_of_gt (hw i))
    ext1 j i
    have hj : Complex.normSq (V j i) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun k _ => Complex.normSq_nonneg (V k i))).mp (hcol i) j (Finset.mem_univ j)
    exact Complex.normSq_eq_zero.mp hj
  · rintro rfl
    simp [weightedSquare, expected]

theorem weightedSquare_diagonal_re_eq_zero_iff (w : n → ℝ)
    (hw : ∀ i, 0 < w i) (V : M n) :
    (weightedSquare (diagonal fun i => (w i : ℂ)) V).re = 0 ↔ V = 0 := by
  rw [← weightedSquare_diagonal_eq_zero_iff w hw V]
  rw [weightedSquare_diagonal, Complex.ofReal_re, Complex.ofReal_eq_zero]

end C174Flux

end

end
