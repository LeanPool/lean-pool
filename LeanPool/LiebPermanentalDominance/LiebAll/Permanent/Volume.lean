/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Permanent.Operator
public import LeanPool.LiebPermanentalDominance.LiebAll.Permanent.Resolvent

/-! # A logarithmic volume lower bound in terms of individual rows -/

public section

namespace Lieb.Frame
open Matrix Finset
open scoped ComplexOrder

variable {n : ℕ} {V X : Mat n} {q p : Fin n → ℝ}

theorem volume_rows (hd : ∀ i, (V * Vᴴ) i i = 1) (hq : ∀ i, 0 ≤ q i)
    (h : (operator V q).PosSemidef) :
    (∑ i, q i * averageResolvent (load (V * Vᴴ) q i)) ≤ logVolume h.isHermitian := by
  let W := V * basis h.isHermitian
  let a := h.isHermitian.eigenvalues
  have hn (i) : (∑ j, ‖W i j‖^2) = 1 := by
    rw [← Phase.energy, row_energy W, rotate_gram V h.isHermitian, hd, Complex.one_re]
  have he (i) : load (V * Vᴴ) q i = ∑ j, ‖W i j‖^2 * a j :=
    (operator_row V q i).symm.trans (row_spectral V h.isHermitian i)
  calc
    _ ≤ ∑ i, q i * ∑ j, ‖W i j‖^2 * averageResolvent (a j) := by
      refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hq i)
      rw [he]
      exact resolvent_jensen _ _ (fun j => sq_nonneg _) h.eigenvalues_nonneg (hn i)
    _ = _ := by
      simp only [mul_sum, ← mul_assoc]
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [← sum_mul, log_averageResolvent (h.eigenvalues_nonneg j)]
      exact congrArg (· * averageResolvent (a j)) (operator_eigen V q h.isHermitian j).symm

theorem covariance_rows (hd : ∀ i, (V * Vᴴ) i i = 1) (hq : ∀ i, 0 ≤ q i)
    (hX : X.PosSemidef) (hp : ∀ i, 0 ≤ p i) (hu : ∀ i, p i ≤ 1) :
    (∑ i, q i * averageResolvent (load (V * Vᴴ) q i)) - (X.trace.re + ∑ i, q i) +
      (∑ i, gain (p i) (1 + row V X i + load (V * Vᴴ) q i)) ≤
      Real.log (V * Vᴴ).permanent.re := by
  have hT := operator_psd V hq
  have hY := hX.add hT
  have hlog := (volume_rows hd hq hT).trans (logVolume_le hT hY (by simpa using hX))
  have hg := covariance_lower hd hY hp hu
  have he (i : Fin n) : 1 + row V (X + operator V q) i =
      1 + row V X i + load (V * Vᴴ) q i := by
    rw [← operator_row V q i, add_assoc]
    simp only [row, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, Complex.add_re]
  simp_rw [he, Matrix.trace_add, Complex.add_re, operator_trace hd] at hg
  exact le_trans (add_le_add_left (sub_le_sub_right hlog _) _) hg

end Lieb.Frame
