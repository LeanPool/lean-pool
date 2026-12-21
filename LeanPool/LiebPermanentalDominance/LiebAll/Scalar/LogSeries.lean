/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Scalar.Frac
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Rounded partial sums for log(1+a)/a -/

public section

namespace Lieb.Scalar
open Real Finset

/-- The integer approximation of a partial odd-denominator power series. -/
@[expose] def series (S : ℕ) (x : Frac) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, k => S / (2*k+1) + (x.num * series S x n (k+1)) / x.den

theorem floor_div (n d : ℕ) : ((n/d : ℕ) : ℝ) ≤ n / (d : ℝ) := by
  rcases d.eq_zero_or_pos with h|h
  · simp [h]
  apply (le_div_iff₀ (Nat.cast_pos.mpr h)).mpr
  exact_mod_cast Nat.div_mul_le_self n d

theorem series_bound (S : ℕ) (x : Frac) (n k : ℕ) :
    (series S x n k : ℝ) ≤
      S * ∑ i ∈ range n, x.val^i / (2*((k:ℝ)+i)+1) := by
  induction n generalizing k with
  | zero => simp [series]
  | succ n ih =>
    rw [series, Nat.cast_add, sum_range_succ', mul_add]
    rw [add_comm (↑(S / (2*k+1) : ℕ) : ℝ)]
    refine add_le_add ?_ ?_
    · refine (floor_div _ _).trans ?_
      rw [Nat.cast_mul, mul_div_right_comm, ← Frac.val]
      refine (mul_le_mul_of_nonneg_left (ih (k+1)) x.nonneg).trans_eq ?_
      rw [mul_left_comm, mul_sum]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      push_cast
      ring
    · simpa [div_eq_mul_inv] using floor_div S (2*k+1)

/-- The rational logarithmic-series bound used in the average resolvent estimate. -/
@[expose] def logRatio (a : Frac) :=
  let b := a + 2
  let z := a / b
  (2 / b) * (⟨series (10^12) (z*z) 12 0,10^12,by decide⟩ : Frac)

theorem logRatio_lower (a : Frac) : a.val * (logRatio a).val ≤ log (1+a.val) := by
  have two : (2:Frac).val = 2 := by simpa only [Nat.cast_ofNat] using Frac.val_lit 2
  have hb : 0 < (a + 2).val := by
    have := a.nonneg
    rw [Frac.val_add, two]
    positivity
  let z := a / (a+2)
  have hz : z.val = a.val / (a.val + 2) := by unfold z; rw [Frac.val_div a hb, Frac.val_add, two]
  have hs := series_bound (10^12) (z*z) 12 0
  have hl := Real.hasSum_log_one_add a.nonneg
  have ht := (hl.summable.sum_le_tsum (range 12)
    (fun i _ => by have := a.nonneg; positivity)).trans_eq hl.tsum_eq
  refine le_trans ?_ ht
  change a.val * ((2/(a+2)) * (⟨series (10^12) (z*z) 12 0,10^12,by decide⟩ : Frac)).val ≤ _
  rw [Frac.val_mul, Frac.val_div _ hb, Frac.val_mk]
  have hh := (div_le_iff₀ (by positivity : (0:ℝ) < (↑(10^12 : ℕ) : ℝ))).mpr
    (hs.trans_eq (mul_comm _ _))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh
    (div_nonneg (Frac.nonneg 2) hb.le)) a.nonneg).trans_eq ?_
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [Frac.val_mul, hz, Frac.val_add, two, Nat.cast_zero, zero_add]
  rw [pow_succ, pow_mul]
  unfold Frac.val
  ring

end Lieb.Scalar
