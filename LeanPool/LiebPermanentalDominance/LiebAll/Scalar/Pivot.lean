/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Scalar.Reciprocal

/-! # A kernel-evaluable continued fraction for reciprocal moments -/

public section

namespace Lieb.Scalar
variable {u : ℝ}

/-- The inhomogeneous terms for the reciprocal moment recurrence. -/
@[expose] noncomputable def source (k : ℕ) (u : ℝ) : ℕ → ℝ
  | 0 => k.factorial
  | r+1 => ((k:ℝ)+r+1) * moment k r u

theorem moment_eq (k r : ℕ) (hu : 0 < u) :
    (u+k+2*r+1) * moment k r u = source k u r + ((r:ℝ)+1)*moment k (r+1) u := by
  cases r with
  | zero => simpa [source] using moment_base k hu
  | succ r =>
    simp only [source, Nat.cast_succ]
    convert moment_step k r hu using 2
    ring

/-- The integer denominator in one backward continued-fraction step. -/
@[expose] def denominator (k r N D S next : ℕ) :=
  S * (N + D * (k + 2*r + 1)) - D * (r+1)*(k+r+1) * next

/-- Depth zero discards the tail. Truncated subtraction and division
by zero both return zero, a valid lower bound for every moment. -/
@[expose] def pivot (k N D S : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d+1, r => S*S*D / denominator k r N D S (pivot k N D S d (r+1))

theorem pivot_ratio {d a S D : ℕ} {x y : ℝ}
    (hx : 0 ≤ x) (hS : 0 < S) (hD : 0 < D)
    (ha : (a : ℝ) * d ≤ S * S * D) (hd : 0 < d)
    (h : (S : ℝ) * D * y ≤ d * x) : a*y ≤ S*x := by
  have hs : 0 < (S:ℝ) := by positivity
  have hi : 0 < (D:ℝ) := by positivity
  have he : 0 < (d:ℝ) := by positivity
  apply le_of_mul_le_mul_left _ (mul_pos hs hi)
  calc
    _ = a * ((S:ℝ)*D*y) := by ring
    _ ≤ a * (d*x) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = (a:ℝ)*d*x := by ring
    _ ≤ (S:ℝ)*S*D*x := mul_le_mul_of_nonneg_right ha hx
    _ = _ := by ring


theorem pivot_step {k r N D S a : ℕ} (hu : 0 < u) (he : (D : ℝ) * u = N)
    (h : (a : ℝ) * source k u (r + 1) ≤ S * moment k (r + 1) u) :
    (S:ℝ)*D * source k u r ≤ (denominator k r N D S a : ℝ) * moment k r u := by
  have hh : 0 ≤ moment k r u := integral_nonneg _ _ hu
  have ha : ((S:ℝ) * (N + D * (k + 2*(r:ℝ) + 1)) - D * (r+1)*(k+r+1) * (a:ℝ)) ≤
      (denominator k r N D S a : ℝ) := by
    unfold denominator
    rw [sub_le_iff_le_add]
    have aux (x y : ℕ) : x ≤ x-y+y := by omega
    exact_mod_cast aux (S * (N + D * (k + 2*r + 1))) (D * (r+1)*(k+r+1)*a)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ha hh)
  rw [← he]
  rw [source] at h
  have ht := mul_le_mul_of_nonneg_left h (show 0 ≤ (D:ℝ)*(r+1) by positivity)
  linear_combination ht - (S:ℝ)*D * moment_eq k r hu

theorem pivot_sound (k N D S depth r : ℕ) (hu : 0 < u) (hD : 0 < D) (hS : 0 < S)
    (he : (D : ℝ) * u = N) :
    (pivot k N D S depth r : ℝ) * source k u r ≤ S * moment k r u := by
  have hx : 0 ≤ moment k r u := integral_nonneg _ _ hu
  induction depth generalizing r with
  | zero => simpa [pivot] using mul_nonneg (Nat.cast_nonneg (α := ℝ) S) hx
  | succ depth ih =>
    rw [pivot]
    let d := denominator k r N D S (pivot k N D S depth (r+1))
    by_cases hd : d = 0
    · simp only [d] at hd
      rw [hd, Nat.div_zero, Nat.cast_zero, zero_mul]
      exact mul_nonneg (by positivity) hx
    apply pivot_ratio hx hS hD _ (Nat.pos_of_ne_zero hd)
    · exact pivot_step hu he (ih (r+1) (integral_nonneg _ _ hu))
    · exact_mod_cast Nat.div_mul_le_self (S*S*D) d

theorem reciprocal_bound (k N D S depth : ℕ) (hu : 0 < u) (hD : 0 < D) (hS : 0 < S)
    (he : (D : ℝ) * u = N) :
    (pivot k N D S depth 0 : ℝ) / S * k.factorial ≤ integral k 1 u := by
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < (S:ℝ)), mul_comm _ (S:ℝ)]
  exact pivot_sound k N D S depth 0 hu hD hS he

end Lieb.Scalar
