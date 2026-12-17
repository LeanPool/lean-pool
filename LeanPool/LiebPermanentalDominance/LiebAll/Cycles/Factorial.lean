/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Gap
import Mathlib.Tactic.FieldSimp

/-! # Factorial comparison with a balanced rectangle

Interpolate the log factorial at the mean row length. Below this point
the factorial increments are at least the logarithm of the height plus
one. Above it we use the arithmetic mean of the factors to bound the
average increment. The shifted-gap inequality pays for the difference
between these two slopes.
-/

public section

namespace LiebAll.Cycles.Shape

open Real Finset

variable {h x y w q r b : ℕ}

/-- The logarithm of a factorial. -/
@[expose] noncomputable def fac (x : ℕ) : ℝ := log (x.factorial : ℝ)

theorem fac_succ (y : ℕ) : fac (y+1) = fac y + log ((y:ℝ)+1) := by
  have := Nat.factorial_pos y
  rw [fac, fac, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    log_mul (by positivity) (by positivity), add_comm]

private theorem fac_tangent (hxy : x ≤ y) {t : ℝ} (ht : 0 < t) :
    fac y - fac x ≤ ((y:ℝ)-x) * log t +
      ((y:ℝ)-x) * (x+y+1-2*t) / (2*t) := by
  induction y, hxy using Nat.le_induction with
  | base => simp
  | succ y _ ih =>
    have h₀ := log_le_sub_one_of_pos (show 0 < ((y:ℝ)+1)/t by positivity)
    rw [log_div (by positivity) ht.ne'] at h₀
    rw [fac_succ, Nat.cast_add, Nat.cast_one]
    calc
      _ = fac y - fac x + log ((y:ℝ)+1) := by ring
      _ ≤ _ + (log t + (((y:ℝ)+1)/t - 1)) :=
        add_le_add ih (by linarith only [h₀])
      _ = _ := by field_simp; ring

theorem fac_upper (hxy : x ≤ y) {t : ℝ} (ht : 0 < t)
    (hs : (x : ℝ) + y + 1 ≤ 2 * t) :
    fac y - fac x ≤ ((y:ℝ)-x) * log t := by
  apply (fac_tangent hxy ht).trans
  exact add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (Nat.cast_le.mpr hxy))
      (sub_nonpos.mpr hs)) (by positivity))

theorem fac_lower (hxy : x ≤ y) (hx : h ≤ x) :
    ((y:ℝ)-x) * log ((h:ℝ)+1) ≤ fac y - fac x := by
  induction y, hxy using Nat.le_induction with
  | base => simp
  | succ y hy ih =>
    have he := log_le_log (by positivity : (0:ℝ) < h+1)
      (add_le_add_left (Nat.cast_le.mpr (hx.trans hy)) 1)
    rw [fac_succ, Nat.cast_add, Nat.cast_one]
    linarith only [ih,he]

/-- The common upper bound for the geometric mean of factors in a row
longer than the average. -/
@[expose] noncomputable def avg (w q h : ℕ) : ℝ := ((w:ℝ)+q+2*h)/2

private theorem high_row (hx : q + 1 ≤ x) (hxw : x ≤ w) (hb : b < h) (hr : r < h) :
    h * fac (x+b) - (((h:ℝ)-r)*fac (q+b) + r*fac (q+1+b)) ≤
      ((h:ℝ)*x-(h*q+r:ℝ)) * log (avg w q h) := by
  have hh : 0 < h := by omega
  have ha : 0 < avg w q h := by unfold avg; positivity
  have h₁ : (b:ℝ) + 1 ≤ h := by exact_mod_cast hb
  have h₂ : (x:ℝ) ≤ w := by exact_mod_cast hxw
  have ha₁ := fac_upper (show q+b ≤ x+b by omega) ha
    (by unfold avg; push_cast; linarith)
  have ha₂ := fac_upper (show q+1+b ≤ x+b by omega) ha
    (by unfold avg; push_cast; linarith)
  push_cast at ha₁ ha₂
  linarith only [mul_le_mul_of_nonneg_left ha₁
    (sub_nonneg.mpr (Nat.cast_le.mpr hr.le)), mul_le_mul_of_nonneg_left ha₂ (Nat.cast_nonneg r)]

private theorem low_row (hx : x ≤ q) (hh : h ≤ x) (hr : r < h) :
    h * fac (x+b) - (((h:ℝ)-r)*fac (q+b) + r*fac (q+1+b)) ≤
      ((h:ℝ)*x-(h*q+r:ℝ)) * log (h+1:ℝ) := by
  have ha₁ := fac_lower (show x+b ≤ q+b by omega) (show h ≤ x+b by omega)
  have ha₂ := fac_lower (show x+b ≤ q+1+b by omega) (show h ≤ x+b by omega)
  push_cast at ha₁ ha₂
  linarith only [mul_le_mul_of_nonneg_left ha₁
    (sub_nonneg.mpr (Nat.cast_le.mpr hr.le)), mul_le_mul_of_nonneg_left ha₂ (Nat.cast_nonneg r)]

/-- The difference between the upper and lower log slopes. -/
@[expose] noncomputable def extra (w q h : ℕ) : ℝ := log (avg w q h) - log (h+1:ℝ)

theorem extra_nonneg (hh : 1 ≤ h) (hw : h ≤ w) (hq : h ≤ q) :
    0 ≤ extra w q h := by
  apply sub_nonneg.mpr (log_le_log (by positivity) _)
  have h₁ : (1:ℝ) ≤ h := by exact_mod_cast hh
  have h₂ : (h:ℝ) ≤ w := by exact_mod_cast hw
  have h₃ : (h:ℝ) ≤ q := by exact_mod_cast hq
  unfold avg
  linarith

theorem row_le (hh : h ≤ x) (hxw : x ≤ w) (hb : b < h) (hr : r < h) :
    h * fac (x+b) - (((h:ℝ)-r)*fac (q+b) + r*fac (q+1+b)) ≤
      ((h:ℝ)*x-(h*q+r:ℝ)) * log (h+1:ℝ) +
        max ((h:ℝ)*x-(h*q+r:ℝ)) 0 * extra w q h := by
  rcases le_or_gt x q with hx | hx
  · have he : (h:ℝ)*x ≤ h*q+r := by
      exact_mod_cast (Nat.mul_le_mul_left h hx).trans (Nat.le_add_right _ r)
    rw [max_eq_right (sub_nonpos.mpr he), zero_mul, add_zero]
    exact low_row hx hh hr
  have he : (h:ℝ)*q+r ≤ h*x := by
    exact_mod_cast (show h*q+r ≤ h*x by nlinarith)
  rw [max_eq_left (sub_nonneg.mpr he), extra]
  exact (high_row hx hxw hb hr).trans_eq (by ring)

/-- Total factorial comparison at the mean length `q+r/h`. -/
theorem sum_fac_le (u b : Fin h → ℕ) (hu : ∀ i, h ≤ u i) (hw : ∀ i, u i ≤ w)
    (hb : ∀ i, b i < h) (hr : r < h) (he : ∑ i, u i = h * q + r) :
    h * (∑ i, fac (u i+b i)) - (((h:ℝ)-r)*(∑ i, fac (q+b i)) +
      r*(∑ i, fac (q+1+b i))) ≤
      (∑ i, max ((h:ℝ)*u i - ∑ j, (u j:ℝ)) 0) * extra w q h := by
  have hsum : (∑ i, (u i:ℝ)) = (h:ℝ)*q+r := by exact_mod_cast he
  have hd : (∑ i, ((h:ℝ)*u i - (h*q+r:ℝ))) = 0 := by
    rw [sum_sub_distrib, ← mul_sum, hsum]
    simp [mul_add]
  have hs := sum_le_sum (s := univ)
    (fun i _ => row_le (hu i) (hw i) (hb i) hr (q := q))
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
    sum_add_distrib, ← sum_mul, hd, zero_mul, zero_add, ← sum_mul] at hs
  rw [hsum]
  exact hs

end LiebAll.Cycles.Shape
