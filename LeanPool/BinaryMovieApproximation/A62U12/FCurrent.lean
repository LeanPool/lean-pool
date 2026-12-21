/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.EThinning
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Finite-current perturbation and the sharp factor one half in the
interior Fisher cost. -/

@[expose] public section
noncomputable section
namespace A62U12
open Set
theorem tilted_net {x y c : ℝ} (h : x + y ≠ 0) :
    x*(1+(c-1)*((x-y)/(x+y))) - y*(1+(c-1)*((y-x)/(x+y))) = c*(x-y) := by
  field_simp; ring

/-- Remainder after subtracting the rational approximation `2(t-1)/(t+1)` from the logarithm. -/
def logGap (t : ℝ) := Real.log t - 2*((t-1)/(t+1))

theorem logGap_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt logGap ((t-1)^2 / (t*(t+1)^2)) t := by
  have h := (Real.hasDerivAt_log ht.ne').sub <|
    (((hasDerivAt_id t).sub_const (1:ℝ)).div ((hasDerivAt_id t).add_const 1)
      (by dsimp; linarith)).const_mul 2
  convert h using 1
  · rfl
  · simp only [id_eq]; field_simp; ring

theorem logGap_mono : MonotoneOn logGap (Ioi 0) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi _)
    (fun t ht => (logGap_deriv ht).continuousAt.continuousWithinAt)
    (fun t ht => (logGap_deriv (interior_subset ht)).hasDerivWithinAt)
  intro t ht; have : 0 < t := interior_subset ht; positivity

theorem pseudoentropy_le_half {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (x-y)^2/(x+y) ≤ ((x-y)*Real.log (x/y))/2 := by
  have hr := div_pos hx hy
  have hd : 0 < x+y := by positivity
  have hdiv : (x/y-1)/(x/y+1) = (x-y)/(x+y) := by field_simp
  have logGap_one : logGap 1 = 0 := by norm_num [logGap]
  have logGap_ratio : logGap (x / y) = Real.log (x / y) - 2 * ((x - y) / (x + y)) := by
    rw [logGap, hdiv]
  have hsg : 0 ≤ (x - y) * (Real.log (x / y) - 2 * ((x - y) / (x + y))) := by
    rcases le_total y x with h | h
    · have hm := logGap_mono (show (1 : ℝ) ∈ Ioi 0 by norm_num) hr ((one_le_div hy).mpr h)
      rw [logGap_one, logGap_ratio] at hm
      exact mul_nonneg (sub_nonneg.mpr h) hm
    · have hm := logGap_mono hr (show (1 : ℝ) ∈ Ioi 0 by norm_num) ((div_le_one hy).mpr h)
      rw [logGap_one, logGap_ratio] at hm
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) hm
  field_simp [hd.ne'] at hsg ⊢; nlinarith
end A62U12
