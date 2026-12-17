/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Response.Monotone

/-! # Evaluating the two exponential averages by truncation -/

public section

namespace Lieb.Response
open Real MeasureTheory Set

variable {s c q u : ℝ}

/-- Exponentially weighted integral of the quadratic branch above level s. -/
@[expose] noncomputable def quad (s u : ℝ) :=
  303/1000*s + 21/1000*s^2 + (303/1000 + 42/1000*(s+u))*u

theorem quad_tail (hu : 0 < u) (hs : 0 ≤ s) (c : ℝ) :
    Mean (tail (s/u) (fun x => 303/1000*(u*x)+21/1000*(u*x)^2-c))
      ((quad s u-c)*exp (-(s/u))) := by
  apply Mean.shift (by positivity)
  refine (Mean.quadratic (303/1000*s + 21/1000*s^2-c) ((303/1000+42/1000*s)*u)
    (21/1000*u^2)).congr ?_ ?_
  · intro x
    rw [mul_add u, mul_div_cancel₀ _ hu.ne']
    ring
  · unfold quad
    ring

theorem ψ_lower (hu : 0 < u) (hc : 0 ≤ c) (hs : 0 ≤ s) (hs' : s ≤ 2) :
    (quad s u-c)*exp (-(s/u)) - (quad 2 u-69/100)*exp (-(2/u)) +
      Scalar.integral 0 1 (2/u)*exp (-(2/u)) ≤ ψ c u := by
  apply (((quad_tail hu hs c).sub (quad_tail hu (by norm_num : (0:ℝ) ≤ 2) (69/100))).add
    (Mean.log_tail (by positivity : 0 < 2/u))).mono (mean_ψ hc hu.le)
  intro x _
  by_cases h : 2/u < x
  · have h₁ := (div_le_div_of_nonneg_right hs' hu.le).trans_lt h
    have h₂ : ¬ u*x ≤ 2 := not_le.mpr ((div_lt_iff₀' hu).mp h)
    rw [tail, ite_eq_left h₁, tail, ite_eq_left h, tail, ite_eq_left h, f, ite_eq_right h₂,
      show x/(2/u) = u*x/2 by field_simp]
    exact le_max_of_le_left (by linarith)
  · have h₂ : u*x ≤ 2 := (le_div_iff₀' hu).mp (not_lt.mp h)
    rw [tail, tail, ite_eq_right h, tail, ite_eq_right h, f, ite_eq_left h₂, sub_zero, add_zero]
    split
    · exact le_max_left _ _
    · exact le_max_right _ _

theorem ramp (hu : 0 < u) (hs : 0 ≤ s) :
    Mean (tail (s/u) (fun x => u*x-s)) (u*exp (-(s/u))) := by
  apply Mean.shift (by positivity)
  refine (Mean.linear.mul u).congr (fun x => ?_) (mul_one u)
  rw [mul_add, mul_div_cancel₀ _ hu.ne', add_sub_cancel_left]

theorem Δ_upper (hu : 0 < u) (hq : 0 < q) (hs : 0 ≤ s) (hs' : s ≤ 2)
    (he : s = 12 / 5 - 4 * D * q) :
    Δ q u ≤ (u*(exp (-(s/u))-exp (-(2/u)))/4 + exp (-(2/u))/10)/q := by
  have ht : Mean (tail (2/u) (fun _ => 1)) (1*exp (-(2/u))) :=
    Mean.shift (by positivity) (Mean.const _)
  have h := ((((ramp hu hs).sub (ramp hu (by norm_num : (0:ℝ) ≤ 2))).mul (1/4)).add
    (ht.mul (1/10))).mul (1/q)
  refine le_trans (b := 1/q*(1/4*(u*exp (-(s/u))-u*exp (-(2/u))) +
    1/10*(1*exp (-(2/u))))) ?_ (le_of_eq (by ring))
  rw [← (mean_Δ hq u).value, ← h.value]
  apply integral_mono_ae (mean_Δ hq u).integrable h.integrable
  have hn : ∀ᵐ x : ℝ, x ≠ 2/u := by simp [ae_iff]
  filter_upwards [ae_restrict_of_ae hn] with x hx
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  by_cases h₂ : 2/u < x
  · have h₁ := (div_le_div_of_nonneg_right hs' hu.le).trans_lt h₂
    have h₃ : ¬u*x < 2 := not_lt.mpr ((div_lt_iff₀' hu).mp h₂).le
    rw [tail, ite_eq_left h₁, tail, ite_eq_left h₂, tail, ite_eq_left h₂, g, ite_eq_right h₃,
      zero_div, sub_zero, max_eq_left (by norm_num [D] : 0 ≤ D)]
    field_simp
    linarith
  · have h₃ : u*x < 2 := (lt_div_iff₀' hu).mp (lt_of_le_of_ne (not_lt.mp h₂) hx)
    rw [tail, tail, ite_eq_right h₂, tail, ite_eq_right h₂, g, ite_eq_left h₃]
    split
    · rename_i h₁
      have := (div_lt_iff₀' hu).mp h₁
      apply max_le <;> field_simp <;> linarith
    · rename_i h₁
      have := (le_div_iff₀' hu).mp (not_lt.mp h₁)
      apply max_le <;> field_simp <;> linarith

end Lieb.Response
