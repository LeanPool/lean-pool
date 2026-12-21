/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact all-age integrals and envelopes, including the t size-bias. -/

@[expose] public section
noncomputable section
namespace A62U12.Accuracy
open MeasureTheory Filter Set Real
open scoped Topology
/-- Time weight `(1+t) exp(-t)` used in the integrated crossing estimate. -/
def wt (t : ℝ) := (1+t)*exp (-t)
theorem wt_bounds {t : ℝ} (ht : 0 ≤ t) : 0≤wt t ∧ wt t ≤ 1 := by
  constructor
  · unfold wt; positivity
  · rw [wt,exp_neg,←div_eq_mul_inv,div_le_one (exp_pos _)]
    linarith [add_one_le_exp t]
private theorem weighted_power {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    t^k*exp (-t) ≤ (k.factorial:ℝ) := by
  have p := pow_div_factorial_le_exp t ht k
  rw [exp_neg,←div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  exact ((div_le_iff₀ (by positivity)).mp p).trans_eq (mul_comm ..)
theorem numerator {t n : ℝ} (ht : 0 ≤ t) (hn : 1 ≤ n) :
    wt t*(27*(n*t)^2+3*(n*t)) ≤ 225*n^2 := by
  have h1 := weighted_power ht 1; have h2 := weighted_power ht 2; have h3 := weighted_power ht 3
  norm_num [Nat.factorial] at h1 h2 h3
  have w1 : wt t*t ≤ 3 := by unfold wt; nlinarith only [h1,h2]
  have w2 : wt t*t^2 ≤ 8 := by unfold wt; nlinarith only [h2,h3]
  have hN : n≤n^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hn) (by linarith : 0≤n)]
  nlinarith only [mul_le_mul_of_nonneg_left w1 (show 0≤3*n by positivity),
    mul_le_mul_of_nonneg_left w2 (show 0≤27*n^2 by positivity),hN]
/-- Inverse fourth power of distance to the threshold plus its margin. -/
def profile (z a t : ℝ) := 1/(|t-z|+a)^4
theorem profile_area (z : ℝ) {a : ℝ} (ha : 0 < a) :
    (∫ t : ℝ, profile z a t) = 2/(3*a^3) := by
  have der (x : ℝ) (hx : x ∈ Ici (0:ℝ)) : HasDerivAt
      (fun y : ℝ => (-1/3)/(y+a)^3) (1/(x+a)^4) x := by
    have h : x+a≠0 := ne_of_gt (by have := hx.out; linarith)
    convert (hasDerivAt_const x (-1/3:ℝ)).div (((hasDerivAt_id x).add_const a).pow 3)
      (pow_ne_zero _ h) using 1
    · rfl
    · dsimp; field_simp; ring
  have lim : Tendsto (fun y : ℝ => (-1/3)/(y+a)^3) atTop (𝓝 0) := by
    apply Filter.Tendsto.div_atTop tendsto_const_nhds
    exact (tendsto_pow_atTop (by decide : (3:ℕ)≠0)).comp
      (tendsto_atTop_add_const_right _ a tendsto_id)
  have half := integral_Ioi_of_hasDerivAt_of_nonneg' der (fun x _ => by positivity) lim
  calc
    _ = ∫ t : ℝ, 1/(|t|+a)^4 := integral_sub_right_eq_self (fun t : ℝ => 1/(|t|+a)^4) z
    _ = 2*(∫ t : ℝ in Ioi 0, 1/(t+a)^4) := integral_comp_abs (f:=fun t : ℝ => 1/(t+a)^4)
    _ = _ := by rw [half]; simp only [zero_add]; ring
theorem profile_integrable (z : ℝ) {a : ℝ} (ha : 0 < a) : Integrable (profile z a) := by
  by_contra e
  have h := profile_area z ha; rw [integral_undef e] at h
  have p : 0<2/(3*a^3) := by positivity
  linarith
theorem gamma_age (k : ℕ) : (∫ t : ℝ in Ioi 0, t^k*exp (-t)) = k.factorial := by
  simpa [Gamma_nat_eq_factorial] using
    (integral_rpow_mul_exp_neg_mul_Ioi (a:=(k:ℝ)+1) (r:=1) (by positivity) (by norm_num))
theorem biased_age : (∫ t : ℝ in Ioi 0, wt t*t)=3 := by
  have integr (k : ℕ) : IntegrableOn (fun t : ℝ => t^k*exp (-t)) (Ioi 0) := by
    by_contra h
    have g := gamma_age k; rw [integral_undef h] at g
    have q : (0:ℝ)<k.factorial := by positivity
    linarith
  have eq (t : ℝ) : wt t*t = t^1*exp (-t)+t^2*exp (-t) := by unfold wt; ring
  simp_rw [eq]; rw [integral_add (integr 1) (integr 2),gamma_age,gamma_age]; norm_num
end A62U12.Accuracy
