/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A telescoping bound for the logarithmic supporting-vector errors in the constant regime. -/

public section

open Filter
open scoped Topology

namespace FPPLattice

private theorem pow_direct_log_charge {x c : ℝ} (hc : 0 < c) (hcx : c ≤ x) :
    c / (2 * x ^ 4) ≤ 1 / x ^ 3 - 1 / (x + c) ^ 3 := by
  have hx := hc.trans_le hcx
  have hxc : 0 < x + c := by positivity
  have hsq : x ^ 2 ≤ (x + c) ^ 2 := pow_le_pow_left₀ hx.le (le_add_of_nonneg_right hc.le) 2
  have hb : x ^ 2 * (x + c) ≤ (x + c) ^ 3 := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right hsq hxc.le
  calc
    _ ≤ c / (x ^ 3 * (x + c)) := by
      apply div_le_div_of_nonneg_left hc.le (by positivity)
      calc
        x ^ 3 * (x + c) ≤ x ^ 3 * (2 * x) :=
          mul_le_mul_of_nonneg_left (by linarith only [hcx]) (by positivity)
        _ = 2 * x ^ 4 := by ring
    _ = 1 / x ^ 3 - 1 / (x ^ 2 * (x + c)) := by
      field_simp
      ring
    _ ≤ _ := sub_le_sub_left (one_div_le_one_div_of_le (by positivity) hb) _

/-- At each doubling the logarithmic budget pays for one error of order `(log r)⁻⁴`. -/
theorem exists_pow_direct_log_budget (B : ℝ) (hB : 0 ≤ B) :
    ∃ budget : ℝ → ℝ, Antitone budget ∧ (∀ r, 0 ≤ budget r) ∧ Tendsto budget atTop (𝓝 0) ∧
      ∀ r : ℝ, 2 ≤ r → B / (Real.log r) ^ 4 ≤ budget r - budget (2 * r) := by
  let c := Real.log 2
  have hc : 0 < c := Real.log_pos (by norm_num)
  let A := 2 * B / c
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let budget (r : ℝ) := A * (1 / (Real.log (max 2 r)) ^ 3)
  have hlog (r : ℝ) : 0 < Real.log (max 2 r) :=
    hc.trans_le (Real.log_le_log (by norm_num) (le_max_left _ _))
  refine ⟨budget, fun s t hst => ?_, fun r => mul_nonneg hA (one_div_nonneg.mpr (pow_nonneg (hlog
    r).le _)), ?_, ?_⟩
  · apply mul_le_mul_of_nonneg_left _ hA
    exact one_div_le_one_div_of_le (pow_pos (hlog s) _)
      (pow_le_pow_left₀ (hlog s).le (Real.log_le_log (by linarith only [le_max_left (2 : ℝ) s])
        (max_le_max_left _ hst)) _)
  · have hL : Tendsto (fun r : ℝ => Real.log (max 2 r)) atTop atTop :=
      Real.tendsto_log_atTop.comp (tendsto_atTop_mono (fun _ => le_max_right _ _) tendsto_id)
    have hP : Tendsto (fun r : ℝ => Real.log (max 2 r) ^ 3) atTop atTop :=
      tendsto_pow_atTop (by norm_num : (3 : ℕ) ≠ 0) |>.comp hL
    simpa only [budget, one_div, mul_zero, Function.comp_apply] using (tendsto_inv_atTop_zero.comp
      hP).const_mul A
  · intro r hr
    have hr₀ : 0 < r := by linarith only [hr]
    have hr₂ : 2 ≤ 2 * r := by linarith only [hr]
    have h := pow_direct_log_charge hc (Real.log_le_log (by norm_num) hr)
    have hm := mul_le_mul_of_nonneg_left h hA
    have he : A * (c / (2 * Real.log r ^ 4)) = B / Real.log r ^ 4 := by
      dsimp [A]
      have hpos : 0 < Real.log r := hc.trans_le (Real.log_le_log (by norm_num) hr)
      field_simp
    rw [he, mul_sub] at hm
    simpa only [budget, max_eq_right hr, max_eq_right hr₂, Real.log_mul
      (by norm_num : (2 : ℝ) ≠ 0) hr₀.ne', c, add_comm (Real.log 2) (Real.log r)] using hm

/-- The fixed additive allowance can be absorbed into the regularity error for large radii. -/
theorem pow_direct_eventually_inv_le_log_inv_pow :
    ∀ᶠ r : ℝ in atTop, 1 / r ≤ 1 / Real.log r ^ (20 : ℕ) := by
  have h := (Real.isLittleO_pow_log_id_atTop (n := 20)).bound (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [h, eventually_ge_atTop (2 : ℝ)] with r hr h₂
  have h₀ : 0 ≤ r := by linarith only [h₂]
  have hlog : 0 < Real.log r := Real.log_pos (by linarith only [h₂])
  have hr' : Real.log r ^ (20 : ℕ) ≤ r := by
    simpa only [one_mul, Real.norm_eq_abs, id_eq, abs_of_nonneg h₀,
      abs_of_nonneg (pow_nonneg hlog.le _)] using hr
  exact one_div_le_one_div_of_le (pow_pos hlog _) hr'

end FPPLattice
