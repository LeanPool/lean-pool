/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
import LeanPool.FPPFluctuations.Curvature.Identity.Freq.ShellGeometry
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The fine range of dyadic radii and its asymptotic scale separations (o:fine). -/

public section

open Filter
open scoped Topology

namespace FPPCurvature

theorem encounter_layer_eq_rpow {k : ℕ} (hk : 0 < k) :
    ((k ^ 19 : ℕ) : ℝ) = ((k ^ 20 : ℕ) : ℝ) ^ (19 / 20 : ℝ) := by
  push_cast
  have hk₀ : (0 : ℝ) ≤ k := by exact_mod_cast hk.le
  rw [← Real.rpow_natCast (k : ℝ) 20, ← Real.rpow_mul hk₀]
  norm_num

theorem encounter_fine_radii_card (β : ℝ) (hβ : 0 < β) (hβ' : 2 * β < 1 / 20) :
    ∃ a : ℝ, 0 < a ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀,
      let R := radiiExps (k ^ 20) (k ^ 19) (1 / 20 - 2 * β) (1 / 20 - β)
      a * Real.log ((k ^ 20 : ℕ) : ℝ) ≤ R.card ∧
        (R.card : ℝ) ≤ (3 / Real.log 2) * Real.log ((k ^ 20 : ℕ) : ℝ) := by
  obtain ⟨a, ha, k₀, hlow⟩ := freq_radiiExps_card_ge (1 / 20 - 2 * β) (1 / 20 - β)
    (by linarith) (by linarith) (by linarith)
  refine ⟨a, ha, max 2 k₀, fun k hk => ⟨hlow k ((le_max_right _ _).trans hk), ?_⟩⟩
  let n : ℕ := k ^ 20
  let L : ℕ := k ^ 19
  let R := radiiExps n L (1 / 20 - 2 * β) (1 / 20 - β)
  change (R.card : ℝ) ≤ _
  have hk₂ : 2 ≤ k := (le_max_left _ _).trans hk
  have hn₂ : 2 ≤ n := hk₂.trans (le_self_pow₀ (by omega) (by decide))
  have hn₀ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hL₁ : (1 : ℝ) ≤ L := by
    have h : 1 ≤ L := Nat.one_le_pow _ _ (by omega)
    exact_mod_cast h
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let x := Real.log n / Real.log 2
  have hn₂' : (2 : ℝ) ≤ n := by exact_mod_cast hn₂
  have hxn : 1 ≤ x := (le_div_iff₀ hlog₂).mpr
    (by simpa only [one_mul] using Real.log_le_log (by norm_num) hn₂')
  have hincl : R ⊆ Finset.range (⌊x⌋₊ + 1) := by
    intro j hj
    have h := (Finset.mem_filter.mp hj).2.2
    have hpow : (2 : ℝ) ^ j ≤ n := calc
      _ ≤ (2 : ℝ) ^ j * L := le_mul_of_one_le_right (by positivity) hL₁
      _ ≤ (n : ℝ) ^ (1 - (1 / 20 - 2 * β)) := h
      _ ≤ n := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn₀
          (show 1 - (1 / 20 - 2 * β) ≤ 1 by linarith)
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hlog
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ((le_div_iff₀ hlog₂).mpr hlog)))
  have hb : (R.card : ℝ) ≤ (⌊x⌋₊ : ℝ) + 1 := by
    exact_mod_cast (Finset.card_le_card hincl).trans_eq (Finset.card_range _)
  have hc := Nat.floor_le (zero_le_one.trans hxn)
  change (R.card : ℝ) ≤ 3 / Real.log 2 * Real.log n
  rw [div_mul_eq_mul_div, mul_div_assoc]
  change (R.card : ℝ) ≤ 3 * x
  linarith only [hb, hc, hxn]

/-- The lower end of the fine range dominates every fixed logarithmic slack. -/
theorem encounter_eventually_log_slack (A α c : ℝ) (hα : 0 < α) (hc : 0 < c) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀,
      Real.log ((k ^ 20 : ℕ) : ℝ) ^ A ≤ c * ((k ^ 20 : ℕ) : ℝ) ^ α := by
  have hn : Tendsto (fun k : ℕ => ((k ^ 20 : ℕ) : ℝ)) atTop atTop := by
    simpa only [Nat.cast_pow, Real.rpow_natCast, Function.comp_def] using
      (tendsto_rpow_atTop (show (0 : ℝ) < (20 : ℕ) by norm_num)).comp
        tendsto_natCast_atTop_atTop
  have h := hn.eventually ((isLittleO_log_rpow_rpow_atTop A hα).bound hc)
  apply eventually_atTop.mp
  filter_upwards [h] with k hk
  exact (le_abs_self _).trans (hk.trans_eq (by rw [Real.norm_eq_abs, abs_of_nonneg (by
    positivity)]))

end FPPCurvature
