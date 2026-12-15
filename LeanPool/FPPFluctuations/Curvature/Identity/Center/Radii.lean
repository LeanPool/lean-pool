/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Scale separation between the layer, shell radius, terminal spacing and the full problem. -/

public section

open Filter

namespace FPPCurvature

/-- At the admitted radii the time spacing is a positive integer number of layers. -/
theorem center_radii_bounds {k j : ℕ} (hk : 1 ≤ k) {lam₁ lam₂ : ℝ}
    (hj : j ∈ radiiExps (k ^ 20) (k ^ 19) lam₁ lam₂) :
    let n := (k : ℝ) ^ 20
    let L := (k : ℝ) ^ 19
    let r := (2 : ℝ) ^ j * L
    1 ≤ L ∧ L ≤ r ∧ n ^ (1 - lam₂) ≤ r ∧ r ≤ n ^ (1 - lam₁) := by
  dsimp only
  unfold radiiExps at hj
  rw [Finset.mem_filter] at hj
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hL : (1 : ℝ) ≤ (k : ℝ) ^ 19 := one_le_pow₀ hk'
  refine ⟨hL, le_mul_of_one_le_left (zero_le_one.trans hL) (one_le_pow₀ (by norm_num)), ?_⟩
  simpa only [Nat.cast_pow] using hj.2

/-- Any fixed multiple of the terminal spacing `r n^υ` is eventually below `n`.
The other lower bounds supply fixed-size windows and the logarithmic slack budget. -/
theorem center_eventually_radius {lam υ : ℝ} (hυ : 0 < υ) (hυlam : υ < lam)
    (D U V : ℝ) (hD : 0 ≤ D) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀,
      let n := (k : ℝ) ^ 20
      let L := (k : ℝ) ^ 19
      2 ≤ k ∧ 1 ≤ n ∧ U ≤ n ^ υ ∧ V ≤ Real.log n ∧
        (∀ r : ℝ, 0 ≤ r → r ≤ n ^ (1 - lam) → D * (r * n ^ υ) ≤ n) ∧
        1 ≤ L := by
  have hk : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hn : Tendsto (fun k : ℕ => (k : ℝ) ^ 20) atTop atTop := by
    simpa only [Real.rpow_natCast, Function.comp_def] using
      (tendsto_rpow_atTop (show (0 : ℝ) < ((20 : ℕ) : ℝ) by norm_num)).comp hk
  have hpow := ((tendsto_rpow_atTop hυ).comp hn).eventually_ge_atTop U
  have hlog := (Real.tendsto_log_atTop.comp hn).eventually_ge_atTop V
  have hreg := ((tendsto_rpow_atTop (sub_pos.mpr hυlam)).comp hn).eventually_ge_atTop D
  refine eventually_atTop.mp ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ), hpow, hlog, hreg] with k hk hU hV hreg
  dsimp only at hU hV hreg ⊢
  let n := (k : ℝ) ^ 20
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hn₁ : 1 ≤ n := one_le_pow₀ hk'
  refine ⟨hk, hn₁, hU, hV, ?_, one_le_pow₀ hk'⟩
  intro r _hr hupper
  have hn₀ := zero_lt_one.trans_le hn₁
  calc
    D * (r * n ^ υ) ≤ D * (n ^ (1 - lam) * n ^ υ) := by gcongr
    _ ≤ n ^ (lam - υ) * (n ^ (1 - lam) * n ^ υ) :=
      mul_le_mul_of_nonneg_right hreg (by positivity)
    _ = n := by
      rw [← Real.rpow_add hn₀, ← Real.rpow_add hn₀, show lam - υ + (1 - lam + υ) = 1 by ring,
        Real.rpow_one]

end FPPCurvature
