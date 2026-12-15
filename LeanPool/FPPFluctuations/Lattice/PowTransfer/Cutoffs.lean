/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowDirect
import LeanPool.FPPFluctuations.Lattice.PowDirect.FirstBudget
import LeanPool.FPPFluctuations.Lattice.PowRare.Decay
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Movement cutoffs and decay estimates for the integrated transfer charge. -/

public section

open Filter
open scoped Topology ENNReal

namespace FPPLattice

theorem powTransfer_eventually_firstMove {a : ℝ} (ha : 0 < a) (ha₁ : a < 1) (L : ℝ) :
    ∀ᶠ n : ℕ in atTop, 8 ≤ powFirstMove a n ∧
      L ≤ (powFirstMove a n : ℝ) / 100 ∧ (powFirstMove a n : ℝ) / 100 ≤ n := by
  have ht := Real.tendsto_log_atTop.comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [pow_direct_eventually_first_move_bounds ha ha₁,
    ht.eventually_ge_atTop (2 * Real.log (max 1 (25 * L)))] with n hb hlog
  obtain ⟨_, _, hR, hRlog, _, hlast⟩ := hb
  change 2 * Real.log (max 1 (25 * L)) ≤ Real.log (Real.log n) at hlog
  have hM : 0 < max 1 (25 * L) := zero_lt_one.trans_le (le_max_left _ _)
  have he : max 1 (25 * L) ≤ (powFirstMove a n : ℝ) / 4 :=
    (Real.log_le_log_iff hM (by linarith only [hR])).mp (by linarith only [hRlog, hlog])
  have hn : (8 : ℝ) ≤ powFirstMove a n := by linarith only [hR]
  exact ⟨by exact_mod_cast hn, by linarith only [he, le_max_right (1 : ℝ) (25 * L)], hlast⟩

private theorem powTransfer_eventually_exp_bound (a c : ℝ) (hc : 0 < c) :
    ∀ᶠ l : ℝ in atTop, Real.exp (-(c * l / (Real.log l) ^ (4 * a / 10))) ≤ (l ^ 2)⁻¹ := by
  filter_upwards [powRare_eventually_poly_le_exp (4 * a / 10) c 2 hc,
    eventually_gt_atTop (1 : ℝ)] with l hl h₁
  rw [Real.rpow_two, powRareRate, ← mul_div_assoc] at hl
  rw [Real.exp_neg]
  exact inv_anti₀ (by positivity) hl

theorem powTransfer_eventually_rare_charge (a c₁ c₂ D₁ D₂ E ε : ℝ)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    (hE : 0 < E) (hε : 0 < ε) :
    ∀ᶠ l : ℝ in atTop,
      4 * (D₁ * Real.exp (-(c₁ * l / (Real.log l) ^ (4 * a / 10)))) +
        2 * (E * l) * (D₂ * Real.exp (-(c₂ * l / (Real.log l) ^ (4 * a / 10)))) ≤ ε := by
  filter_upwards [powTransfer_eventually_exp_bound a c₁ hc₁,
    powTransfer_eventually_exp_bound a c₂ hc₂,
    eventually_ge_atTop (1 : ℝ), eventually_ge_atTop ((4 * D₁ + 2 * E * D₂) / ε)]
    with l hl₁ hl₂ hl hlast
  have hlpos : 0 < l := zero_lt_one.trans_le hl
  calc
    _ ≤ 4 * (D₁ * (l ^ 2)⁻¹) + 2 * (E * l) * (D₂ * (l ^ 2)⁻¹) := by gcongr
    _ ≤ (4 * D₁ + 2 * E * D₂) / l := by
      have hh := mul_le_mul_of_nonneg_left hl (show 0 ≤ 4 * D₁ by positivity)
      apply (le_div_iff₀ hlpos).mpr
      field_simp
      nlinarith only [hh, mul_le_mul_of_nonneg_right hh hlpos.le]
    _ ≤ ε := (div_le_iff₀ hlpos).mpr (by
      have hh := (div_le_iff₀ hε).mp hlast
      linarith only [hh])

end FPPLattice
