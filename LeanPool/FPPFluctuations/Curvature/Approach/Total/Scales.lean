/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
public import LeanPool.FPPFluctuations.Curvature.Approach.Total.Grid
import LeanPool.FPPFluctuations.Curvature.Approach.Total.Radii
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.API
import LeanPool.FPPFluctuations.Curvature.Profile.Cost.Radius
import LeanPool.FPPFluctuations.Curvature.Identity.Center.Radii
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Scale comparisons for the fine radii, including the absorption of logarithmic slacks. -/

public section

open Filter
open scoped Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

theorem encounter_tendsto_size : Tendsto (fun k : ℕ => ((k ^ 20 : ℕ) : ℝ)) atTop atTop := by
  simpa only [Nat.cast_pow, Real.rpow_natCast, Function.comp_def] using
    (tendsto_rpow_atTop (show (0 : ℝ) < (20 : ℕ) by norm_num)).comp tendsto_natCast_atTop_atTop

theorem encounter_fine_ratio {k : ℕ} (hk : 0 < k) {j : ℕ} {β : ℝ}
    (hj : j ∈ radiiExps (k ^ 20) (k ^ 19) (1 / 20 - 2 * β) (1 / 20 - β)) :
    ((k ^ 20 : ℕ) : ℝ) ^ β ≤ (2 : ℝ) ^ j ∧
      (2 : ℝ) ^ j ≤ ((k ^ 20 : ℕ) : ℝ) ^ (2 * β) := by
  have hn : (0 : ℝ) < ((k ^ 20 : ℕ) : ℝ) := by exact_mod_cast pow_pos hk 20
  have hL : (0 : ℝ) < ((k ^ 19 : ℕ) : ℝ) := by exact_mod_cast pow_pos hk 19
  have hr := (Finset.mem_filter.mp hj).2
  have he (s : ℝ) :
      ((k ^ 20 : ℕ) : ℝ) ^ (19 / 20 + s) = ((k ^ 20 : ℕ) : ℝ) ^ s * (k ^ 19 : ℕ) := by
    rw [Real.rpow_add hn, ← encounter_layer_eq_rpow hk, mul_comm]
  rw [show 1 - (1 / 20 - β) = 19 / 20 + β by ring,
    show 1 - (1 / 20 - 2 * β) = 19 / 20 + 2 * β by ring, he, he] at hr
  exact ⟨le_of_mul_le_mul_right hr.1 hL, le_of_mul_le_mul_right hr.2 hL⟩

theorem encounter_absorb_fine_slack (β A C c : ℝ) (hβ : 0 < β) (hC : 0 < C) (hc : 0 < c) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ j ∈ radiiExps (k ^ 20) (k ^ 19) (1 / 20 - 2 * β) (1 / 20 - β),
      C * Real.log ((k ^ 20 : ℕ) : ℝ) ^ A ≤ c * ((2 : ℝ) ^ j) ^ (1 / 10 : ℝ) := by
  obtain ⟨k₀, hk₀⟩ := encounter_eventually_log_slack A (β / 10) (c / C) (by positivity)
    (div_pos hc hC)
  refine ⟨max 1 k₀, fun k hk j hj => ?_⟩
  have hkp : 0 < k := by omega
  have hcoef := mul_le_mul_of_nonneg_left (hk₀ k ((le_max_right _ _).trans hk)) hC.le
  have hf : C * (c / C) = c := by field_simp
  rw [← mul_assoc, hf] at hcoef
  refine hcoef.trans (mul_le_mul_of_nonneg_left ?_ hc.le)
  rw [show β / 10 = β * (1 / 10) by ring, Real.rpow_mul (by positivity)]
  exact Real.rpow_le_rpow (by positivity) (encounter_fine_ratio hkp hj).1 (by norm_num)

theorem encounter_fine_end_room {L ρ : ℕ} (hL : 0 < L) (hρ : 0 < ρ) (a b i : ℤ)
    (hleft : 24 * ((ρ : ℝ) * L) ≤ (((i - a) * L : ℤ) : ℝ))
    (hright : 24 * ((ρ : ℝ) * L) ≤ (((b - i) * L : ℤ) : ℝ)) :
    a + 20 * (ρ : ℤ) ≤ encounterGridCut ρ i ∧ encounterGridCut ρ i + 20 * (ρ : ℤ) ≤ b := by
  have hl : (0 : ℝ) < L := by exact_mod_cast hL
  have hl' : 24 * (ρ : ℝ) ≤ (i : ℝ) - a := by
    push_cast at hleft
    exact le_of_mul_le_mul_right (by linarith only [hleft]) hl
  have hr' : 24 * (ρ : ℝ) ≤ (b : ℝ) - i := by
    push_cast at hright
    exact le_of_mul_le_mul_right (by linarith only [hright]) hl
  have hh₁ : 24 * (ρ : ℤ) ≤ i - a := by exact_mod_cast hl'
  have hh₂ : 24 * (ρ : ℤ) ≤ b - i := by exact_mod_cast hr'
  have H := encounterGridCut_bounds hρ i
  exact ⟨by omega, by omega⟩

theorem encounter_scaleW_ratio (μ : PtNorm 1) (t L r c : ℝ)
    (hc : 0 < c) (hLr : L ≤ r) (hL : 0 < L)
    (hQl : 0 ≤ scaleR μ L t) (hQr : 0 ≤ scaleR μ r t)
    (hlower : c * (r / L) ^ (1 / 10 : ℝ) * scaleR μ L t ≤ scaleR μ r t)
    (hupper : scaleR μ r t ≤ Real.sqrt (r / L) * scaleR μ L t) :
    c ^ 2 * ((r / L) ^ (1 / 10 : ℝ)) ^ 2 * scaleW μ L t ≤ scaleW μ r t ∧
      scaleW μ r t ≤ (r / L) * scaleW μ L t ∧
      scaleW μ L t ≤ c⁻¹ ^ 2 * scaleW μ r t := by
  have hratio : 1 ≤ r / L := (one_le_div hL).mpr hLr
  have hl : 1 ≤ (r / L) ^ (1 / 10 : ℝ) := Real.one_le_rpow hratio (by norm_num)
  have hc' : c * scaleR μ L t ≤ scaleR μ r t :=
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hc.le hl) hQl).trans hlower
  unfold scaleW
  constructor
  · simpa only [mul_pow] using pow_le_pow_left₀ (by positivity) hlower 2
  · refine ⟨?_, ?_⟩
    · simpa only [mul_pow, Real.sq_sqrt (zero_le_one.trans hratio)] using
        pow_le_pow_left₀ hQr hupper 2
    · rw [← mul_pow]
      exact pow_le_pow_left₀ hQl ((le_inv_mul_iff₀ hc).mpr (by simpa only [mul_comm c] using hc')) 2

end FPPCurvature
