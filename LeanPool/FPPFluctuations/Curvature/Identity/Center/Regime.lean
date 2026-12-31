/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import LeanPool.FPPFluctuations.Lattice.Scale

/-! Uniform choices of the doubling exponent, rounding regime, and rough slope scale. -/

public section

open Filter

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- The error exponent can be small enough both for the geometric contraction and for
the small-slope induction at every allowed value of the terminal-radius exponent. -/
theorem center_choose_gamma {ρ ξ p : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1)
    (hξ : 0 < ξ) (hp : 0 < p) :
    ∃ γ : ℝ, 0 < γ ∧ γ < 1 / 40 ∧ ρ * ((2 : ℝ) ^ γ) ^ 2 < 1 ∧ 2 * γ * p < ξ := by
  let δ := -Real.log ρ / (4 * Real.log 2)
  have hl := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hδ : 0 < δ := div_pos (neg_pos.mpr (Real.log_neg hρ hρ')) (by positivity)
  let γ := min (1 / 100) (min δ (ξ / (4 * p)))
  have hγ : 0 < γ := lt_min (by norm_num) (lt_min hδ (by positivity))
  have hγ₀ : γ ≤ 1 / 100 := min_le_left _ _
  have hγδ : γ ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have hγξ : γ ≤ ξ / (4 * p) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨γ, hγ, hγ₀.trans_lt (by norm_num), ?_, ?_⟩
  · have hh : δ * (4 * Real.log 2) = -Real.log ρ :=
      div_mul_cancel₀ _ (by positivity : 0 < 4 * Real.log 2).ne'
    have hlog : Real.log ρ + Real.log 2 * γ * 2 < 0 := by
      nlinarith only [hh, mul_le_mul_of_nonneg_right hγδ hl.le, Real.log_neg hρ hρ']
    rw [← Real.exp_log hρ, Real.rpow_def_of_pos (by norm_num), ← Real.exp_natCast_mul,
        ← Real.exp_add]
    simpa only [Nat.cast_ofNat, mul_comm (2 : ℝ)] using
      (Real.exp_lt_exp.mpr hlog).trans_eq Real.exp_zero
  · have := (le_div_iff₀ (show 0 < 4 * p by positivity)).mp hγξ
    linarith only [this, hξ]

/-- At sufficiently large layers the scale bound, rounding tolerance, and minimum
lag for the contraction can all be imposed uniformly. -/
theorem center_eventually_layer {c u : ℝ} (hc : 0 < c) (hu : 0 < u) (l₀ : ℝ) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀,
      let L := (k : ℝ) ^ 19
      2 ≤ k ∧ l₀ ≤ L ∧ 1 ≤ c * L ^ (1 / 4 : ℝ) ∧ (1 / 2 : ℝ) ≤ (u / 2) * L := by
  have hL : Tendsto (fun k : ℕ => (k : ℝ) ^ 19) atTop atTop := by
    simpa only [Real.rpow_natCast, Function.comp_def] using
      (tendsto_rpow_atTop (show (0 : ℝ) < ((19 : ℕ) : ℝ) by norm_num)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  have hQ := ((tendsto_rpow_atTop (show 0 < (1 / 4 : ℝ) by norm_num)).comp hL
    |>.const_mul_atTop hc).eventually_ge_atTop 1
  have hRound := (hL.const_mul_atTop (show 0 < u / 2 by positivity)).eventually_ge_atTop (1 / 2)
  exact eventually_atTop.mp (eventually_ge_atTop 2 |>.and (hL.eventually_ge_atTop l₀)
    |>.and (hQ.and hRound) |>.mono fun _ ⟨⟨h₁, h₂⟩, h₃, h₄⟩ => ⟨h₁, h₂, h₃, h₄⟩)

/-- From f:rough, all lags above one layer have squared scale per unit lag bounded
by a negative power of the problem size. -/
theorem center_rough_slope (μ : PtNorm 1) (t : ℝ) {ξ G : ℝ} (hξ : 0 < ξ)
    {k : ℕ} (hk : 1 ≤ k) {l : ℝ} (hl : (k : ℝ) ^ 19 ≤ l)
    (hQ : scaleR μ l t ≤ G * l ^ (1 / 2 - ξ : ℝ)) :
    scaleU μ l t ≤ G ^ 2 * ((k : ℝ) ^ 20) ^ (-ξ) := by
  have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk₀ := zero_lt_one.trans_le hk₁
  have hl₀ := (pow_pos hk₀ 19).trans_le hl
  have hQ₀ := (Provider.scaleR_spec μ hl₀ t).1
  have hW := pow_le_pow_left₀ hQ₀.le hQ 2
  rw [mul_pow, ← Real.rpow_mul_natCast hl₀.le] at hW
  norm_num at hW
  have hhalf : ((k : ℝ) ^ 20) ^ (1 / 2 : ℝ) ≤ l := by
    rw [← Real.rpow_natCast_mul hk₀.le]
    norm_num
    calc
      _ = (k : ℝ) ^ (10 : ℕ) := by
        rw [← Real.rpow_natCast]
      _ ≤ (k : ℝ) ^ 19 := pow_le_pow_right₀ hk₁ (by norm_num)
      _ ≤ l := hl
  unfold scaleU
  calc
    _ ≤ (G ^ 2 * l ^ ((1 / 2 - ξ) * 2 : ℝ)) / l :=
      div_le_div_of_nonneg_right hW hl₀.le
    _ = G ^ 2 * l ^ (-(2 * ξ)) := by
      rw [mul_div_assoc, show (-(2 * ξ)) = ((1 / 2 - ξ) * 2 - 1 : ℝ) by ring,
        Real.rpow_sub hl₀, Real.rpow_one]
    _ ≤ _ := by
      have hh := Real.rpow_le_rpow_of_nonpos
        (by positivity : 0 < ((k : ℝ) ^ 20) ^ (1 / 2 : ℝ)) hhalf (by linarith only [hξ] : -(2 * ξ) ≤
        0)
      rw [← Real.rpow_mul (by positivity), show (1 / 2 : ℝ) * -(2 * ξ) = -ξ by ring] at hh
      exact mul_le_mul_of_nonneg_left hh (sq_nonneg G)

end FPPCurvature
