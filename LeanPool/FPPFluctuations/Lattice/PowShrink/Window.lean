/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowDirect
public import LeanPool.FPPFluctuations.Lattice.PowWidth.Defs
import LeanPool.FPPFluctuations.Lattice.PowWidth.Envelope
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The integer lengths and admissible slope windows used in the contradiction. -/

public section

namespace FPPLattice

open CurvatureVariance Set Filter
open scoped Topology

/-- Failure of shrinkage bounds the loss of width and all preceding widths. -/
theorem pow_shrink_widths_of_failure (μ : PtNorm 1) (t : Icc (-1 : ℝ) 1)
    {l₀ k l δ : ℝ} (hk : l₀ ≤ k) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 2)
    (hfail : (1 - δ) * powWidthEnvelope μ t l₀ ⟨k, hk⟩ < powWidth μ t l) :
    powWidth μ t k - powWidth μ t l ≤ 2 * δ * powWidth μ t l ∧
    ∀ j : ℝ, l₀ ≤ j → j ≤ k → powWidth μ t j ≤ 2 * Real.exp (k - j) * powWidth μ t l := by
  let V := powWidthEnvelope μ t l₀ ⟨k, hk⟩
  let u := powWidth μ t l
  have hV := pow_widthEnvelope_nonneg μ t l₀ ⟨k, hk⟩
  change 0 ≤ V at hV
  change (1 - δ) * V < u at hfail
  have htwo : V ≤ 2 * u := by nlinarith only [hδ', hV, hfail]
  constructor
  · have hU := pow_width_le_envelope μ t l₀ ⟨k, hk⟩
    change powWidth μ t k ≤ V at hU
    nlinarith only [hU, hfail, mul_le_mul_of_nonneg_left htwo hδ]
  · intro j hj hjk
    have hh := pow_weightedWidth_le_envelope μ t l₀ ⟨k, hk⟩ ⟨hj, hjk⟩
    change Real.exp (j - k) * powWidth μ t j ≤ V at hh
    rw [show j - k = -(k - j) by ring, Real.exp_neg, ← div_eq_inv_mul,
      div_le_iff₀ (Real.exp_pos _)] at hh
    exact hh.trans (by
      simpa only [mul_assoc, mul_comm, mul_left_comm] using
        mul_le_mul_of_nonneg_right htwo (Real.exp_pos (k - j)).le)

/-- The chosen integer length has logarithm comparable to the window parameter. -/
theorem pow_shrink_length (c : ℝ) (hc : 0 < c) :
    ∀ᶠ l : ℝ in atTop, ∀ L u : ℝ, L ≤ l / 2 → c * Real.exp (-4 * l) ≤ u → u ≤ 4 →
      let n := ⌈Real.exp (2 * l - L) / u⌉₊
      2 ≤ n ∧ l ≤ Real.log n ∧ (L ≥ 0 → Real.log n ≤ 7 * l) ∧
        Real.exp (2 * l - L) ≤ (n : ℝ) * u ∧ (n : ℝ) * u ≤ 2 * Real.exp (2 * l - L) ∧
        (L ≥ 0 → (n : ℝ) ^ (1 / 8 : ℝ) ≤ (n : ℝ) * u) := by
  filter_upwards [eventually_ge_atTop (max 2 (2 * Real.log 4)),
    (Real.tendsto_exp_atTop.eventually_ge_atTop (2 / c))] with l hl hcl L u hL hu hu'
  have hl₂ : 2 ≤ l := (le_max_left ..).trans hl
  have hl₄ : Real.log 4 ≤ l / 2 := by
    have hbound := (le_max_right (2 : ℝ) (2 * Real.log 4)).trans hl
    linarith only [hbound]
  have hu₀ : 0 < u := (mul_pos hc (Real.exp_pos _)).trans_le hu
  let W := Real.exp (2 * l - L)
  let n := ⌈W / u⌉₊
  have h4 : 4 ≤ Real.exp (l / 2) := by
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 4)]
    exact Real.exp_le_exp.mpr hl₄
  have hlow : Real.exp l * u ≤ W := by
    calc
      _ ≤ Real.exp l * Real.exp (l / 2) :=
        mul_le_mul_of_nonneg_left (hu'.trans h4) (Real.exp_pos _).le
      _ ≤ W := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith only [hL])
  have hn := Nat.le_ceil (W / u)
  change W / u ≤ (n : ℝ) at hn
  have hW := (div_le_iff₀ hu₀).mp hn
  have hel : Real.exp l ≤ (n : ℝ) := le_of_mul_le_mul_right (hlow.trans hW) hu₀
  have h2 : (2 : ℝ) ≤ Real.exp l := by linarith only [Real.add_one_le_exp l, hl₂]
  have hn₂ : 2 ≤ n := by exact_mod_cast h2.trans hel
  have hn₀ : (0 : ℝ) < n := (Real.exp_pos _).trans_le hel
  have hlog := (Real.le_log_iff_exp_le hn₀).mpr hel
  have huW : u ≤ W := by
    have h1 : 1 ≤ Real.exp l := Real.one_le_exp (by linarith only [hl₂])
    exact (le_mul_of_one_le_left hu₀.le h1).trans hlow
  have hW' : (n : ℝ) * u ≤ 2 * W := by
    have hceil := (Nat.ceil_lt_add_one (div_nonneg (Real.exp_pos _).le hu₀.le) : (n : ℝ) < W / u +
      1)
    have h' := mul_le_mul_of_nonneg_right hceil.le hu₀.le
    rw [add_mul, div_mul_cancel₀ _ hu₀.ne', one_mul] at h'
    linarith only [h', huW]
  have hup (hL₀ : 0 ≤ L) : Real.log n ≤ 7 * l := by
    apply (Real.log_le_iff_le_exp hn₀).mpr
    apply le_of_mul_le_mul_right _ hu₀
    calc
      (n : ℝ) * u ≤ 2 * W := hW'
      _ ≤ 2 * Real.exp (2 * l) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hL₀])) (by norm_num)
      _ ≤ Real.exp (7 * l) * u := by
        have hce := (div_le_iff₀ hc).mp hcl
        have h := mul_le_mul_of_nonneg_right hce (Real.exp_pos (2 * l)).le
        calc
          _ ≤ Real.exp l * c * Real.exp (2 * l) := h
          _ = Real.exp (7 * l) * (c * Real.exp (-4 * l)) := by
            rw [mul_comm (Real.exp l) c, mul_assoc, ← Real.exp_add,
              mul_comm (Real.exp (7 * l)) _, mul_assoc, ← Real.exp_add]
            congr 2; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le
  refine ⟨hn₂, hlog, hup, hW, hW', fun hL₀ => ?_⟩
  rw [Real.rpow_def_of_pos hn₀]
  exact (Real.exp_le_exp.mpr (by linarith only [hup hL₀, hL, hl₂])).trans hW

/-- The Hölder estimate supplies admissible windows at lengths without a failed shrink bound. -/
theorem pow_shrink_default_slow (μ : PtNorm 1) (H : ℝ) (hH : 0 < H)
    (hholder : ∀ s t : ℝ, |deriv (slopeCost μ) s - deriv (slopeCost μ) t| ≤
      H * |s - t| ^ (1 / 4 : ℝ)) :
    ∀ᶠ n : ℕ in atTop, PowSlowWindow n 0 ((n : ℝ) ^ (1 / 8 : ℝ)) μ := by
  have hlim := (tendsto_exp_mul_div_rpow_atTop 50 (7 / 32) (by norm_num)).comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop (2 : ℕ), hlim.eventually_ge_atTop H] with n hn hh
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn₁ : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hlog := Real.log_pos hn₁
  refine ⟨hn, fun u hu => ?_⟩
  have hu' : |u| ≤ (n : ℝ) ^ (-(7 / 8) : ℝ) := by
    refine hu.trans ?_
    change (n : ℝ) ^ (1 / 8 : ℝ) / (2 * n) ≤ _
    rw [show (-(7 / 8) : ℝ) = 1 / 8 - 1 by norm_num, Real.rpow_sub hn₀, Real.rpow_one]
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg hn₀.le _) hn₀ (by linarith only [hn₀])
  have hh' : H ≤ (Real.exp (Real.log n * (7 / 32))) / (Real.log n) ^ (50 : ℝ) := by
    simpa only [Function.comp_apply, mul_comm (7 / 32 : ℝ)] using hh
  calc
    _ ≤ H * |u| ^ (1 / 4 : ℝ) := by simpa only [zero_add, sub_zero] using hholder u 0
    _ ≤ H * ((n : ℝ) ^ (-(7 / 8) : ℝ)) ^ (1 / 4 : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hu' (by norm_num)) hH.le
    _ ≤ _ := by
      rw [← Real.rpow_mul hn₀.le, show (-(7 / 8) : ℝ) * (1 / 4) = -(7 / 32) by norm_num,
        Real.rpow_neg hn₀.le, ← div_eq_mul_inv, Real.rpow_neg hlog.le]
      rw [Real.rpow_def_of_pos hn₀]
      rw [div_le_iff₀ (Real.exp_pos _), mul_comm, ← div_eq_mul_inv]
      exact hh'

end FPPLattice
