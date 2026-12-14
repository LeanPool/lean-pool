/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-! The polylogarithmic width and its comparison with powers of the longitudinal scale. -/

public section

open Filter
open scoped Topology

namespace FPPLattice

/-- Width of the fresh test box, after choosing a direction cutoff exponent D. -/
@[expose] noncomputable def regVarianceWidth (D n : ℕ) : ℕ :=
  ⌈Real.log n ^ (D + 2)⌉₊

/-- Any fixed positive power eventually dominates the box width. -/
theorem regGain_eventually_width_le_rpow (D : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, (regVarianceWidth D n : ℝ) ≤ (n : ℝ) ^ δ := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog := (Real.tendsto_log_atTop.comp hn).eventually_ge_atTop 1
  have hsmall := ((isLittleO_log_rpow_rpow_atTop ((D + 2 : ℕ) : ℝ) hδ).comp_tendsto hn).bound
    (show (0 : ℝ) < 1 / 2 by norm_num)
  have hpow := ((tendsto_rpow_atTop hδ).comp hn).eventually_ge_atTop 2
  filter_upwards [hlog, hsmall, hpow] with n hl hs hp
  change 1 ≤ Real.log (n : ℝ) at hl
  change ‖Real.log (n : ℝ) ^ ((D + 2 : ℕ) : ℝ)‖ ≤ (1 / 2 : ℝ) * ‖(n : ℝ) ^ δ‖ at hs
  change 2 ≤ (n : ℝ) ^ δ at hp
  rw [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg (by linarith only [hl]) _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at hs
  have hc := Nat.ceil_lt_add_one (a := Real.log (n : ℝ) ^ (D + 2))
    (pow_nonneg (show 0 ≤ Real.log (n : ℝ) by linarith only [hl]) _)
  change (⌈Real.log (n : ℝ) ^ (D + 2)⌉₊ : ℝ) ≤ _
  linarith only [hs, hp, hc]

/-- At the variance width, the crossing clears the direction cutoff and the long-path
failure probability absorbs any fixed polynomial factor. -/
theorem regGain_eventually_width_bounds {D : ℕ} (hD : 1 ≤ D) {c : ℝ} (hc : 0 < c) (p : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      let b := regVarianceWidth D n
      12 ≤ b ∧ b ≤ n / 3 ∧ Real.log n ^ D ≤ ((b / 4 : ℕ) : ℝ) ∧
        (n : ℝ) ^ 2 * Real.exp (-(c * (b / 3 : ℕ))) ≤ (n : ℝ) ^ (-p) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlogs := (Real.tendsto_log_atTop.comp hn).eventually_ge_atTop
    (max 12 ((p + 2) / c))
  have hrpow := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).comp hn
  have hsqrt := hrpow.eventually_ge_atTop 3
  filter_upwards [hlogs, regGain_eventually_width_le_rpow D
    (show (0 : ℝ) < 1 / 2 by norm_num), hsqrt, eventually_ge_atTop (1 : ℕ)]
    with n hl hwidth hs hn₁
  let b := regVarianceWidth D n
  let L := Real.log (n : ℝ)
  have hL : 12 ≤ L := (le_max_left _ _).trans hl
  have hq : (p + 2) / c ≤ L := (le_max_right _ _).trans hl
  have hL₁ : 1 ≤ L := by linarith only [hL]
  have hL₀ : 0 ≤ L := zero_le_one.trans hL₁
  have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb : L ^ (D + 2) ≤ (b : ℝ) := Nat.le_ceil _
  have hLD : L ≤ L ^ D := by
    simpa only [pow_one] using pow_le_pow_right₀ hL₁ hD
  have hL₂ : (12 : ℝ) ≤ L ^ 2 := by nlinarith only [hL, sq_nonneg (L - 12)]
  have hb' : (12 : ℝ) * L ^ D ≤ (b : ℝ) := by
    rw [pow_add] at hb
    exact (mul_le_mul_of_nonneg_right hL₂ (pow_nonneg hL₀ D)).trans
      (by rwa [mul_comm])
  have hb₁ : 12 ≤ b := by
    have hh : (12 : ℝ) ≤ b := by linarith only [hb', hLD, hL]
    exact_mod_cast hh
  have hsR : (3 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := hs
  have hbn : b ≤ n / 3 := by
    have ha := mul_le_mul_of_nonneg_right hsR
      (Real.rpow_nonneg hn₀.le (1 / 2 : ℝ))
    rw [← Real.rpow_add hn₀, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one] at ha
    have hh : (3 : ℝ) * (b : ℝ) ≤ n :=
      (mul_le_mul_of_nonneg_left hwidth (by norm_num)).trans ha
    have hh' : 3 * b ≤ n := by exact_mod_cast hh
    omega
  have hrem₄ : (b : ℝ) ≤ 4 * ((b / 4 : ℕ) : ℝ) + 3 := by
    exact_mod_cast (show b ≤ 4 * (b / 4) + 3 by omega)
  have hrem₃ : (b : ℝ) ≤ 3 * ((b / 3 : ℕ) : ℝ) + 2 := by
    exact_mod_cast (show b ≤ 3 * (b / 3) + 2 by omega)
  have hcut : L ^ D ≤ ((b / 4 : ℕ) : ℝ) := by
    linarith only [hb', hrem₄, hLD, hL]
  have hrate : (p + 2) * L ≤ c * ((b / 3 : ℕ) : ℝ) := by
    have he := (div_le_iff₀ hc).1 hq
    have hh := mul_le_mul_of_nonneg_right he hL₀
    have hlb : L ^ 2 ≤ ((b / 3 : ℕ) : ℝ) := by
      rw [pow_add] at hb
      have h := mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ L ^ D by linarith only [hLD, hL])
        (sq_nonneg L)
      linarith only [h, hb, hrem₃, hL₂]
    exact (by nlinarith only [hh] : (p + 2) * L ≤ c * L ^ 2).trans
      (mul_le_mul_of_nonneg_left hlb hc.le)
  refine ⟨hb₁, hbn, hcut, ?_⟩
  have ht : Real.exp (-(c * ((b / 3 : ℕ) : ℝ))) ≤ (n : ℝ) ^ (-(p + 2)) := by
    rw [Real.rpow_def_of_pos hn₀]
    exact Real.exp_le_exp.mpr (by dsimp [L] at hrate; linarith only [hrate])
  calc
    _ ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ (-(p + 2)) := mul_le_mul_of_nonneg_left ht (by positivity)
    _ = _ := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hn₀]
      congr 1
      push_cast
      ring

end FPPLattice
