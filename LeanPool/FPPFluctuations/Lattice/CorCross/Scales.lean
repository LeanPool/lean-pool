/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Basic.ENNReal.Real

/-! Scale inequalities for finite-tube errors, endpoint entropy, and the original choice of length.
-/

public section

open Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

theorem corCross_scale_estimates {Cₜ Dₜ D C b L h : ℝ}
    (hD₂ : 2 ≤ D) (hDD : Dₜ ≤ D) (hC : max 40000 (Cₜ * 100 ^ Dₜ) ≤ C)
    (hb : 0 < b) (hb₁ : b ≤ 1) (hL : 2 ≤ L) (hh : C * (L / b) ^ D ≤ h) :
    1 ≤ h ∧ h ≤ (⌈L * h⌉₊ : ℝ) ∧
      b / (100 * L) * (⌈L * h⌉₊ : ℝ) ≤ b * h / 50 ∧
      Cₜ * (b / (100 * L)) ^ (-Dₜ) ≤ h ∧
      8 * Real.log (4 * (⌈L * h⌉₊ : ℝ) + 1) ≤ b * h / 4 := by
  let x := L / b
  let R : ℝ := ⌈L * h⌉₊
  have hL₀ : 0 < L := by linarith
  have hx : 1 ≤ x := (le_div_iff₀ hb).mpr (by linarith)
  have hc : 40000 ≤ C := (le_max_left _ _).trans hC
  have hp : x ^ (2 : ℝ) ≤ x ^ D := Real.rpow_le_rpow_of_exponent_le hx hD₂
  rw [Real.rpow_two] at hp
  have hh' : 40000 * x ^ 2 ≤ h := by
    exact (mul_le_mul hc hp (sq_nonneg _) (by linarith)).trans hh
  have hx₂ : 1 ≤ x ^ 2 := by nlinarith only [hx, sq_nonneg (x - 1)]
  have hh₁ : 1 ≤ h := by linarith only [hh', hx₂]
  have hLh : 1 ≤ L * h := hh₁.trans (le_mul_of_one_le_left (by linarith) (by linarith))
  have hLR : L * h ≤ R := Nat.le_ceil _
  have hRu : R < L * h + 1 := Nat.ceil_lt_add_one (by linarith only [hLh])
  have hR₂ : R ≤ 2 * (L * h) := by linarith only [hRu, hLh]
  refine ⟨hh₁, ?_, ?_, ?_, ?_⟩
  · exact (le_mul_of_one_le_left (by linarith : 0 ≤ h) (by linarith : 1 ≤ L)).trans hLR
  · change b / (100 * L) * R ≤ _
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity : 0 < 100 * L) (by norm_num)]
    nlinarith only [mul_le_mul_of_nonneg_left hR₂ hb.le]
  · have hd : 0 < b / (100 * L) := by positivity
    have hinv : (b / (100 * L))⁻¹ = 100 * x := by dsimp [x]; field_simp
    rw [Real.rpow_neg hd.le, ← Real.inv_rpow hd.le, hinv, Real.mul_rpow (by norm_num : (0 : ℝ) ≤
      100)
      (by linarith : 0 ≤ x), ← mul_assoc]
    exact (mul_le_mul ((le_max_right _ _).trans hC)
      (Real.rpow_le_rpow_of_exponent_le hx hDD) (Real.rpow_nonneg (by linarith) _)
      (by linarith)).trans hh
  · change 8 * Real.log (4 * R + 1) ≤ _
    have hR : 0 ≤ R := Nat.cast_nonneg _
    have hlog := Real.log_le_rpow_div (show 0 ≤ 4 * R + 1 by linarith)
      (show (0 : ℝ) < 1 / 2 by norm_num)
    rw [← Real.sqrt_eq_rpow] at hlog
    have hsqrt : Real.sqrt (4 * R + 1) ≤ 3 * Real.sqrt (L * h) := by
      have h := Real.sqrt_le_sqrt (show 4 * R + 1 ≤ 9 * (L * h) by linarith only [hRu, hLh])
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 9), show Real.sqrt 9 = 3 by
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h
      exact h
    have hsq : 40000 * L ≤ b ^ 2 * h := by
      have hx' : L ≤ x * x * b ^ 2 := by
        dsimp only [x]
        rw [show L / b * (L / b) * b ^ 2 = L * L by field_simp]
        exact le_mul_of_one_le_left hL₀.le (by linarith)
      nlinarith only [mul_le_mul_of_nonneg_right hh' (sq_nonneg b), hx']
    have hroot : Real.sqrt (L * h) ≤ b * h / 192 := by
      refine (Real.sqrt_le_left (by positivity)).mpr ?_
      have hm := mul_le_mul_of_nonneg_right hsq (show 0 ≤ h by linarith only [hh₁])
      have hn : 0 ≤ L * h := by positivity
      nlinarith only [hm, hn]
    linarith only [hlog, hsqrt, hroot]

theorem corCross_exp_absorb {R b h : ℝ} (hR : 0 ≤ R)
    (hlog : 8 * Real.log (4 * R + 1) ≤ b * h / 4) :
    ENNReal.ofReal ((4 * R + 1) ^ 8) * ENNReal.ofReal (Real.exp (-(98 / 100 * b * h))) ^ 2 ≤
      ENNReal.ofReal (Real.exp (-(17 / 10 * b * h))) := by
  have hX : 0 < 4 * R + 1 := by linarith
  have hbh : 0 ≤ b * h := by
    have := Real.log_nonneg (show 1 ≤ 4 * R + 1 by linarith)
    linarith only [hlog, this]
  rw [← ENNReal.ofReal_pow (Real.exp_nonneg _), ← ENNReal.ofReal_mul (pow_nonneg hX.le _)]
  apply ENNReal.ofReal_le_ofReal
  rw [← Real.exp_log hX, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  push_cast
  linarith only [hlog, hbh]

/-- A small enough reciprocal aspect parameter puts the entire secant window below the
chosen endpoint tolerance while keeping its right endpoint above the required rate. -/
theorem corCross_original_parameters {A Dc C K d₀ c cap : ℝ} (hA : 0 < A) (hDc : 1 ≤ Dc)
    (hC : 2 ≤ C) (hK : 1 ≤ K) (hd₀ : 0 < d₀) (hc : 0 < c) (hcap : 0 < cap) :
    ∃ b₀ : ℝ, 0 < b₀ ∧ ∀ b ∈ Ioo 0 b₀,
      let L := Real.exp (b ^ (-(A + 1)))
      let d := b / K
      let w := min cap (Real.exp (-(d ^ (-A))))
      b ≤ 1 ∧ 2 ≤ L ∧ d ∈ Ioo 0 d₀ ∧ 0 < w ∧
        C * (L / b) ^ Dc ≤ L ^ (2 * Dc + 1) ∧ b / L < c * w ^ 2 := by
  let X := max C (max (4 * K ^ A) (max (2 / c) (1 / (c * cap ^ 2))))
  have hX₂ : 2 ≤ X := hC.trans (le_max_left _ _)
  have hX : 0 < X := by linarith
  refine ⟨min d₀ (1 / X), lt_min hd₀ (by positivity), ?_⟩
  intro b hb L d w
  have hb₀ : 0 < b := hb.1
  let x := 1 / b
  let Y := x ^ (A + 1)
  have hxX : X < x := by
    have H := (lt_div_iff₀ hX).mp (hb.2.trans_le (min_le_right _ _))
    exact (lt_div_iff₀ hb.1).mpr (by nlinarith only [H])
  have hx₂ : 2 ≤ x := hX₂.trans hxX.le
  have hx₀ : 0 < x := by linarith
  have hx₁ : 1 ≤ x := by linarith
  have hb₁ : b ≤ 1 := by
    have H := (le_div_iff₀ hb.1).mp hx₁
    linarith only [H]
  have hY : x ≤ Y := by
    have H := Real.rpow_le_rpow_of_exponent_le hx₁ (show 1 ≤ A + 1 by linarith)
    rwa [Real.rpow_one] at H
  have hL : L = Real.exp Y := by
    dsimp only [L, Y, x]
    rw [one_div, Real.inv_rpow hb.1.le, Real.rpow_neg hb.1.le]
  have hxL : x ≤ L := by
    rw [hL]
    exact hY.trans ((lt_of_lt_of_le (lt_add_one _) (Real.add_one_le_exp _))).le
  have hC₁ : C ≤ L := ((le_max_left _ _).trans hxX.le).trans hxL
  have hL₂ : 2 ≤ L := hx₂.trans hxL
  have hL₀ : 0 < L := by linarith
  have hd : d ∈ Ioo 0 d₀ := ⟨div_pos hb.1 (by linarith),
    (div_le_self hb.1.le hK).trans_lt (hb.2.trans_le (min_le_left _ _))⟩
  have hw : 0 < w := lt_min hcap (Real.exp_pos _)
  have hpow : d ^ (-A) = K ^ A * x ^ A := by
    have he : d⁻¹ = K * x := by dsimp only [d, x]; field_simp
    rw [Real.rpow_neg hd.1.le, ← Real.inv_rpow hd.1.le, he,
      Real.mul_rpow (by linarith : 0 ≤ K) hx₀.le]
  have hxK : 4 * K ^ A ≤ x := (le_max_left _ _).trans
    ((le_max_right _ _).trans hxX.le)
  have hwindow : 2 * d ^ (-A) ≤ Y / 2 := by
    rw [hpow]
    have H := mul_le_mul_of_nonneg_right hxK (Real.rpow_nonneg hx₀.le A)
    dsimp only [Y]
    rw [Real.rpow_add hx₀, Real.rpow_one]
    linarith only [H, show x * x ^ A = x ^ A * x by ring]
  refine ⟨hb₁, hL₂, hd, hw, ?_, ?_⟩
  · have H : L / b ≤ L * L := by
      rw [div_eq_mul_inv, ← one_div]
      exact mul_le_mul_of_nonneg_left hxL hL₀.le
    calc
      C * (L / b) ^ Dc ≤ L * (L * L) ^ Dc :=
        mul_le_mul hC₁ (Real.rpow_le_rpow (by positivity) H (by linarith))
          (Real.rpow_nonneg (by positivity) _) hL₀.le
      _ = L ^ (2 * Dc + 1) := by
        rw [Real.mul_rpow hL₀.le hL₀.le, Real.rpow_add hL₀,
          show 2 * Dc = Dc + Dc by ring, Real.rpow_add hL₀, Real.rpow_one]
        ring
  · have hbL : b / L ≤ Real.exp (-Y) := by
      rw [hL, Real.exp_neg, ← one_div]
      exact div_le_div_of_nonneg_right hb₁ (Real.exp_pos _).le
    have hcap' : Real.exp (-Y) < c * cap ^ 2 := by
      have H : 1 / (c * cap ^ 2) ≤ x := (le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans hxX.le))
      rw [Real.exp_neg, ← one_div, one_div_lt (Real.exp_pos _) (by positivity)]
      exact (H.trans hY).trans_lt ((lt_of_lt_of_le (lt_add_one _) (Real.add_one_le_exp _)))
    have hc' : Real.exp (-(Y / 2)) < c := by
      have H : 2 / c ≤ x := (le_max_left _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans hxX.le))
      rw [Real.exp_neg, ← one_div, one_div_lt (Real.exp_pos _) hc]
      exact lt_of_le_of_lt (by linarith only [H, hY,
        show 2 / c = 2 * (1 / c) by ring]) ((lt_of_lt_of_le (lt_add_one _) (Real.add_one_le_exp _)))
    have hwin' : Real.exp (-Y) < c * Real.exp (-(d ^ (-A))) ^ 2 := by
      rw [← Real.exp_natCast_mul]
      calc
        Real.exp (-Y) = Real.exp (-(Y / 2)) * Real.exp (-(Y / 2)) := by
          rw [← Real.exp_add]
          congr 1
          ring
        _ < c * Real.exp (-(Y / 2)) :=
          mul_lt_mul_of_pos_right hc' (Real.exp_pos _)
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
          norm_num
          linarith only [hwindow])) hc.le
    rcases min_choice cap (Real.exp (-(d ^ (-A)))) with H | H
    · exact hbL.trans_lt (by simpa only [w, H] using hcap')
    · exact hbL.trans_lt (by simpa only [w, H] using hwin')

end FPPLattice
