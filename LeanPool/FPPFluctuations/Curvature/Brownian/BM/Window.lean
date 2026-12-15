/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Brownian.BM.Grid
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Scale choices for the rounded joining window. -/

public section

open Filter Set
open scoped Topology

namespace FPPCurvature

theorem bm_rpow_twentieth_atTop {p : ℝ} (hp : 0 < p) :
    Tendsto (fun k : ℕ => ((k : ℝ) ^ 20) ^ p) atTop atTop :=
  (tendsto_rpow_atTop hp).comp ((tendsto_pow_atTop (by norm_num : 20 ≠ 0)).comp
    tendsto_natCast_atTop_atTop)

theorem bm_small_exp_atTop {c θ : ℝ} (hc : 0 < c) (hθ : 0 < θ) :
    ∀ᶠ R : ℝ in atTop, Real.exp (-(c * R ^ θ)) ≤ R ^ (-(1 / 2 : ℝ)) := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / (2 * θ)) c hc).comp
    (tendsto_rpow_atTop hθ)
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one), eventually_ge_atTop (1 : ℝ)] with R hR
    hR₁
  rw [Real.rpow_neg (zero_le_one.trans hR₁), ← one_div, le_div_iff₀ (by positivity)]
  have he : θ * (1 / (2 * θ)) = 1 / 2 := by field_simp
  change (R ^ θ) ^ (1 / (2 * θ)) * Real.exp (-c * R ^ θ) < 1 at hR
  rw [← Real.rpow_mul (zero_le_one.trans hR₁), he, neg_mul] at hR
  rw [mul_comm]
  exact hR.le

theorem bm_coarse_window {R W : ℝ} (hR : 4 ≤ R) (hW : R ^ 4 ≤ W) :
    let d := ⌈W / R ^ 4⌉
    ∃ (j : ℕ) (y : Fin j → ℤ) (r : {i : ℤ // |(i : ℝ)| ≤ R * W} → Fin j),
      0 < d ∧ (d : ℝ) ≤ 2 * W / R ^ 4 ∧ W / R ^ 4 ≤ d ∧
      0 < j ∧ (j : ℝ) ≤ R ^ 8 ∧ Function.Surjective r ∧
      (∀ l, |(y l : ℝ)| ≤ R * W + d) ∧ (∀ l, |(y l : ℝ)| + d ≤ R ^ 8 * W) ∧
      (∀ l l', l < l' → (d : ℝ) ≤ (y l' : ℝ) - y l) ∧
      (∀ i : {i : ℤ // |(i : ℝ)| ≤ R * W}, |((i : ℤ) : ℝ) - y (r i)| ≤ d) := by
  let d := ⌈W / R ^ 4⌉
  have hR₀ : 0 < R := by linarith
  have hW₀ : 0 < W := (pow_pos hR₀ _).trans_le hW
  have hbase : 1 ≤ W / R ^ 4 := (le_div_iff₀ (by positivity)).mpr (by simpa only [one_mul])
  have hd : W / R ^ 4 ≤ (d : ℝ) := Int.le_ceil _
  have hd₀ : 0 < d := by exact_mod_cast zero_lt_one.trans_le (hbase.trans hd)
  have hd₂ : (d : ℝ) ≤ 2 * W / R ^ 4 := by
    have hh := (Int.ceil_lt_add_one (W / R ^ 4)).le
    change (d : ℝ) ≤ W / R ^ 4 + 1 at hh
    rw [mul_div_assoc]
    linarith only [hh, hbase]
  obtain ⟨j, y, r, hj, hjc, hr, hy, hsep, hround⟩ :=
    bm_round_height_window (mul_nonneg hR₀.le hW₀.le) hd₀
  have hR₁ : 1 ≤ R := by linarith
  have hR4 : 1 ≤ R ^ 4 := one_le_pow₀ hR₁
  have hR5 : 2 ≤ R ^ 5 := (show (2 : ℝ) ≤ R by linarith).trans
    (by simpa only [pow_one] using pow_le_pow_right₀ hR₁ (by norm_num : 1 ≤ 5))
  have hR8 : R * R ^ 5 ≤ R ^ 8 := by
    rw [← pow_succ' R 5]
    exact pow_le_pow_right₀ hR₁ (by norm_num)
  have hR8' : R + 4 ≤ R ^ 8 := by
    have h : R + 4 ≤ 2 * R := by linarith only [hR]
    refine h.trans ((mul_le_mul_of_nonneg_right
      (le_trans (by norm_num : (2 : ℝ) ≤ 4) hR) hR₀.le).trans ?_)
    rw [← pow_two]
    exact pow_le_pow_right₀ hR₁ (by norm_num)
  refine ⟨j, y, r, hd₀, hd₂, hd, hj, ?_, hr, hy, ?_, hsep, hround⟩
  · have hb : 2 * (R * W) / (d : ℝ) ≤ 2 * R ^ 5 := by
      apply (div_le_iff₀ (by exact_mod_cast hd₀)).mpr
      calc
        _ = 2 * R ^ 5 * (W / R ^ 4) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hd (by positivity)
    have h' : (j : ℝ) ≤ R * R ^ 5 := by
      have h₄ := mul_le_mul_of_nonneg_right hR (pow_nonneg hR₀.le 5)
      linarith only [hjc, hb, h₄, hR5]
    exact h'.trans hR8
  · intro l
    have hdW : (d : ℝ) ≤ 2 * W := hd₂.trans (div_le_self (by positivity) hR4)
    calc
      _ ≤ (R + 4) * W := by linarith only [hy l, hdW, show (R + 4) * W = R * W + 4 * W by ring]
      _ ≤ _ := mul_le_mul_of_nonneg_right hR8' hW₀.le

theorem bm_rounding_rates {R W Q d j C v : ℝ} (hR : 4 ≤ R) (hQ : 0 < Q) (hW : W = Q ^ 2)
    (hd₀ : 0 ≤ d) (hd : d ≤ 2 * W / R ^ 4)
    (hj₀ : 0 ≤ j) (hj : j ≤ R ^ 8) (hC : 0 ≤ C) (hv₀ : 0 ≤ v) (hv : v ≤ 2 * C / W) :
    (2 * (R * W + d)) ^ (1 / 4 : ℝ) * d ^ (1 / 4 : ℝ) / Q ≤
      (8 : ℝ) ^ (1 / 4 : ℝ) * R ^ (-(1 / 2 : ℝ)) ∧
    j ^ (1 / 8 : ℝ) * (d * v) ^ (1 / 2 : ℝ) ≤ (4 * C) ^ (1 / 2 : ℝ) * R ^ (-(1 / 2 : ℝ)) := by
  have hR₀ : 0 < R := by linarith
  have hR₁ : 1 ≤ R := by linarith
  have hW₀ : 0 < W := by rw [hW]; positivity
  have h₁ : 2 * (R * W + d) ≤ 4 * (R * W) := by
    have hdW := hd.trans (div_le_self (by positivity) (one_le_pow₀ hR₁))
    have hRW := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ R by linarith) hW₀.le
    linarith only [hdW, hRW]
  have hpow (a : ℕ) (p : ℝ) : (R ^ a) ^ p = R ^ ((a : ℝ) * p) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR₀.le]
  constructor
  · rw [← Real.mul_rpow (by positivity) hd₀]
    have hb : 2 * (R * W + d) * d ≤ (8 * W ^ 2) / R ^ 3 := by
      calc
        _ ≤ (4 * (R * W)) * (2 * W / R ^ 4) :=
          mul_le_mul h₁ hd hd₀ (by positivity)
        _ = _ := by field_simp; norm_num
    apply (div_le_iff₀ hQ).mpr
    refine (Real.rpow_le_rpow (by positivity) hb (by norm_num)).trans ?_
    rw [Real.div_rpow (by positivity) (by positivity), Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 8)
      (sq_nonneg W), hW, ← pow_mul, hpow 3]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hQ.le]
    norm_num
    rw [div_eq_mul_inv, ← Real.rpow_neg hR₀.le, mul_right_comm _ Q]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hR₁ (by norm_num)) (by positivity)) hQ.le
  · have hJ := Real.rpow_le_rpow hj₀ hj (by norm_num : 0 ≤ (1 / 8 : ℝ))
    rw [hpow 8] at hJ
    norm_num at hJ
    have hb : d * v ≤ (4 * C) / R ^ 4 := by
      refine (mul_le_mul hd hv hv₀ (by positivity)).trans_eq ?_
      field_simp
      ring
    calc
      _ ≤ R * (((4 * C) / R ^ 4) ^ (1 / 2 : ℝ)) :=
        mul_le_mul hJ (Real.rpow_le_rpow (by positivity) hb (by norm_num)) (by positivity) hR₀.le
      _ = (4 * C) ^ (1 / 2 : ℝ) / R := by
        rw [Real.div_rpow (by positivity) (by positivity), hpow 4]
        norm_num
        field_simp
      _ ≤ _ := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one]
        gcongr
        norm_num

end FPPCurvature
