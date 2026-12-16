/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.Floor.Ring

/-! Scale comparisons for the polylogarithmic pin window and the tilted shape advantage. -/

@[expose] public section

open Filter
open scoped Topology

namespace FPPLattice

/-- The window radius is a power of eight so that three dyadic subdivisions
give a geometric rate bounded by the inverse square of a power of two. -/
noncomputable def powEndpointDepth (n : ℕ) : ℕ :=
  3 * Nat.clog 8 ⌈Real.log n ^ (16 : ℕ)⌉₊

/-- Radius of the terminal window. -/
noncomputable def powEndpointRadius (n : ℕ) : ℕ := 2 ^ powEndpointDepth n

theorem pow_endpoint_radius_le_log {n : ℕ} (hnlog : 1 < Real.log n) :
    (powEndpointRadius n : ℝ) ≤ 16 * Real.log n ^ (16 : ℕ) := by
  let x := Real.log n ^ (16 : ℕ)
  let m := Nat.clog 8 ⌈x⌉₊
  have hx : 1 < x := one_lt_pow₀ hnlog (by decide)
  have hx' : 1 < ⌈x⌉₊ := by
    have hh := Nat.le_ceil x
    exact_mod_cast hx.trans_le hh
  have hm : 0 < m := Nat.clog_pos (by decide) hx'
  have hu : (8 : ℕ) ^ m < 8 * ⌈x⌉₊ := by
    have h := Nat.pow_pred_clog_lt_self 8 hx'
    have hm' : m = m.pred + 1 := (Nat.succ_pred_eq_of_pos hm).symm
    rw [hm', pow_succ]
    exact (Nat.mul_lt_mul_right (by decide : 0 < (8 : ℕ))).mpr h |>.trans_eq (Nat.mul_comm ..)
  have hrad : (powEndpointRadius n : ℝ) = (8 : ℝ) ^ m := by
    unfold powEndpointRadius powEndpointDepth
    rw [Nat.cast_pow, pow_mul]
    change ((2 : ℝ) ^ 3) ^ m = (8 : ℝ) ^ m
    norm_num
  have hu' : (8 : ℝ) ^ m < 8 * (⌈x⌉₊ : ℝ) := by exact_mod_cast hu
  change (powEndpointRadius n : ℝ) ≤ 16 * x
  rw [hrad]
  linarith only [hu', Nat.ceil_lt_add_one (zero_le_one.trans hx.le), hx]

theorem pow_endpoint_eventually_radius (c : ℝ) (hc : 0 < c) (K : ℝ) (hK : 0 < K) :
    ∀ᶠ n : ℕ in atTop, K * (powEndpointRadius n : ℝ) ≤ (n : ℝ) ^ c := by
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hl := (Real.tendsto_log_atTop.comp hn).eventually_gt_atTop 1
  have ho := ((isLittleO_log_rpow_rpow_atTop 16 hc).comp_tendsto hn).bound
    (show 0 < (16 * K)⁻¹ by positivity)
  filter_upwards [hl, ho] with n hnlog hsmall
  let x := Real.log n ^ (16 : ℕ)
  have hx : 1 < x := one_lt_pow₀ hnlog (by decide)
  have hrad' : (powEndpointRadius n : ℝ) ≤ 16 * x := pow_endpoint_radius_le_log hnlog
  have hxx : Real.log n ^ (16 : ℝ) = x := by
    simpa only [Nat.cast_ofNat] using (Real.rpow_natCast (Real.log n) 16)
  have hsmall' : x ≤ (16 * K)⁻¹ * (n : ℝ) ^ c := by
    simp only [Function.comp_apply, Real.norm_eq_abs, hxx,
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) c),
      abs_of_pos (zero_lt_one.trans hx)] at hsmall
    exact hsmall
  have hh := mul_le_mul_of_nonneg_left hsmall' (show 0 ≤ 16 * K by positivity)
  rw [← mul_assoc, mul_inv_cancel₀ (by positivity : 16 * K ≠ 0), one_mul] at hh
  linarith only [mul_le_mul_of_nonneg_left hrad' hK.le, hh]

theorem pow_endpoint_dyadic_decay {n : ℕ} (hlog : 1 ≤ Real.log n) :
    (5 / 8 : ℝ) ^ powEndpointDepth n ≤ (Real.log n) ^ (-32 / 3 : ℝ) := by
  let x := Real.log n ^ (16 : ℕ)
  let m := Nat.clog 8 ⌈x⌉₊
  have hlog₀ : 0 < Real.log n := zero_lt_one.trans_le hlog
  have hlo : x ≤ (8 : ℝ) ^ m :=
    (Nat.le_ceil x).trans (by exact_mod_cast Nat.le_pow_clog (by decide : 1 < (8 : ℕ)) ⌈x⌉₊)
  calc
    _ ≤ (1 / 4 : ℝ) ^ m := by
      unfold powEndpointDepth
      rw [pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ = ((8 : ℝ) ^ m) ^ (-2 / 3 : ℝ) := by
      rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 8), mul_comm,
        Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 8)]
      have hbase : (8 : ℝ) ^ (-2 / 3 : ℝ) = 1 / 4 := by
        rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num,
          ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num [show (3 : ℝ) * (-2 / 3) = -2 by norm_num, Real.rpow_neg (by norm_num : (0 : ℝ) ≤
        2)]
      rw [hbase]
    _ ≤ x ^ (-2 / 3 : ℝ) := Real.rpow_le_rpow_of_nonpos (by dsimp [x]; positivity) hlo (by norm_num)
    _ = _ := by
      dsimp [x]
      rw [← Real.rpow_natCast_mul hlog₀.le]
      norm_num

theorem pow_endpoint_eventually_advantage {c K : ℝ} (hc : 0 < c) (hK : 0 < K) :
    ∀ᶠ n : ℕ in atTop, ∀ lam : ℝ, (Real.log n) ^ (-4 : ℝ) ≤ lam →
      K * (n : ℝ) ^ (4 / 5 : ℝ) < n * c * lam ^ (5 : ℕ) / 4 := by
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlog := (Real.tendsto_log_atTop.comp hn).eventually_ge_atTop 1
  have ho := ((isLittleO_log_rpow_rpow_atTop 20 (by norm_num : (0 : ℝ) < 1 / 5)).comp_tendsto
    hn).bound (show 0 < c / (8 * K) by positivity)
  filter_upwards [eventually_ge_atTop (1 : ℕ), hlog, ho] with n hn₁ hlog hsmall
  intro lam hlam
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlog₀ : 0 < Real.log n := zero_lt_one.trans_le hlog
  have hsmall' : (Real.log n) ^ (20 : ℝ) ≤ c / (8 * K) * (n : ℝ) ^ (1 / 5 : ℝ) := by
    simpa only [Function.comp_apply, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hlog₀.le 20),
      abs_of_nonneg (Real.rpow_nonneg hn₀.le (1 / 5 : ℝ))] using hsmall
  have hp := pow_le_pow_left₀ (Real.rpow_nonneg hlog₀.le _) hlam 5
  rw [← Real.rpow_mul_natCast hlog₀.le, show (-4 : ℝ) * (5 : ℕ) = -20 by norm_num,
    Real.rpow_neg hlog₀.le] at hp
  have hg : K * (Real.log n) ^ (20 : ℝ) ≤ c / 8 * (n : ℝ) ^ (1 / 5 : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hsmall' hK.le
    have he : K * (c / (8 * K) * (n : ℝ) ^ (1 / 5 : ℝ)) =
        c / 8 * (n : ℝ) ^ (1 / 5 : ℝ) := by field_simp
    rwa [he] at h
  have hg' := (le_div_iff₀ (Real.rpow_pos_of_pos hlog₀ (20 : ℝ))).mpr hg
  rw [div_eq_mul_inv] at hg'
  have hg'' := hg'.trans (mul_le_mul_of_nonneg_left hp
    (mul_nonneg (by positivity) (Real.rpow_nonneg hn₀.le (1 / 5 : ℝ))))
  have he : (n : ℝ) ^ (4 / 5 : ℝ) * (n : ℝ) ^ (1 / 5 : ℝ) = n := by
    rw [← Real.rpow_add hn₀]
    norm_num
  have hl : 0 < lam := (Real.rpow_pos_of_pos hlog₀ _).trans_le hlam
  have hh := mul_le_mul_of_nonneg_right hg'' (Real.rpow_nonneg hn₀.le (4 / 5 : ℝ))
  have hrw : c / 8 * (n : ℝ) ^ (1 / 5 : ℝ) * lam ^ (5 : ℕ) * (n : ℝ) ^ (4 / 5 : ℝ) =
      c / 8 * n * lam ^ (5 : ℕ) := by
    rw [show c / 8 * (n : ℝ) ^ (1 / 5 : ℝ) * lam ^ (5 : ℕ) * (n : ℝ) ^ (4 / 5 : ℝ) =
      c / 8 * ((n : ℝ) ^ (4 / 5 : ℝ) * (n : ℝ) ^ (1 / 5 : ℝ)) * lam ^ (5 : ℕ) by ring, he]
  rw [hrw] at hh
  linarith only [hh, show 0 < c / 8 * (n : ℝ) * lam ^ (5 : ℕ) by positivity]

end FPPLattice
