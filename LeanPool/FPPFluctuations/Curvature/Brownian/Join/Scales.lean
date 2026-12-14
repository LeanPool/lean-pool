/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Brownian.Defs.Response
import LeanPool.FPPFluctuations.Curvature.Profile.Cost.Radius
import LeanPool.FPPFluctuations.Lattice.Scale
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Int.Interval

/-! Scale comparisons for the strip containing all the layers. -/

public section

open Filter Set
open scoped Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

theorem join_layer_scales {ζ : ℝ} (hζ : 0 < ζ) (hζ' : ζ < 1 / 100)
    {k m : ℕ} (hk : 2 ≤ k) (hm : respLayers ζ k ≤ m) (hm' : m < 2 * respLayers ζ k) :
    let n := (k : ℝ) ^ 20
    let L := (k : ℝ) ^ 19
    1 ≤ m ∧ n ≤ (m : ℝ) * L ∧ (m : ℝ) * L ≤ 4 * n ^ (101 / 100 : ℝ) ∧
      (m : ℝ) * L ^ (1 / 64 : ℝ) ≤ 4 * n ^ (1 / 12 : ℝ) := by
  dsimp only
  let n := (k : ℝ) ^ 20
  let L := (k : ℝ) ^ 19
  change 1 ≤ m ∧ n ≤ (m : ℝ) * L ∧ (m : ℝ) * L ≤ 4 * n ^ (101 / 100 : ℝ) ∧
    (m : ℝ) * L ^ (1 / 64 : ℝ) ≤ 4 * n ^ (1 / 12 : ℝ)
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have hn : 1 ≤ n := one_le_pow₀ hk'
  have hn₀ : 0 < n := zero_lt_one.trans_le hn
  have hL : 0 < L := pow_pos (zero_lt_one.trans_le hk') _
  have hLn : L ≤ n := pow_le_pow_right₀ hk' (by norm_num)
  let a := n ^ (1 + ζ) / L
  have ha : 0 < a := by dsimp only [a]; positivity
  change ⌈a⌉₊ ≤ m at hm
  change m < 2 * ⌈a⌉₊ at hm'
  have hal : n ≤ n ^ (1 + ζ) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn
      (show 1 ≤ 1 + ζ by linarith)
  have ha₁ : 1 ≤ a := (le_div_iff₀ hL).mpr (by rw [one_mul]; exact hLn.trans hal)
  have hlo : n ^ (1 + ζ) ≤ (m : ℝ) * L :=
    (div_le_iff₀ hL).mp ((Nat.le_ceil a).trans (by exact_mod_cast hm))
  have hhi : (m : ℝ) ≤ 4 * a := by
    have hh : (m : ℝ) < 2 * (⌈a⌉₊ : ℝ) := by exact_mod_cast hm'
    linarith only [hh, Nat.ceil_lt_add_one ha.le, ha₁]
  have hwidth : (m : ℝ) * L ≤ 4 * n ^ (1 + ζ) := by
    simpa only [a, mul_assoc, div_mul_cancel₀ _ hL.ne'] using mul_le_mul_of_nonneg_right hhi hL.le
  refine ⟨(Nat.one_le_ceil_iff.mpr ha).trans hm, hal.trans hlo, ?_, ?_⟩
  · exact hwidth.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hn (by linarith only [hζ'])) (by norm_num))
  · have hLn' : L = n ^ (19 / 20 : ℝ) := by
      dsimp only [L, n]
      rw [← Real.rpow_natCast (k : ℝ) 20, ← Real.rpow_mul (by positivity)]
      norm_num
    calc
      _ ≤ (4 * a) * L ^ (1 / 64 : ℝ) := mul_le_mul_of_nonneg_right hhi (by positivity)
      _ = 4 * n ^ (1 + ζ - 19 / 20 + 19 / 1280) := by
        dsimp only [a]
        rw [hLn', ← Real.rpow_mul hn₀.le, ← Real.rpow_sub hn₀, mul_assoc, ← Real.rpow_add hn₀]
        congr 2
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hn (by linarith only [hζ'])) (by norm_num)

theorem join_scaleW_power_bound (μ : PtNorm 1) {C β : ℝ} (hC : 0 < C) (hβ : β < 1 / 2)
    (hQ : ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ N : ℝ, 1 ≤ N →
      scaleR μ N t ≤ C * N ^ β * scaleR μ 1 t) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℝ, ∀ N : ℝ, max 1 N₀ ≤ N →
      ∀ t : ℝ, |t| ≤ 5 / 4 → N ^ δ * scaleW μ N t ≤ (3 / 4) * N := by
  obtain ⟨D, hD, hD'⟩ := profileCost_scaleR_one_upper μ
  let δ := (1 - 2 * β) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hlim := (tendsto_rpow_neg_atTop hδ).const_mul ((C * D) ^ 2)
  rw [mul_zero] at hlim
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 3
    / 4)))
  refine ⟨δ, hδ, N₀, fun N hN t ht => ?_⟩
  have hN₁ := (le_max_left 1 N₀).trans hN
  have hNpos := zero_lt_one.trans_le hN₁
  have hQ' : scaleR μ N t ≤ (C * D) * N ^ β := by
    calc
      _ ≤ C * N ^ β * scaleR μ 1 t := hQ t ht N hN₁
      _ ≤ C * N ^ β * D := mul_le_mul_of_nonneg_left (hD' t ht) (by positivity)
      _ = _ := by ring
  have hR : 0 ≤ scaleR μ N t := (FPPLattice.Provider.scaleR_spec μ hNpos t).1.le
  calc
    _ ≤ N ^ δ * ((C * D) * N ^ β) ^ 2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hR hQ' _) (by positivity)
    _ = ((C * D) ^ 2 * N ^ (-δ)) * N := by
      rw [mul_pow, ← Real.rpow_natCast (N ^ β) 2, ← Real.rpow_mul hNpos.le]
      norm_num only [Nat.cast_ofNat]
      rw [show N ^ δ * ((C * D) ^ 2 * N ^ (β * (2 : ℝ))) =
        (C * D) ^ 2 * (N ^ δ * N ^ (β * (2 : ℝ))) by ring,
        ← Real.rpow_add hNpos, mul_assoc]
      congr 1
      calc
        N ^ (δ + β * 2) = N ^ (-δ + 1) := by
          congr 1
          dsimp [δ]
          ring
        _ = N ^ (-δ) * N := by rw [Real.rpow_add hNpos, Real.rpow_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hN₀ N ((le_max_right 1 _).trans hN)).le hNpos.le

end FPPCurvature
