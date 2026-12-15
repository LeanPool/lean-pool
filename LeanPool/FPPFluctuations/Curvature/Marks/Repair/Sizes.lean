/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Brownian.Defs.Response
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Scale comparisons and finite index bounds for the repair events. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

theorem repair_respLayers_le {k : ℕ} (hk : 1 ≤ k) {ζ : ℝ} (hζ : ζ ≤ 1 / 100) :
    respLayers ζ k ≤ k ^ 20 := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < k := zero_lt_one.trans_le hkR
  unfold respLayers
  apply Nat.ceil_le.mpr
  rw [Nat.cast_pow, ← Real.rpow_natCast (k : ℝ) 20, ← Real.rpow_mul hkpos.le,
    ← Real.rpow_natCast (k : ℝ) 19, ← Real.rpow_sub hkpos]
  apply Real.rpow_le_rpow_of_exponent_le hkR
  norm_num
  linarith

theorem repair_one_le_respLayers {k : ℕ} (hk : 1 ≤ k) (ζ : ℝ) : 1 ≤ respLayers ζ k := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hpos : 0 < ((k : ℝ) ^ 20) ^ (1 + ζ) / (k : ℝ) ^ 19 := by positivity
  have hc := Nat.le_ceil (((k : ℝ) ^ 20) ^ (1 + ζ) / (k : ℝ) ^ 19)
  have hc' : (0 : ℝ) < respLayers ζ k := hpos.trans_le hc
  exact Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast hc'.ne')

theorem repair_layer_scaleU_le {μ : PtNorm 1} {t r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hRs : 0 ≤ scaleR μ s t)
    (hscale : scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t) :
    scaleU μ s t * r ≤ scaleW μ r t := by
  have h := pow_le_pow_left₀ hRs hscale 2
  rw [mul_pow, Real.sq_sqrt (div_nonneg hs.le hr.le)] at h
  unfold scaleU scaleW
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hs).mpr
  rw [mul_comm _ s]
  apply (le_div_iff₀ hr).mp
  convert h using 1
  ring

theorem repair_scaleW_upper_linear {μ : PtNorm 1} {t s K : ℝ} (hs : 0 ≤ s)
    (hRs : 0 ≤ scaleR μ s t)
    (hscale : scaleR μ s t ≤ Real.sqrt s * K) :
    scaleW μ s t ≤ K ^ 2 * s := by
  have h := pow_le_pow_left₀ hRs hscale 2
  unfold scaleW
  rwa [mul_pow, Real.sq_sqrt hs, mul_comm] at h

theorem repair_respShift_le (μ : PtNorm 1) (k : ℕ) (t : ℝ) :
    (respShift μ k t : ℝ) ≤ scaleW μ ((k : ℝ) ^ 19) t :=
  Nat.floor_le (sq_nonneg _)

theorem repair_width_comparison {μ : PtNorm 1} {t tq L : ℝ} {a B C W : ℝ}
    (hW : 0 ≤ W) (hC : 0 ≤ C) (hA : 1 ≤ a)
    (htilt : |tq - t| * L ≤ C * W)
    (hprimed : scaleW μ L tq ≤ C ^ 2 * W)
    (hB : 0 ≤ B) :
    B * a * scaleW μ L tq + |tq - t| * L + W ≤ (B * C ^ 2 + C + 1) * a * W := by
  calc
    _ ≤ B * a * (C ^ 2 * W) + C * W + W :=
      add_le_add_left (add_le_add (mul_le_mul_of_nonneg_left hprimed
        (mul_nonneg hB (zero_le_one.trans hA))) htilt) _
    _ ≤ B * a * (C ^ 2 * W) + C * (a * W) + a * W := by
      have hh := le_mul_of_one_le_left hW hA
      gcongr
    _ = _ := by ring

end FPPCurvature
