/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Brownian.Loc.Defs
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.ReducedCost
import LeanPool.FPPFluctuations.Curvature.Profile.Compact.Geometry
import LeanPool.FPPFluctuations.Lattice.Strip.Fields
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import Mathlib.Algebra.Order.Round
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Coordinate conversion and the reference cost for the joining strip. -/

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace FPPCurvature

open CurvatureVariance FPPLattice

theorem loc_measurable_costField (μ : PtNorm 1) (n : ℕ) (t : ℝ) (i : ℤ) :
    Measurable fun ω => costField μ n t ω i :=
  (((measurable_stripTime _ _ _ _).ennreal_toReal.sub_const _).sub_const _).div_const _

theorem loc_costField_tangent (μ : PtNorm 1) (n : ℕ) (t : ℝ) (ω : Config 1) (i : ℤ)
    (hd : dualSlopeCost μ (deriv (slopeCost μ) t) =
      slopeCost μ t - deriv (slopeCost μ) t * t) :
    let v := vtx n (round ((n : ℝ) * t) + i)
    costField μ n t ω i = ((stripTime 0 n ω (vtx 0 0) v).toReal -
      tangentLine μ t (deriv (slopeCost μ) t) (v - vtx 0 0)) / scaleR μ n t := by
  dsimp only
  rw [costField, hd, compact_tangentLine_apply]
  change ((stripTime 0 n ω (vtx 0 0) _).toReal - _ - _) / _ =
    ((stripTime 0 n ω (vtx 0 0) _).toReal -
      (slopeCost μ t * ((↑(n : ℤ) : ℝ) - ↑(0 : ℤ)) +
        deriv (slopeCost μ) t * ((↑(round ((n : ℝ) * t) + i : ℤ) - ↑(0 : ℤ)) -
          t * ((↑(n : ℤ) : ℝ) - ↑(0 : ℤ))))) / _
  push_cast
  ring

theorem loc_lineOffset_round (n : ℕ) (t : ℝ) (i : ℤ) :
    lineOffset t 0 (vtx n (round ((n : ℝ) * t) + i) - vtx 0 0) =
      (i : ℝ) + ((round ((n : ℝ) * t) : ℤ) - (n : ℝ) * t) := by
  change (↑(round ((n : ℝ) * t) + i - 0 : ℤ) : ℝ) - 0 -
    t * ↑((n : ℤ) - 0) = _
  push_cast
  ring

theorem loc_round_error (n : ℕ) (t : ℝ) :
    |((round ((n : ℝ) * t) : ℤ) : ℝ) - (n : ℝ) * t| ≤ 1 := by
  rw [abs_sub_comm]
  exact (abs_sub_round _).trans (by norm_num)

theorem loc_strip_dominates (n : ℕ) (hn : 2 ≤ n) (ω : Config 1) (j : ℤ) :
    (passageTime ω (vtx 0 0) (vtx n j) : ℝ) ≤
      (stripTime 0 n ω (vtx 0 0) (vtx n j)).toReal := by
  have hn' : 0 + 2 ≤ (n : ℤ) := by exact_mod_cast hn
  have hn₀ : (0 : ℤ) ≤ n := by exact_mod_cast Nat.zero_le n
  have h₀ : InStrip 0 n (vtx 0 0) := ⟨le_rfl, hn₀⟩
  have h₁ : InStrip 0 n (vtx n j) := ⟨hn₀, le_rfl⟩
  exact (ENNReal.toReal_le_toReal ENNReal.coe_ne_top (stripTime_lt_top hn' ω h₀ h₁).ne).2
    (passageTime_le_stripTime _ _ _ _ _)

theorem loc_penalty_le {C L : ℝ} (hC : 0 < C) (hL : 0 < L)
    {a y Z H : ℝ} (ha : 1 ≤ a) (hy : 0 ≤ y) (hZ₀ : 0 ≤ Z)
    (hZ : Z ≤ a ^ (1 / (C + 1))) (hH₀ : 1 ≤ H) (hH : H ≤ L * (a + y + 2)) :
    C * (Z + Real.log H) ^ C ≤
      C * (1 + L ^ (1 / (C + 1)) / (1 / (C + 1))) ^ C * (a + y + 2) := by
  let δ : ℝ := 1 / (C + 1)
  let T := a + y + 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hT : 1 ≤ T := by dsimp [T]; linarith
  have hHpos := zero_lt_one.trans_le hH₀
  have hlog : Real.log H ≤ (L ^ δ / δ) * T ^ δ := by
    have hh := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hHpos δ)
    rw [Real.log_rpow hHpos] at hh
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hδ).2
    rw [mul_comm (Real.log H)]
    have hp := Real.rpow_le_rpow hHpos.le hH hδ.le
    rw [Real.mul_rpow hL.le (zero_le_one.trans hT)] at hp
    linarith
  have hsum : Z + Real.log H ≤ (1 + L ^ δ / δ) * T ^ δ := by
    have hz := hZ.trans (Real.rpow_le_rpow (by linarith : 0 ≤ a)
      (show a ≤ T by dsimp [T]; linarith) hδ.le)
    linarith only [hz, hlog, show (1 + L ^ δ / δ) * T ^ δ =
      T ^ δ + (L ^ δ / δ) * T ^ δ by ring]
  have hsum₀ := add_nonneg hZ₀ (Real.log_nonneg hH₀)
  have he : δ * C ≤ 1 := by
    dsimp [δ]
    rw [one_div_mul_eq_div]
    exact (div_le_one (by positivity)).2 (by linarith)
  change _ ≤ C * (1 + L ^ δ / δ) ^ C * T
  calc
    _ ≤ C * (((1 + L ^ δ / δ) * T ^ δ) ^ C) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hsum₀ hsum hC.le) hC.le
    _ = C * (1 + L ^ δ / δ) ^ C * T ^ (δ * C) := by
      rw [Real.mul_rpow (by positivity : 0 ≤ 1 + L ^ δ / δ)
        (Real.rpow_nonneg (zero_le_one.trans hT) _), ← Real.rpow_mul (zero_le_one.trans hT)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((Real.rpow_le_rpow_of_exponent_le hT he).trans_eq (Real.rpow_one T)) (by positivity)

end FPPCurvature
