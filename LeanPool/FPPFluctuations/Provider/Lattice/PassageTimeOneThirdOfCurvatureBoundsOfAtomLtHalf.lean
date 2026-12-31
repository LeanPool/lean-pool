/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.PassageTime
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Space.Point
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.MinWeight
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.SlopeCost
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.Vtx
public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Moments.Variance
import LeanPool.FPPFluctuations.Frozen.Lattice.MeasureAbsPassageTimeSubGtLeOfBoundsOfAtomLtHalf
import LeanPool.FPPFluctuations.Lattice.Curv
import LeanPool.FPPFluctuations.Lattice.IntMainFinalFin
import LeanPool.FPPFluctuations.Lattice.IntPowerCorollary
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Quadratic curvature gives the one-third fluctuation scale and stretched-exponential tails. -/

public section

namespace FPPLattice.Provider

open CurvatureVariance MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

theorem passageTime_oneThird_of_curvatureBounds_of_atom_lt_half (F : Measure ℝ≥0)
    [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (t₀ : ℝ) (ht₀ : |t₀| ≤ 1)
    (κ K b₀ r : ℝ) (hκ : 0 < κ) (hr : 0 < r)
    (hG : ∀ v : ℝ, |v| ≤ r →
      κ * v ^ 2 ≤ slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ∧
        slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ≤ K * v ^ 2) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ n₀ : ℕ,
      (∀ n : ℕ, n₀ ≤ n →
        ENNReal.ofReal ((c * (n : ℝ) ^ ((1 : ℝ) / 3)) ^ 2) ≤
            evariance (fun ω => (passageTime ω 0 (vtx n (round ((n : ℝ) * t₀))) : ℝ)) P ∧
          evariance (fun ω => (passageTime ω 0 (vtx n (round ((n : ℝ) * t₀))) : ℝ)) P ≤
            ENNReal.ofReal ((C * (n : ℝ) ^ ((1 : ℝ) / 3)) ^ 2)) ∧
      ∀ n : ℕ, 1 ≤ n → ∀ u : ℝ, 1 ≤ u →
        P {ω | u * (n : ℝ) ^ ((1 : ℝ) / 3) <
            |(passageTime ω 0 (vtx n (round ((n : ℝ) * t₀))) : ℝ) -
              μ.val (point (vtx n (round ((n : ℝ) * t₀))))|} ≤
          ENNReal.ofReal
            (C * Real.exp (-(c * min (u ^ ((3 : ℝ) / 2)) (u * (n : ℝ) ^ ((1 : ℝ) / 3))))) := by
  have hK : 0 < K := by
    have hr₂ := sq_pos_of_pos hr
    have hh := hG r (by simpa only [abs_of_pos hr] using le_rfl)
    exact hκ.trans_le (le_of_not_gt fun h => (not_lt_of_ge (hh.1.trans hh.2))
      (mul_lt_mul_of_pos_right h hr₂))
  have hsecond : ∀ v : ℝ, 0 < v → v ≤ r →
      κ * v ^ (2 : ℝ) ≤ secondDiff μ t₀ v ∧ secondDiff μ t₀ v ≤ K * v ^ (2 : ℝ) := by
    simpa only [Real.rpow_ofNat] using secondDiff_bounds_of_curvatureBounds μ t₀ κ K b₀ r hG
  obtain ⟨cV, CV, hcV, hCV, N, hV⟩ :=
    int_evariance_passageTime_asymp_of_secondDiff_of_intrinsic_main F hexp hatom P hP μ hμ
      (int_passageTime_scaleR_bounds_of_atom_lt_half F hexp hatom P hP μ hμ)
      2 κ K r (by norm_num) hκ hK hr
  have hV' := hV t₀ ht₀ hsecond
  norm_num at hV'
  have hG₁ : ∀ v : ℝ, |v| ≤ r →
      κ * v ^ 2 ≤ slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ∧
        slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ≤ K * |v| ^ (1 + (1 : ℝ)) := by
    intro v hv
    have h := hG v hv
    rw [show (1 + 1 : ℝ) = 2 by norm_num]
    simpa only [Real.rpow_ofNat, sq_abs] using h
  obtain ⟨cT, CT, hcT, hCT, htail⟩ :=
    FPPLattice.measure_abs_passageTime_sub_gt_le_of_bounds_of_atom_lt_half F hexp hatom P hP μ hμ
      t₀ ht₀ κ K b₀ 1 r hκ hK (by norm_num) le_rfl hr hG₁
  let θ := (1 / 2 : ℝ) ^ ((3 : ℝ) / 2)
  have hθ : 0 < θ := Real.rpow_pos_of_pos (by norm_num) _
  have hθhalf : θ ≤ 1 / 2 := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_ge (x := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
        (show (1 : ℝ) ≤ 3 / 2 by norm_num))
  let U := max 2 (CT / 2)
  let c := min cV (cT * θ)
  have hc : 0 < c := lt_min hcV (mul_pos hcT hθ)
  let C := max CV (max CT (Real.exp (c * U ^ ((3 : ℝ) / 2))))
  have hC : 0 < C := hCV.trans_le (le_max_left ..)
  refine ⟨c, C, hc, hC, N, ?_, ?_⟩
  · intro n hn
    obtain ⟨hl, hu⟩ := hV' n hn
    have hq := Real.rpow_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) ((1 : ℝ) / 3)
    refine ⟨?_, ?_⟩
    · exact (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (mul_nonneg hc.le hq)
        (mul_le_mul_of_nonneg_right (min_le_left ..) hq) 2)).trans hl
    · exact hu.trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (mul_nonneg hCV.le hq)
        (mul_le_mul_of_nonneg_right (le_max_left ..) hq) 2))
  · intro n hn u hu
    let y := round ((n : ℝ) * t₀)
    let q := (n : ℝ) ^ ((1 : ℝ) / 3)
    let E := min (u ^ ((3 : ℝ) / 2)) (u * q)
    have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
    have hnpos : 0 < (n : ℝ) := zero_lt_one.trans_le hn'
    have hq : 1 ≤ q := Real.one_le_rpow hn' (by norm_num)
    have hu₀ := zero_lt_one.trans_le hu
    have hE : 0 ≤ E := le_min (Real.rpow_nonneg hu₀.le _) (by positivity)
    rw [norm_point_vtx_eq_mul_slopeCost μ n hn y]
    change P {ω | u * q < |(passageTime ω 0 (vtx n y) : ℝ) -
        n * slopeCost μ ((y : ℝ) / n)|} ≤ ENNReal.ofReal (C * Real.exp (-(c * E)))
    by_cases hlarge : U ≤ u
    · have hround : |(y : ℝ) - n * t₀| ≤ 1 / 2 := by
        simpa only [y, abs_sub_comm] using abs_sub_round ((n : ℝ) * t₀)
      have hy : |(y : ℝ)| ≤ 2 * n := by
        have htriangle := abs_add_le ((y : ℝ) - n * t₀) ((n : ℝ) * t₀)
        rw [sub_add_cancel, abs_mul, abs_of_pos hnpos] at htriangle
        have hprod := mul_le_mul_of_nonneg_left ht₀ hnpos.le
        linarith only [htriangle, hprod, hround, hn']
      have hdist : |(y : ℝ) / n - t₀| ≤ (1 / 2) / n := by
        rw [show (y : ℝ) / n - t₀ = ((y : ℝ) - n * t₀) / n by field_simp [hnpos.ne'],
          abs_div, abs_of_pos hnpos]
        exact div_le_div_of_nonneg_right hround hnpos.le
      have hdist₂ : (n : ℝ) * ((y : ℝ) / n - t₀) ^ 2 ≤ 1 / 4 := calc
        _ = (n : ℝ) * |(y : ℝ) / n - t₀| ^ 2 := by rw [sq_abs]
        _ ≤ (n : ℝ) * ((1 / 2) / n) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hdist 2) hnpos.le
        _ = (1 / 4) / n := by field_simp [hnpos.ne']; ring
        _ ≤ 1 / 4 := div_le_self (by norm_num) hn'
      have hhalf : 1 ≤ u / 2 := by linarith only [(le_max_left 2 (CT / 2)).trans hlarge]
      have hCTu : CT / 2 ≤ u := (le_max_right ..).trans hlarge
      have hthreshold : CT * n * ((y : ℝ) / n - t₀) ^ 2 + (u / 2) * q ≤ u * q := by
        have hcharge := mul_le_mul_of_nonneg_left hdist₂ hCT.le
        have huq := mul_le_mul_of_nonneg_left hq (show 0 ≤ u / 2 by positivity)
        rw [mul_assoc]
        linarith only [hcharge, huq, hCTu]
      have hmin : θ * E ≤ min ((u / 2) ^ ((3 : ℝ) / 2)) ((u / 2) * q) := by
        refine le_min ?_ ?_
        · calc
            θ * E ≤ θ * u ^ ((3 : ℝ) / 2) := mul_le_mul_of_nonneg_left (min_le_left ..) hθ.le
            _ = (u / 2) ^ ((3 : ℝ) / 2) := by
              rw [← Real.mul_rpow (by norm_num : 0 ≤ (1 / 2 : ℝ)) hu₀.le]
              congr 1
              ring
        · calc
            θ * E ≤ θ * (u * q) := mul_le_mul_of_nonneg_left (min_le_right ..) hθ.le
            _ ≤ (1 / 2) * (u * q) := mul_le_mul_of_nonneg_right hθhalf (by positivity)
            _ = (u / 2) * q := by ring
      have hrate : c * E ≤ cT * min ((u / 2) ^ ((3 : ℝ) / 2)) ((u / 2) * q) :=
        (mul_le_mul_of_nonneg_right (min_le_right ..) hE).trans
          (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hmin hcT.le)
      exact ((measure_mono (fun _ hw => hthreshold.trans_lt hw)).trans
        (htail n hn y hy (u / 2) hhalf)).trans (ENNReal.ofReal_le_ofReal
          (mul_le_mul ((le_max_left CT _).trans (le_max_right CV _))
            (Real.exp_le_exp.mpr (neg_le_neg hrate)) (Real.exp_pos _).le hC.le))
    · have hE' : E ≤ U ^ ((3 : ℝ) / 2) :=
        (min_le_left ..).trans (Real.rpow_le_rpow hu₀.le (le_of_not_ge hlarge) (by norm_num))
      have htriv : 1 ≤ C * Real.exp (-(c * E)) := calc
        1 = Real.exp (c * E) * Real.exp (-(c * E)) := by rw [← Real.exp_add, add_neg_cancel,
          Real.exp_zero]
        _ ≤ C * Real.exp (-(c * E)) :=
          mul_le_mul_of_nonneg_right
            ((Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hE' hc.le)).trans
              ((le_max_right CT _).trans (le_max_right CV _))) (Real.exp_pos _).le
      refine (prob_le_one (μ := P)).trans ?_
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal htriv

end FPPLattice.Provider
