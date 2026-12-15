/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Brownian.Loc.Defs
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Curvature.Brownian.Match.ProfileMean
import LeanPool.FPPFluctuations.Curvature.Brownian.Match.Telescope
import LeanPool.FPPFluctuations.Curvature.Natural.Swap.Finw08
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Matching the dual response to the averaged boundary-profile value (pl:3203–3216). -/

public section

open MeasureTheory CurvatureVariance FPPLattice
open scoped NNReal ENNReal

namespace FPPCurvature

private theorem match_avg_sub_le (M : ℕ) (hM : 0 < (M : ℝ)) (f g : ℕ → ℝ) (B : ℝ)
    (hB : ∀ m ∈ Finset.Ico M (2 * M), |f m - g m| ≤ B) :
    |(M : ℝ)⁻¹ * (∑ m ∈ Finset.Ico M (2 * M), f m) -
      (M : ℝ)⁻¹ * (∑ m ∈ Finset.Ico M (2 * M), g m)| ≤ B := by
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_inv, abs_of_pos hM]
  calc
    _ ≤ (M : ℝ)⁻¹ * ∑ m ∈ Finset.Ico M (2 * M), |f m - g m| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hM.le)
    _ ≤ (M : ℝ)⁻¹ * ∑ _ ∈ Finset.Ico M (2 * M), B :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hB) (inv_nonneg.mpr hM.le)
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico, show 2 * M - M = M by omega,
        ← mul_assoc, inv_mul_cancel₀ hM.ne', one_mul]

private theorem match_rounding_le {n Q c t x : ℝ} (hn : 1 ≤ n) (hc : 0 < c)
    (hQ : c * n ^ (1 / 4 : ℝ) ≤ Q) (hx : |x| ≤ 1) :
    |x * (n * t - (round (n * t) : ℤ)) / Q ^ 2| ≤ (1 / c ^ 2) * n ^ (-(1 / 8 : ℝ)) := by
  have hn' := zero_lt_one.trans_le hn
  have hcN := mul_pos hc (Real.rpow_pos_of_pos hn' (1 / 4 : ℝ))
  have hQ' := hcN.trans_le hQ
  rw [abs_div, abs_of_pos (pow_pos hQ' _), abs_mul]
  have hround := abs_sub_round (n * t)
  calc
    _ ≤ 1 / Q ^ 2 := div_le_div_of_nonneg_right
      ((mul_le_mul hx hround (abs_nonneg _) zero_le_one).trans (by norm_num)) (sq_nonneg _)
    _ ≤ 1 / (c * n ^ (1 / 4 : ℝ)) ^ 2 :=
      div_le_div_of_nonneg_left zero_le_one (pow_pos hcN _) (pow_le_pow_left₀ hcN.le hQ _)
    _ = (1 / c ^ 2) * n ^ (-(1 / 2 : ℝ)) := by
      rw [mul_pow, ← Real.rpow_natCast (n ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hn'.le]
      norm_num only [Nat.cast_ofNat]
      rw [Real.rpow_neg hn'.le]
      field_simp [hc.ne', (Real.rpow_pos_of_pos hn' (1 / 2 : ℝ)).ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn (by norm_num)) (by
      positivity)

/-- j:match (pl:3203–3218), with the truncation (|Y| le n) in place of (J_infty). -/
theorem dualProfileH_sub_jProfileAvg_of_useful (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ζ : ℝ) (hζ : 0 < ζ)
    (hζ' : ζ < 1 / 100) :
    ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 →
      |dualProfileH μ (k ^ 20) t x - jProfileAvg μ P ζ k t ((k : ℝ) ^ 20) x| ≤
        C * (((k : ℝ) ^ 20) ^ (-(ζ / 2)) + ((k : ℝ) ^ 20) ^ (-(1 / 8 : ℝ))) := by
  obtain ⟨Ce, hCe, ke, htel⟩ := match_exit_mean_telescope_of_useful F hU P hP μ hμ ζ hζ
  obtain ⟨Cp, hCp, kp, hwin⟩ := match_single_profile_window_of_useful F hU P hP μ hμ ζ hζ hζ'
  obtain ⟨c, hc, hscale⟩ := scaleR_growth F hU P hP μ hμ 1 le_rfl
  refine ⟨Ce + Cp + 1 / c ^ 2, by positivity, max 2 (max ke kp), fun k hk t ht x hx => ?_⟩
  have hk₂ := (le_max_left _ _).trans hk
  have hke := (le_max_left ke kp).trans ((le_max_right 2 _).trans hk)
  have hkp := (le_max_right ke kp).trans ((le_max_right 2 _).trans hk)
  let n := (k : ℝ)^20
  let L := k ^ 19
  let M := respLayers ζ k
  let q := respTilt μ k t x
  let p := deriv (slopeCost μ) t
  let Q := scaleR μ n t
  let h := round (n * t)
  let d := n * dualSlopeCost μ p - x * h / Q
  let e (s : ℕ) := ∫ ω, (corLinearExit 0 s q 0 ω).toReal ∂P
  let Y (m : ℕ) := e (k ^ 20 + m * L) - e (m * L)
  let A := (M : ℝ)⁻¹ * ∑ m ∈ Finset.Ico M (2 * M), Y m
  let J (m : ℕ) := jValue P P (costField μ (k ^ 20) t) (profileProcess μ k m t x) (scaleW μ n t) n x
  let H := dualProfileH μ (k ^ 20) t x
  let Javg := jProfileAvg μ P ζ k t n x
  let a := n ^ (-(ζ / 2))
  let b := n ^ (-(1 / 8 : ℝ))
  have hkR : 1 ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have hn : 1 ≤ n := one_le_pow₀ hkR
  have hkM := (match_respLayers_lower hζ (show 1 ≤ k by omega)).2
  have hM : 0 < (M : ℝ) := by
    change 0 < (respLayers ζ k : ℝ)
    exact_mod_cast (show 0 < respLayers ζ k by omega)
  have hQlow := (hscale t ht 1 n le_rfl hn).2.2
  have hQ : 0 < Q := (mul_pos hc (Real.rpow_pos_of_pos (zero_lt_one.trans_le hn) _)).trans_le hQlow
  have htel' : |A - n * dualSlopeCost μ q| ≤ Ce * a * Q := by
    simpa only [A, M, Y, L, e, q, n, Q, a, Nat.cast_pow] using htel k hke t ht x hx
  have hwin' (m : ℕ) (hm : m ∈ Finset.Ico M (2 * M)) : |J m - (d - Y m) / Q| ≤ Cp * b := by
    obtain ⟨hm₁, hm₂⟩ := Finset.mem_Ico.mp hm
    simpa only [J, d, Y, e, q, p, Q, n, h, L, b, Nat.cast_pow] using hwin k hkp t ht x hx m hm₁ hm₂
  have havg : (M : ℝ)⁻¹ * ∑ m ∈ Finset.Ico M (2 * M), (d - Y m) / Q = (d - A) / Q := by
    rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Nat.card_Ico,
      show 2 * M - M = M by omega, ← mul_div_assoc, mul_sub, ← mul_assoc, inv_mul_cancel₀ hM.ne',
        one_mul]
  have hJavg : |Javg - (d - A) / Q| ≤ Cp * b := by
    have hh := match_avg_sub_le M hM J (fun m => (d - Y m) / Q) (Cp * b) hwin'
    rw [havg] at hh
    exact hh
  have hround : |x * (n * t - h) / Q ^ 2| ≤ (1 / c ^ 2) * b := match_rounding_le hn hc hQlow hx
  have he : (d - A) / Q - H =
      (n * dualSlopeCost μ q - A) / Q + x * (n * t - h) / Q ^ 2 := by
    dsimp only [d, H, dualProfileH]
    rw [Nat.cast_pow]
    change (n * dualSlopeCost μ p - x * h / Q - A) / Q -
      n / Q * (dualSlopeCost μ p - dualSlopeCost μ q - t * x / Q) = _
    field_simp [hQ.ne']
    ring
  have hAH : |(d - A) / Q - H| ≤ Ce * a + (1 / c ^ 2) * b := by
    rw [he]
    refine (abs_add_le ..).trans (add_le_add ?_ hround)
    rw [abs_div, abs_of_pos hQ, abs_sub_comm, div_le_iff₀ hQ]
    exact htel'
  change |H - Javg| ≤ (Ce + Cp + 1 / c ^ 2) * (a + b)
  rw [abs_sub_comm, ← sub_add_sub_cancel Javg ((d - A) / Q) H]
  refine (abs_add_le ..).trans ((add_le_add hJavg hAH).trans ?_)
  have ha : 0 ≤ a := Real.rpow_nonneg (zero_le_one.trans hn) _
  have hb : 0 ≤ b := Real.rpow_nonneg (zero_le_one.trans hn) _
  nlinarith only [mul_nonneg hCe.le hb, mul_nonneg hCp.le ha,
    mul_nonneg (show 0 ≤ 1 / c ^ 2 from by positivity) ha]

end FPPCurvature
