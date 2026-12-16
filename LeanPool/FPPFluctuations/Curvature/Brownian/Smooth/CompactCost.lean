/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Brownian.Loc.Defs
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.ReducedCost
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
import LeanPool.FPPFluctuations.Curvature.Brownian.Loc.Crossing
import LeanPool.FPPFluctuations.Curvature.Brownian.Loc.Tails
import LeanPool.FPPFluctuations.Curvature.Lower.Angle.Finw08
import LeanPool.FPPFluctuations.Curvature.Profile.Compact.Finw08
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import LeanPool.FPPFluctuations.Lattice.PowPinMonge
import LeanPool.FPPFluctuations.Curvature.Natural.Swap.Finw08
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model

/-! Compact-window cost moments at the two sites used to force opposite maximizers. -/

public section

namespace FPPCurvature

open MeasureTheory CurvatureVariance FPPLattice
open scoped NNReal ENNReal

theorem smooth_integrable_costField (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) {n : ℕ} (hn : 2 ≤ n) (t : ℝ) (i : ℤ) :
    Integrable (fun ω => costField μ n t ω i) P := by
  obtain ⟨b, hb, hF⟩ := hU.exp_moment
  have hi := pow_integrable_stripTime_toReal F (CurvatureVariance.Infra.FPP.integrable_coe_of_exp
    hb hF)
    P hP hn 0 (round ((n : ℝ) * t) + i)
  exact ((hi.sub (integrable_const _)).sub (integrable_const _)).div_const _

theorem smooth_costField_compact_moment (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (n : ℕ), 2 ≤ n → ∀ t : ℝ, |t| ≤ 1 →
      1 ≤ scaleW μ n t → ∀ i : ℤ, |(i : ℝ)| ≤ scaleW μ n t →
        Integrable (fun ω => |costField μ n t ω i|) P ∧
        ∫ ω, |costField μ n t ω i| ∂P ≤ B := by
  obtain ⟨c, C, θ, hc, hC, hθ, hcompact⟩ := profile_compact_of_useful F hU P hP μ hμ 2
  obtain ⟨κ, hκ, htilt⟩ := exists_abs_deriv_slopeCost_le_of_useful F hU P hP μ hμ 1
  obtain ⟨M, hM, hmom⟩ := loc_moment_of_tail (r := 1) hc hθ zero_lt_one
  obtain ⟨d, hd₀, hgrowth⟩ := scaleR_growth F hU P hP μ hμ 1 le_rfl
  let A := max C (Real.exp c)
  have hA : 0 < A := hC.trans_le (le_max_left _ _)
  refine ⟨A * M + 1, by positivity, ?_⟩
  intro n hn t ht hW i hi
  let W := scaleW μ n t
  let o := vtx 0 0
  let y := vtx n (round ((n : ℝ) * t) + i)
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hQ : 0 < scaleR μ n t := (show 0 < d * (n : ℝ) ^ (1 / 4 : ℝ) by positivity).trans_le
    (hgrowth t ht 1 n le_rfl hn₁).2.2
  obtain ⟨t', ht', _, hd, _⟩ :=
    dualSlopeCost_hasDerivAt_of_useful F hU P hP μ hμ (deriv (slopeCost μ) t)
      ((htilt t ht).trans_lt (sub_lt_self _ hκ))
  rw [← (ht' t).mp rfl] at hd
  have ho : lineOffset t 0 o = 0 := by
    change (↑(0 : ℤ) : ℝ) - 0 - t * ↑(0 : ℤ) = 0
    simp
  have hy : |lineOffset t 0 y| ≤ 2 * W := by
    have he := loc_lineOffset_round n t i
    change lineOffset t 0 (y - o) = _ at he
    rw [← lineOffset_sub t 0, ho, sub_zero] at he
    rw [he]
    exact (abs_add_le ..).trans (by linarith only [hi, hW, loc_round_error n t])
  have htbound (u : ℝ) (hu : 1 ≤ u) :
      P {ω | u < |costField μ n t ω i|} ≤ ENNReal.ofReal (C * Real.exp (-(c * u ^ θ))) := by
    refine (measure_mono ?_).trans (hcompact t (ht.trans (by norm_num)) n hn 0 0 u hu)
    intro ω hω
    refine ⟨o, y, rfl, by change (n : ℤ) = 0 + n; simp, ?_, hy, ?_⟩
    · rw [ho, abs_zero]
      exact mul_nonneg (by norm_num) (zero_le_one.trans hW)
    · change u < |costField μ n t ω i| at hω
      rw [loc_costField_tangent μ n t ω i hd, abs_div, abs_of_pos hQ, lt_div_iff₀ hQ] at hω
      exact hω.trans_le (le_add_of_nonneg_right (abs_nonneg _))
  have htail (u : ℝ) (hu : 0 ≤ u) :
      P {ω | u < |costField μ n t ω i|} ≤ ENNReal.ofReal (A * Real.exp (-(c * u ^ θ))) := by
    by_cases h : 1 ≤ u
    · exact (htbound u h).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (le_max_left _ _) (Real.exp_nonneg _)))
    · have hpow : u ^ θ ≤ 1 := by
        simpa only [Real.one_rpow] using Real.rpow_le_rpow hu (le_of_not_ge h) hθ.le
      have hexp : 1 ≤ A * Real.exp (-(c * u ^ θ)) := calc
        1 = Real.exp c * Real.exp (-c) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        _ ≤ _ := mul_le_mul (le_max_right _ _)
          (Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left hpow hc.le]))
          (Real.exp_nonneg _) hA.le
      refine prob_le_one.trans ?_
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hexp
  obtain ⟨hI, hE⟩ := hmom P (fun ω => costField μ n t ω i)
    (loc_measurable_costField μ n t i) A hA.le htail
  simp only [Real.rpow_one] at hI hE
  exact ⟨hI, hE.trans (le_add_of_nonneg_right zero_le_one)⟩

end FPPCurvature
