/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.IsC1HolderOnCircle
public import LeanPool.FPPFluctuations.Lattice.PowDeduce
public import LeanPool.FPPFluctuations.Lattice.ScScale.Defs
import LeanPool.FPPFluctuations.Curvature.Upper.Scales.Reciprocal
import LeanPool.FPPFluctuations.Lattice.IntPowerScale
import LeanPool.FPPFluctuations.Lattice.ScScale.Envelope
import LeanPool.FPPFluctuations.Lattice.ScScale.Testing
import LeanPool.FPPFluctuations.Lattice.Symm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Power bounds for the fluctuation scale and its envelope on bounded slopes (pl:1640–1645). -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open CurvatureVariance FPPLattice

/-- The rough scale comparison from smoothness and the power bound on the tangent remainder. -/
theorem scaleR_envelopeB_rough_of_useful_of_inputs
    (h_secondDiff_le_rpow_and_isC1HolderOnCircle : ∀ (F : Measure ℝ≥0)
      [IsProbabilityMeasure F] (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
      (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ε : ℝ) (_hε : 0 < ε)
      (_hε' : ε < 1 / 2),
        (∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ u : ℝ, 0 < u → u ≤ 1 →
          secondDiff μ t u ≤ C * u ^ ((3 : ℝ) / 2 - ε)) ∧
        IsC1HolderOnCircle μ (1 / 2 - ε) ∧
        (∀ t : ℝ, DifferentiableAt ℝ (slopeCost μ) t) ∧
        ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Icc (-1 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
          |deriv (slopeCost μ) s - deriv (slopeCost μ) t| ≤ C * |s - t| ^ ((1 : ℝ) / 2 - ε))
    (h_slopeCost_power_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ Pw c α C : ℝ, 2 ≤ Pw ∧ 0 < c ∧ 0 < α ∧ α ≤ 1 ∧ 0 < C ∧
          Differentiable ℝ (slopeCost μ) ∧
          (∀ t : ℝ, |t| ≤ 1 → ∀ u : ℝ, |u| ≤ 1 →
            c * |u| ^ Pw ≤ slopeCost μ (t + u) - slopeCost μ t - deriv (slopeCost μ) t * u) ∧
          StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1} ∧
          IsC1HolderOnCircle μ α ∧
          (∀ z : Pt 1, z ≠ 0 → DifferentiableAt ℝ (powDualCost μ) z) ∧
          (∀ z z' : Pt 1, ‖z‖ = 1 → ‖z'‖ = 1 →
            ‖fderiv ℝ (powDualCost μ) z - fderiv ℝ (powDualCost μ) z'‖ ≤ C * ‖z - z'‖ ^ α))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (T : ℝ) (hT : 1 ≤ T) :
    ∃ ξ c C : ℝ, 0 < ξ ∧ ξ < 1 / 2 ∧ 0 < c ∧ 0 < C ∧ ∀ s : ℝ, 1 ≤ s → ∀ t : ℝ, |t| ≤ T →
      c * s ^ ((1 : ℝ) / 6) ≤ scaleR μ s t ∧
      scaleR μ s t ≤ envelopeB μ (1 / 10) 1 s t ∧
      envelopeB μ (1 / 10) 1 s t ≤ C * s ^ ((1 : ℝ) / 2 - ξ) := by
  have hρ : 0 < (1 / 10 : ℝ) := by norm_num
  obtain ⟨b, hb, hsmooth⟩ :=
    (h_secondDiff_le_rpow_and_isC1HolderOnCircle F hU P hP μ hμ (1 / 4)
      (by norm_num) (by norm_num)).1
  norm_num at hsmooth
  obtain ⟨c, hc, hlower⟩ :=
    int_scaleR_growth_ge_of_secondDiff_le μ (p := 5 / 4) (by norm_num) hb zero_lt_one hsmooth
  norm_num at hlower
  obtain ⟨Pw, a, α, D, hPw, ha, _hα, _hα₁, _hD, hdiff, htangent, _hshape⟩ :=
    h_slopeCost_power_of_useful F hU P hP μ hμ
  obtain ⟨C, hC, hupper⟩ := pow_scaleR_le_rpow_of_tangent μ Pw a hPw ha hdiff htangent
  let ξ : ℝ := 1 / (4 * Pw - 2)
  have hdenom : 0 < 2 * Pw - 1 := by linarith only [hPw]
  have hdenom' : 0 < 4 * Pw - 2 := by linarith only [hPw]
  have hξ : 0 < ξ := div_pos zero_lt_one hdenom'
  have hξ' : ξ < 1 / 2 := (div_lt_iff₀ hdenom').2 (by linarith only [hPw])
  have hexp : (Pw - 1) / (2 * Pw - 1) = 1 / 2 - ξ := by
    dsimp [ξ]
    generalize hd : 2 * Pw - 1 = d
    have hd₀ : d ≠ 0 := hd ▸ hdenom.ne'
    rw [show 4 * Pw - 2 = 2 * d by rw [← hd]; ring]
    field_simp [hd₀]
    linarith only [hd]
  have hρexp : (1 / 10 : ℝ) ≤ 1 / 2 - ξ := by
    rw [← hexp, le_div_iff₀ hdenom]
    linarith only [hPw]
  have henvelope (t : ℝ) (ht : |t| ≤ 1) (s : ℝ) (hs : 1 ≤ s) :
      envelopeB μ (1 / 10) 1 s t ≤ C * s ^ ((1 : ℝ) / 2 - ξ) := by
    apply envelopeB_le_of_forall μ hs t
    intro m hm hms
    have hmpos : 0 < m := zero_lt_one.trans_le hm
    have hdiv : 1 ≤ s / m := (one_le_div₀ hmpos).2 hms
    calc
      (s / m) ^ (1 / 10 : ℝ) * scaleRA μ 1 m t ≤
          (s / m) ^ (1 / 10 : ℝ) * (C * m ^ ((1 : ℝ) / 2 - ξ)) := by
        rw [scaleRA_one]
        exact mul_le_mul_of_nonneg_left (hexp ▸ hupper t ht m hm) (by positivity)
      _ ≤ (s / m) ^ ((1 : ℝ) / 2 - ξ) * (C * m ^ ((1 : ℝ) / 2 - ξ)) :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hdiv hρexp) (by positivity)
      _ = C * s ^ ((1 : ℝ) / 2 - ξ) := by
        rw [mul_left_comm, ← Real.mul_rpow (zero_le_one.trans hdiv) hmpos.le,
          div_mul_cancel₀ _ hmpos.ne']
  obtain ⟨K, hK, hrecip⟩ := envelopeB_reciprocal μ (timeConstant_swap F P hP μ hμ)
    (timeConstant_refl F P hP μ hμ) hρ T
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  refine ⟨ξ, c / K, K * C, hξ, hξ', div_pos hc hKpos, mul_pos hKpos hC, ?_⟩
  intro s hs t ht
  have hmiddle : scaleR μ s t ≤ envelopeB μ (1 / 10) 1 s t := by
    simpa only [scaleRA_one] using scaleRA_le_envelopeB μ hρ zero_lt_one hs t
  by_cases ht₁ : |t| ≤ 1
  · refine ⟨?_, hmiddle, ?_⟩
    · exact (mul_le_mul_of_nonneg_right (div_le_self hc.le hK) (by positivity)).trans
        (hlower t ht₁ s hs)
    · rw [mul_assoc]
      exact (henvelope t ht₁ s hs).trans (le_mul_of_one_le_left (by positivity) hK)
  · have ht₁' : 1 < |t| := lt_of_not_ge ht₁
    have hrecip₁ : |1 / t| ≤ 1 := by
      rw [abs_div, abs_one, div_le_one (zero_lt_one.trans ht₁')]
      exact ht₁'.le
    have htT : 1 / T ≤ |t| :=
      ((div_le_one (zero_lt_one.trans_le hT)).2 hT).trans ht₁'.le
    obtain ⟨_, hR, hB, _⟩ := hrecip t htT ht 1 s zero_lt_one hs
    refine ⟨?_, hmiddle, ?_⟩
    · rw [scaleRA_one, scaleRA_one] at hR
      rw [div_mul_eq_mul_div, div_le_iff₀ hKpos, mul_comm _ K]
      exact (hlower _ hrecip₁ s hs).trans hR
    · rw [mul_assoc]
      exact hB.trans (mul_le_mul_of_nonneg_left (henvelope _ hrecip₁ s hs) hKpos.le)

end FPPCurvature

end
