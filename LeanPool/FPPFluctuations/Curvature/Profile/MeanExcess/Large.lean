/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Lattice.RegFlat.Defs
public import LeanPool.FPPFluctuations.Lattice.ScScale.Defs
import LeanPool.FPPFluctuations.Curvature.Profile.MeanExcess.StripError
import LeanPool.FPPFluctuations.Curvature.Lower.Strip.Useful
import LeanPool.FPPFluctuations.Curvature.Upper.Smooth.Useful
import LeanPool.FPPFluctuations.Lattice.RegFlat.Geometry
import LeanPool.FPPFluctuations.Lattice.PowPinMonge
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The flat minimum gives a lower bound for the mean excess in the unit chart. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
  CurvatureVariance.Infra.FPP
open scoped NNReal ENNReal Topology

private theorem meanExcess_flat_le_strip (μ : PtNorm 1) {n : ℕ} (hn : 2 ≤ n) (y : ℤ)
    (ω : Config 1)
    (hbot : regFlat μ ((y : ℝ) / n) (deriv (slopeCost μ) ((y : ℝ) / n)) 0 n 0 ω ≠ ⊥) :
    (regFlat μ ((y : ℝ) / n) (deriv (slopeCost μ) ((y : ℝ) / n)) 0 n 0 ω).toReal ≤
      (powEndpointTime n ω 0 y) - n * slopeCost μ ((y : ℝ) / n) := by
  let t := (y : ℝ) / n
  let b := deriv (slopeCost μ) t
  have hn₀ : (0 : ℤ) ≤ n := Int.natCast_nonneg _
  have hn' : 2 ≤ |(n : ℤ) - 0| := by
    rw [sub_zero, abs_of_nonneg hn₀]
    exact_mod_cast hn
  have hcharge : regLinear μ t b (vtx 0 0) (vtx n y) = n * slopeCost μ t := by
    rw [regLinear_vtx]
    simp only [Int.cast_natCast, Int.cast_zero, sub_zero]
    have hnR : (n : ℝ) ≠ 0 := by positivity
    have hs : t * n = (y : ℝ) := div_mul_cancel₀ _ hnR
    calc
      (slopeCost μ t - b * t) * (n : ℝ) + b * (y : ℝ) =
          n * slopeCost μ t + b * ((y : ℝ) - t * n) := by ring
      _ = _ := by rw [hs, sub_self, mul_zero, add_zero]
  have hle : regFlat μ t b 0 n 0 ω ≤ regStripCost μ t b 0 n 0 y ω := iInf_le _ y
  rw [regStripCost_eq_coe μ t b hn' 0 y ω, min_eq_left hn₀, max_eq_right hn₀,
    regForwardCharge, ite_eq_left hn₀, hcharge] at hle
  exact (EReal.toReal_le_toReal hle hbot (EReal.coe_ne_top _)).trans_eq (EReal.toReal_coe _)

private theorem meanExcess_log_error (L K c g : ℝ)
    (hL : 0 < L) (hc : 0 < c) (hg : 0 < g) :
    ∃ M : ℕ, ∀ n : ℕ, M ≤ n → 2 ≤ n →
      L * Real.log n ^ L + K ≤ c / 2 * (g * (n : ℝ) ^ (1 / 4 : ℝ)) := by
  have hlog := (isLittleO_log_rpow_rpow_atTop L (by norm_num : (0 : ℝ) < 1 / 4)).def
    (show 0 < c * g / (4 * L) by positivity)
  have hgrow := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).eventually
    (eventually_ge_atTop (4 * K / (c * g)))
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    (tendsto_natCast_atTop_atTop.eventually (hlog.and hgrow))
  refine ⟨M, fun n hn hn₂ => ?_⟩
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  obtain ⟨h₁, h₂⟩ := hM n hn
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hnR) _),
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)] at h₁
  have ha := mul_le_mul_of_nonneg_left h₁ hL.le
  have he : L * (c * g / (4 * L) * (n : ℝ) ^ (1 / 4 : ℝ)) =
      c * g * (n : ℝ) ^ (1 / 4 : ℝ) / 4 := by field_simp
  rw [he] at ha
  have hb := (div_le_iff₀ (mul_pos hc hg)).mp h₂
  linarith only [ha, hb]

/-- At sufficiently large widths, the mean strip comparison error absorbs at
most half of the flat mean lower bound. -/
theorem meanExcess_flat_mean_transfer
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) {c g : ℝ} (hc : 0 < c) (hg : 0 < g)
    {N : ℕ} (hN : 2 ≤ N)
    (hgrowth : ∀ t : ℝ, |t| ≤ 1 → ∀ n : ℕ, 1 ≤ n →
      g * (n : ℝ) ^ (1 / 4 : ℝ) ≤ scaleR μ n t)
    (hflat : ∀ t : ℝ, |t| ≤ 1 → ∀ n : ℕ, N ≤ n →
      let X := regFlat μ t (deriv (slopeCost μ) t) 0 n 0
      (∀ᵐ ω ∂P, ∃ y : ℤ, X ω = regStripCost μ t (deriv (slopeCost μ) t) 0 n 0 y ω) ∧
      Integrable (fun ω => (X ω).toReal) P ∧ c * scaleR μ n t ≤ ∫ ω, (X ω).toReal ∂P) :
    ∃ M : ℕ, 2 ≤ M ∧ ∀ n : ℕ, M ≤ n → ∀ y : ℤ, |(y : ℝ)| ≤ n →
      c / 2 * scaleR μ n ((y : ℝ) / n) ≤
        (∫ ω, (passageTime ω 0 (vtx n y) : ℝ) ∂P) - n * slopeCost μ ((y : ℝ) / n) := by
  obtain ⟨κ, hκ, hgap⟩ := exists_abs_deriv_slopeCost_le_vertical F hU P hP μ hμ
  obtain ⟨L, hL, hcmp⟩ := measure_stripTime_gt_passageTime_add_le_of_useful F hU P hP μ hμ κ hκ
  obtain ⟨Q, hQ, hprob⟩ := hcmp 1
  obtain ⟨b, hb, hexp⟩ := hU.exp_moment
  let K := Real.log (∫ x : ℝ≥0, Real.exp (b * x) ∂F) / b * 3 * Q + b⁻¹
  obtain ⟨M, hM⟩ := meanExcess_log_error L K c g hL hc hg
  refine ⟨max N M, hN.trans (le_max_left ..), fun n hn y hy => ?_⟩
  have hnN := (le_max_left N M).trans hn
  have hn₂ := hN.trans hnN
  have hn₁ : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn₁
  have hnpos := zero_lt_one.trans_le hnR
  let t := (y : ℝ) / n
  have ht : |t| ≤ 1 := by
    dsimp [t]
    rwa [abs_div, abs_of_pos hnpos, div_le_one hnpos]
  have hc' := hprob n hn₂ 0 0 y (by
    simp only [Int.cast_zero, sub_zero]
    exact (hgap t ht).2.trans (by linarith only [hκ]))
  simp only [zero_add] at hc'
  have he : 0 ≤ L * Real.log n ^ L :=
    mul_nonneg hL.le (Real.rpow_nonneg (Real.log_nonneg hnR) _)
  have hstrip := meanExcess_expected_strip_error F P hP hb hexp hn₂ y hy he
    (show 0 ≤ Q * (n : ℝ) ^ (-(1 : ℝ)) by positivity) hc'
  rw [Real.rpow_neg_one] at hstrip
  have hK : Real.log (∫ x : ℝ≥0, Real.exp (b * x) ∂F) / b * (3 * (n : ℝ)) *
      (Q * (n : ℝ)⁻¹) + b⁻¹ = K := by
    dsimp only [K]
    field_simp
  dsimp only at hstrip
  rw [hK] at hstrip
  have hsmall := (hM n ((le_max_right N M).trans hn) hn₂).trans
    (mul_le_mul_of_nonneg_left (hgrowth t ht n hn₁) (by positivity : 0 ≤ c / 2))
  obtain ⟨hattain, hint, hmean⟩ := hflat t ht n hnN
  have hle : (∫ ω, (regFlat μ t (deriv (slopeCost μ) t) 0 n 0 ω).toReal ∂P) ≤
      (∫ ω, powEndpointTime n ω 0 y ∂P) - n * slopeCost μ t := by
    have hs := pow_integrable_stripTime_toReal F (integrable_coe_of_exp hb hexp) P hP hn₂ 0 y
    change Integrable (fun ω => powEndpointTime n ω 0 y) P at hs
    have hh := integral_mono_ae hint (hs.sub (integrable_const (n * slopeCost μ t))) (by
      filter_upwards [hattain] with ω hw
      obtain ⟨j, hj⟩ := hw
      apply meanExcess_flat_le_strip μ hn₂ y ω
      rw [hj, regStripCost_eq_coe μ t (deriv (slopeCost μ) t) (x := 0) (y := j)]
      · exact EReal.coe_ne_bot _
      · rw [sub_zero, abs_of_nonneg (Int.natCast_nonneg n)]
        exact_mod_cast hn₂)
    rw [integral_sub' hs (integrable_const _)] at hh
    simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using hh
  change _ ≤ (∫ ω, (passageTime ω 0 (vtx n y) : ℝ) ∂P) - n * slopeCost μ t
  change _ ≤ (∫ ω, (passageTime ω 0 (vtx n y) : ℝ) ∂P) + _ + _ at hstrip
  linarith only [hmean, hle, hstrip, hsmall]

end FPPCurvature
