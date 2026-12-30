/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Brownian.Defs.Response
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Curvature.Brownian.Loc.Tails
import LeanPool.FPPFluctuations.Curvature.Lower.Angle.Finw08
import LeanPool.FPPFluctuations.Curvature.Profile.Compact.Finw08
import LeanPool.FPPFluctuations.Curvature.Profile.Root.Finw08
import LeanPool.FPPFluctuations.Curvature.Profile.Rough.Crossings
import LeanPool.FPPFluctuations.Lattice.Scale
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Moments and mean of the ordinary tilted exit profile (pl:3182–3185). -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology

namespace FPPCurvature

theorem match_regFlat_moments_of_useful (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (r : ℝ) (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ N : ℕ, 1 ≤ N →
      let f := fun ω => (regFlat μ t (deriv (slopeCost μ) t) 0 N 0 ω).toReal
      Integrable (fun ω => |f ω| ^ r) P ∧ ∫ ω, |f ω| ^ r ∂P ≤ C * scaleR μ N t ^ r := by
  obtain ⟨c, A, θ, hc, hA, hθ, ht⟩ := profile_flat_of_useful F hU P hP μ hμ
  obtain ⟨M, hM, hmom⟩ := loc_moment_of_tail hc hθ hr
  let B := max A (Real.exp c)
  have hB : 0 < B := hA.trans_le (le_max_left _ _)
  refine ⟨1 + B * M, by positivity, fun t h_t N hN => ?_⟩
  let Q := scaleR μ N t
  have hQ : 0 < Q := (FPPLattice.Provider.scaleR_spec μ (by exact_mod_cast hN) t).1
  let f := fun ω => (regFlat μ t (deriv (slopeCost μ) t) 0 N 0 ω).toReal
  let g := fun ω => f ω / Q
  have hm : Measurable g := (regFlat_measurable μ t _ 0 N 0).ereal_toReal.div_const _
  have htail (u : ℝ) (hu : 0 ≤ u) :
      P {ω | u < |g ω|} ≤ ENNReal.ofReal (B * Real.exp (-(c * u ^ θ))) := by
    by_cases h : 1 ≤ u
    · have he : {ω | u < |g ω|} = {ω | u * Q < |f ω|} := by
        ext ω
        change (u < |f ω / Q|) ↔ _
        rw [abs_div, abs_of_pos hQ, lt_div_iff₀ hQ]
        rfl
      rw [he]
      exact (ht t h_t N hN u h).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _)))
    · have he : 1 ≤ Real.exp c * Real.exp (-(c * u ^ θ)) := by
        rw [← Real.exp_add]
        rw [← Real.exp_zero]
        apply Real.exp_le_exp.mpr
        have hp := Real.rpow_le_one hu (le_of_not_ge h) hθ.le
        linarith only [mul_le_mul_of_nonneg_left hp hc.le]
      calc
        _ ≤ P univ := measure_mono (subset_univ _)
        _ = ENNReal.ofReal 1 := by rw [measure_univ, ENNReal.ofReal_one]
        _ ≤ _ := ENNReal.ofReal_le_ofReal
          (he.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)))
  obtain ⟨hi, hI⟩ := hmom P g hm B hB.le htail
  have he : (fun ω => |f ω| ^ r) = fun ω => Q ^ r * |g ω| ^ r := by
    funext ω
    have hg : Q * g ω = f ω := by
      change Q * (f ω / Q) = f ω
      rw [mul_div_cancel₀ _ hQ.ne']
    conv_lhs => rw [← hg, abs_mul, abs_of_pos hQ, Real.mul_rpow hQ.le (abs_nonneg _)]
  change Integrable (fun ω => |f ω| ^ r) P ∧ ∫ ω, |f ω| ^ r ∂P ≤ (1 + B * M) * Q ^ r
  rw [he, integral_const_mul]
  exact ⟨hi.const_mul _, by
    rw [mul_comm (1 + B * M)]
    exact mul_le_mul_of_nonneg_left (hI.trans (le_add_of_nonneg_left zero_le_one))
      (Real.rpow_nonneg hQ.le _)⟩

/-- j:mean (pl:3183–3185): the mean exit cost differs from its dual shape by at most (C Q_s(t_q)).
-/
theorem linearExit_mean_of_useful (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ tq : ℝ, |tq| ≤ 5 / 4 → ∀ s : ℕ, 2 ≤ s →
      Integrable (fun ω => (corLinearExit 0 s (deriv (slopeCost μ) tq) 0 ω).toReal) P ∧
      |(∫ ω, (corLinearExit 0 s (deriv (slopeCost μ) tq) 0 ω).toReal ∂P) -
          s * dualSlopeCost μ (deriv (slopeCost μ) tq)| ≤ C * scaleR μ s tq := by
  obtain ⟨C, hC, hmoment⟩ := match_regFlat_moments_of_useful F hU P hP μ hμ 1 zero_lt_one
  obtain ⟨κ, hκ, hgap⟩ := exists_abs_deriv_slopeCost_le_of_useful F hU P hP μ hμ (5 / 4)
  refine ⟨C, hC, fun t ht s hs => ?_⟩
  let q := deriv (slopeCost μ) t
  have hqs := hgap t ht
  have hq : |q| < μ.val (pt2 0 1) := hqs.trans_lt (sub_lt_self _ hκ)
  obtain ⟨tp, htp, _, hd, _⟩ := dualSlopeCost_hasDerivAt_of_useful F hU P hP μ hμ q hq
  rw [← (htp t).mp rfl] at hd
  let f := fun ω => (regFlat μ t q 0 s 0 ω).toReal
  let d := (s : ℝ) * dualSlopeCost μ q
  have h := hmoment t ht s (by omega)
  change Integrable (fun ω => |f ω| ^ (1 : ℝ)) P ∧ _ at h
  simp only [Real.rpow_one] at h
  have hf : Integrable f P := (integrable_norm_iff
    (regFlat_measurable μ t q 0 s 0).ereal_toReal.aestronglyMeasurable).mp (by
      simpa only [Real.norm_eq_abs] using h.1)
  have he : (fun ω => (corLinearExit 0 s q 0 ω).toReal) =ᵐ[P] fun ω => f ω + d := by
    filter_upwards [rough_regFlat_ae_attained F hU P hP μ hμ t q κ hκ hqs s hs 0]
      with ω ⟨hbot, htop, _⟩
    rw [corLinearExit_eq_regFlat_add μ t q s (by omega),
      EReal.toReal_add htop.ne hbot.ne' (EReal.coe_ne_top _) (EReal.coe_ne_bot _),
      EReal.toReal_coe, ← hd]
  change Integrable _ P ∧ |(∫ ω, (corLinearExit 0 s q 0 ω).toReal ∂P) - d| ≤ _
  refine ⟨(hf.add (integrable_const d)).congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_add hf (integrable_const d),
    integral_const, probReal_univ, one_smul, add_sub_cancel_right]
  exact abs_integral_le_integral_abs.trans h.2

end FPPCurvature
