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
public import LeanPool.FPPFluctuations.Lattice.RegFlat.Defs
public import LeanPool.FPPFluctuations.Lattice.ScScale.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import LeanPool.FPPFluctuations.Curvature.Found.Useful.Basic
import LeanPool.FPPFluctuations.Curvature.Profile.Double.Greedy
import LeanPool.FPPFluctuations.Curvature.Profile.Double.Nonnegative
import LeanPool.FPPFluctuations.Curvature.Profile.Double.PositivePart
import LeanPool.FPPFluctuations.Lattice.RegDouble.Chart
import LeanPool.FPPFluctuations.Lattice.RegFlat.Support
import LeanPool.FPPFluctuations.Lattice.Symm

/-!
# Mean and moments of the flat strip crossing

Combine the moment bounds with the nonnegative mean and the positive-part
estimates for bounded and large widths (pl:2262–2274).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- d:nonnegative / d:mean0 (pl:2268–2274), with the finiteness of all moments. -/
theorem flat_mean_nonneg_posPart_le_of_useful_of_inputs
    (h_strictConvex_timeConstant_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
          (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
          (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
          StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1})
    (h_exists_abs_deriv_slopeCost_le_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
          (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
          (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (T : ℝ),
          ∃ κ : ℝ, 0 < κ ∧ ∀ t : ℝ, |t| ≤ T →
            |deriv (slopeCost μ) t| ≤ μ.val (pt2 0 1) - κ)
    (h_scaleR_growth : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
          (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights
            P F)
          (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
          ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
            c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
            scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
            c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t)
    (h_envelopeB_le_mul_scaleR : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hF : UsefulLaw F)
          (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
          (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
          ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ K → ∀ s : ℝ, 1 ≤ s →
            envelopeB μ (1 / 10) 1 s t ≤ C * scaleR μ s t)
    (h_measure_abs_passageTime_round_sub_gt_le_envelopeB : ∀ (F : Measure ℝ≥0)
          [IsProbabilityMeasure F] (_hF : UsefulLaw F) (P : Measure (Config 1))
            [IsProbabilityMeasure P]
          (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ρ : ℝ) (_hρ : 0 < ρ)
          (_hρ' : ρ < 1 / 2) (K : ℝ),
          ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ K → ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, 1 ≤ x →
            P {ω | C * x ^ 2 * envelopeB μ ρ 1 n t <
                |(passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ) - n * slopeCost μ t|} ≤
              ENNReal.ofReal (Real.exp (-x)))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 7 / 4 → ∀ s : ℕ, 2 ≤ s → ∀ a a' x : ℤ, |a' - a| = s →
      (∀ k : ℕ, Integrable
        (fun ω => |(regFlat μ t (deriv (slopeCost μ) t) a a' x ω).toReal| ^ k) P) ∧
      0 ≤ ∫ ω, (regFlat μ t (deriv (slopeCost μ) t) a a' x ω).toReal ∂P ∧
      ∫ ω, max 0 (regFlat μ t (deriv (slopeCost μ) t) a a' x ω).toReal ∂P ≤
        C * scaleR μ s t := by
  have hW := hU.assumptionW
  have hS := h_strictConvex_timeConstant_of_useful F hU P hP μ hμ
  obtain ⟨κ, hκ, hgap⟩ := h_exists_abs_deriv_slopeCost_le_of_useful F hU P hP μ hμ 2
  obtain ⟨c, hc, hscale⟩ := h_scaleR_growth F hU P hP μ hμ 2 (by norm_num)
  have hquarter (n : ℕ) (hn : 1 ≤ n) (t : ℝ) (ht : |t| ≤ 2) :
      c * (n : ℝ) ^ (1 / 4 : ℝ) ≤ scaleR μ n t :=
    (hscale t ht 1 n le_rfl (by exact_mod_cast hn)).2.2
  have hC1 := regDouble_circle_of_quarter_power μ (timeConstant_swap F P hP μ hμ)
    (timeConstant_refl F P hP μ hμ) hc hquarter
  have hd := regDouble_chart_differentiable μ hC1
  obtain ⟨A, hA, henv⟩ := h_envelopeB_le_mul_scaleR F hU P hP μ hμ 2 (by norm_num)
  obtain ⟨J, hJ, htail⟩ :=
    h_measure_abs_passageTime_round_sub_gt_le_envelopeB F hU P hP μ hμ
      (1 / 10) (by norm_num) (by norm_num) 2
  have hprior (t : ℝ) (ht : |t| ≤ 2) (n : ℕ) (hn : 1 ≤ n) (u : ℝ) (hu : 1 ≤ u) :
      P {ω | (J * A) * u ^ 2 * scaleR μ n t <
          |(passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ) - n * slopeCost μ t|} ≤
        ENNReal.ofReal (Real.exp (-u)) := by
    refine (measure_mono ?_).trans (htail t ht n hn u hu)
    intro ω hω
    change (J * A) * u ^ 2 * scaleR μ n t <
      |(passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ) - n * slopeCost μ t| at hω
    change J * u ^ 2 * envelopeB μ (1 / 10) 1 n t <
      |(passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ) - n * slopeCost μ t|
    refine lt_of_le_of_lt ?_ hω
    calc
      _ ≤ (J * u ^ 2) * (A * scaleR μ n t) :=
        mul_le_mul_of_nonneg_left (henv t ht n (by exact_mod_cast hn)) (by positivity)
      _ = _ := by ring
  obtain ⟨C, hC, N, _, hlarge⟩ :=
    double_flat_posPart_le_large F hW P hP μ hμ hS hC1 hc (mul_pos hJ hA) hquarter hprior
  obtain ⟨B, hB, hsmall⟩ := double_flat_posPart_le_bounded F hW P hP μ N
  refine ⟨max C (B / c), hC.trans_le (le_max_left _ _), ?_⟩
  intro t ht s hs a a' x hw
  have ht₂ : |t| ≤ 2 := ht.trans (by norm_num)
  have hs₁ : 1 ≤ s := by omega
  have hcs : c ≤ scaleR μ s t :=
    (le_mul_of_one_le_right hc.le (Real.one_le_rpow (by exact_mod_cast hs₁) (by norm_num))).trans
      (hquarter s hs₁ t ht₂)
  have hwidth : 2 ≤ |a' - a| := by rw [hw]; exact_mod_cast hs
  obtain ⟨hint, _⟩ := double_flat_attained_integrable F hW P hP μ hμ t
    (deriv (slopeCost μ) t) κ hκ (hgap t ht₂) a a' x hwidth
  have hlaw := ((double_flat_identDistrib F P hP μ t (deriv (slopeCost μ) t)
    a a' x (by omega) hw).comp measurable_ereal_toReal).integral_eq
  simp only [Function.comp_def] at hlaw
  refine ⟨hint, ?_, ?_⟩
  · rw [hlaw]
    exact double_flat_origin_nonneg F hW P hP μ hμ t (deriv (slopeCost μ) t) κ hκ
      (hgap t ht₂) (reg_deriv_supporting_slope μ (hd t)) s hs
  · by_cases hN : N ≤ s
    · exact (hlarge t ht s hN a a' x hw).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (hc.le.trans hcs))
    · calc
        _ ≤ B := hsmall t ht s hs (by omega) a a' x hw
        _ = B / c * c := (div_mul_cancel₀ _ hc.ne').symm
        _ ≤ B / c * scaleR μ s t := mul_le_mul_of_nonneg_left hcs (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (hc.le.trans hcs)

end FPPCurvature
