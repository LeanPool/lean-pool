/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Sites
import LeanPool.FPPFluctuations.Curvature.Approach.Total.Finw09
import LeanPool.FPPFluctuations.Curvature.Brownian.Tilts.Finw08
import LeanPool.FPPFluctuations.Curvature.Identity.Attain.Finw08
import LeanPool.FPPFluctuations.Curvature.Identity.Whole.Finw08
import LeanPool.FPPFluctuations.Curvature.Marks.Ends.Finw08
import LeanPool.FPPFluctuations.Curvature.Marks.Late.Discard
import LeanPool.FPPFluctuations.Curvature.Marks.Late.SumY
import LeanPool.FPPFluctuations.Curvature.Marks.Long.Finw11
import LeanPool.FPPFluctuations.Curvature.Marks.Units.Finw08
import LeanPool.FPPFluctuations.Curvature.Natural.Swap.Finw08

/-! Late coalescence and mass outside the retained sites. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

theorem sumY_bound_of_useful (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ h₁ : ℝ, 0 < h₁ ∧ ∀ h₀ : ℝ, 0 < h₀ → h₀ < h₁ → ∃ B₁ : ℝ, ∀ B₀ : ℝ, B₁ ≤ B₀ →
      ∃ c₁ C : ℝ, 0 < c₁ ∧ 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤
        1 → ∀ pr : LayerProblem,
      pr.q = respTilt μ k t x →
      respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 * respLayers (h₀ / 100) k →
      (∀ J, (pr.grp J).Nonempty) →
      (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((k : ℝ) ^ 20) t) →
      (∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B,
        ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) →
      (∀ J, ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) → (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0) →
      ∀ φ : ℝ → ℝ, (∀ c, |φ c| ≤ 1) → LipschitzWith 1 φ →
      |(∫ ω, φ (levelGap μ t (k ^ 19) pr (primaryField ω) / scaleR μ ((k : ℝ) ^ 20) t) ∂sampleLaw
        F) -
        ∑ o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m,
          ∫ ω, siteY μ t (k ^ 19) (respShift μ k t) pr ω o * φ (levelGap μ t (k ^ 19) pr
            (primaryField ω) / scaleR μ ((k : ℝ) ^ 20) t) ∂sampleLaw F| ≤
        C * ((k : ℝ) ^ 20) ^ (-c₁) := by
  exact sumY_bound_of_useful_of_inputs
    (h_long_tight := @long_tight)
    (h_levelGap_le_holdsWOP := @levelGap_le_holdsWOP)
    (h_siteLambda_early_eq_zero := @siteLambda_early_eq_zero)
    (h_ae_existsUnique_isLexOptimal := @ae_existsUnique_isLexOptimal)
    (h_marks_units := @marks_units)
    (h_respTilt_slope_scales_of_useful := @respTilt_slope_scales_of_useful)
    (h_whole_holdsWOP := @whole_holdsWOP)
    (h_scaleR_growth := @scaleR_growth)
    F hU P hP μ hμ

/-- **m:discard** (pl:4351–4357): the mass outside the retained time range (all layer times, `|jd| ≤
n³/2`,
minus `𝒪`) is integrable site by site and at most `C n^{−c₄}` in expectation. -/
theorem siteLambda_outside_le (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ h₁ : ℝ, 0 < h₁ ∧ ∀ h₀ : ℝ, 0 < h₀ → h₀ < h₁ → ∃ B₁ : ℝ, ∀ B₀ : ℝ, B₁ ≤ B₀ →
      ∃ c₄ C : ℝ, 0 < c₄ ∧ 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 →
      ∀ pr : LayerProblem,
      pr.q = respTilt μ k t x →
      respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 * respLayers (h₀ / 100) k →
      (∀ J, (pr.grp J).Nonempty) →
      (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((k : ℝ) ^ 20) t) →
      (∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B,
        ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) →
      (∀ J, ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) → (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0) →
      (∀ o ∈ ((Finset.range pr.m ×ˢ Finset.Icc (-((k ^ 20 : ℕ) : ℤ) ^ 3) (((k ^ 20 : ℕ) : ℤ) ^
      3)).filter
          fun o : Site => |((o.2 * (respShift μ k t) : ℤ) : ℝ)| ≤ ((k : ℝ) ^ 20) ^ 3 / 2) \ siteSet
          h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m,
        Integrable (fun ω => siteLambda μ t (k ^ 19) (respShift μ k t) (k ^ 20) pr (lagWindow μ t B₀
        (k ^ 20) (k ^ 19)) ω o) (sampleLaw F)) ∧
      ∑ o ∈ ((Finset.range pr.m ×ˢ Finset.Icc (-((k ^ 20 : ℕ) : ℤ) ^ 3) (((k ^ 20 : ℕ) : ℤ) ^
      3)).filter
          fun o : Site => |((o.2 * (respShift μ k t) : ℤ) : ℝ)| ≤ ((k : ℝ) ^ 20) ^ 3 / 2) \ siteSet
          h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m,
          ∫ ω, siteLambda μ t (k ^ 19) (respShift μ k t) (k ^ 20) pr (lagWindow μ t B₀ (k ^ 20) (k ^
          19)) ω o ∂sampleLaw F ≤
        C * ((k : ℝ) ^ 20) ^ (-c₄) := by
  exact siteLambda_outside_le_of_inputs
    (h_long_tight := @long_tight)
    (h_levelGap_le_holdsWOP := @levelGap_le_holdsWOP)
    (h_siteLambda_early_eq_zero := @siteLambda_early_eq_zero)
    (h_siteLambda_pos_mem_encounterSet := @siteLambda_pos_mem_encounterSet)
    (h_ae_existsUnique_isLexOptimal := @ae_existsUnique_isLexOptimal)
    (h_ae_levelMin_eq := @ae_levelMin_eq)
    (h_respTilt_slope_scales_of_useful := @respTilt_slope_scales_of_useful)
    (h_scaleR_growth := @scaleR_growth)
    (h_setLIntegral_encounterSet_card_le_of_useful := @setLIntegral_encounterSet_card_le_of_useful)
    F hU P hP μ hμ

end FPPCurvature
