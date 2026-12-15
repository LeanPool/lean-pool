/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Sites
import LeanPool.FPPFluctuations.Curvature.Approach.Total.Finw09
import LeanPool.FPPFluctuations.Curvature.Brownian.Crude.Finw08
import LeanPool.FPPFluctuations.Curvature.Brownian.Tilts.Finw08
import LeanPool.FPPFluctuations.Curvature.Identity.Attain.Finw08
import LeanPool.FPPFluctuations.Curvature.Identity.Tel.Finw08
import LeanPool.FPPFluctuations.Curvature.Marks.Ends.Finw08
import LeanPool.FPPFluctuations.Curvature.Marks.Late.Finw11
import LeanPool.FPPFluctuations.Curvature.Marks.Mass.Moment
import LeanPool.FPPFluctuations.Curvature.Marks.Mass.Response
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Finw08
import LeanPool.FPPFluctuations.Curvature.Marks.Strict.Finw08

/-! Mass moments and the response estimate. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

/-- **m:mass** (pl:4366–4369): every moment of the total mass of `𝒪` is `O(n^ε)`, with
integrability;
for every `0 < h₀ < 10⁻⁴` and every `B₀ > 0`. -/
theorem siteLambda_sum_moment_le (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (h₀ : ℝ) (hh₀ : 0 < h₀) (hh₀' : h₀ < 1 / 10000) (B₀ : ℝ) (hB₀ : 0 < B₀) :
    ∀ j : ℕ, 1 ≤ j → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ,
      ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀ pr : LayerProblem,
      pr.q = respTilt μ k t x →
      respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 * respLayers (h₀ / 100) k →
      (∀ J, (pr.grp J).Nonempty) →
      (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((k : ℝ) ^ 20) t) →
      (∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B,
        ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) →
      (∀ J, ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) → (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0) →
      Integrable (fun ω => (∑ o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m, siteLambda μ
      t (k ^ 19) (respShift μ k t) (k ^ 20) pr (lagWindow μ t B₀ (k ^ 20) (k ^ 19)) ω o) ^ j)
        (sampleLaw F) ∧
      ∫ ω, (∑ o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m, siteLambda μ t (k ^ 19)
      (respShift μ k t) (k ^ 20) pr (lagWindow μ t B₀ (k ^ 20) (k ^ 19)) ω o) ^ j ∂sampleLaw F ≤
        C * ((k : ℝ) ^ 20) ^ ε := by
  exact siteLambda_sum_moment_le_of_inputs
    (h_siteLambda_pos_mem_encounterSet := @siteLambda_pos_mem_encounterSet)
    (h_ae_existsUnique_isLexOptimal := @ae_existsUnique_isLexOptimal)
    (h_encounterSet_moment_le_of_useful := @encounterSet_moment_le_of_useful)
    F hU P hP μ hμ h₀ hh₀ hh₀' B₀ hB₀

theorem mass_bound_of_useful (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ h₁ : ℝ, 0 < h₁ ∧ ∀ h₀ : ℝ, 0 < h₀ → h₀ < h₁ → ∃ B₁ : ℝ, ∀ B₀ : ℝ, B₁ ≤ B₀ →
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x|
      ≤ 1 → ∀ pr : LayerProblem,
      pr.q = respTilt μ k t x →
      respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 * respLayers (h₀ / 100) k →
      (∀ J, (pr.grp J).Nonempty) →
      (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((k : ℝ) ^ 20) t) →
      (∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B,
        ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) →
      (∀ J, ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) → (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0) →
      (∀ o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m,
        Integrable (fun ω => siteLambda μ t (k ^ 19) (respShift μ k t) (k ^ 20) pr (lagWindow μ t B₀
        (k ^ 20) (k ^ 19)) ω o) (sampleLaw F)) ∧
      ∑ o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m,
          ∫ ω, siteLambda μ t (k ^ 19) (respShift μ k t) (k ^ 20) pr (lagWindow μ t B₀ (k ^ 20) (k ^
          19)) ω o ∂sampleLaw F ≤
        C * ((k : ℝ) ^ 20) ^ ε := by
  exact mass_bound_of_useful_of_inputs
    (h_siteLambda_pos_mem_encounterSet := @siteLambda_pos_mem_encounterSet)
    (h_ae_existsUnique_isLexOptimal := @ae_existsUnique_isLexOptimal)
    (h_encounterSet_moment_le_of_useful := @encounterSet_moment_le_of_useful)
    F hU P hP μ hμ

theorem sumX_bound_of_useful (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ h₁ : ℝ, 0 < h₁ ∧ ∀ h₀ : ℝ, 0 < h₀ → h₀ < h₁ → ∃ B₁ : ℝ, ∀ B₀ : ℝ, B₁ ≤ B₀ →
      ∃ c₁ C : ℝ, 0 < c₁ ∧ 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 →
      ∀ pr : LayerProblem,
      pr.q = respTilt μ k t x →
      respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 * respLayers (h₀ / 100) k →
      (∀ J, (pr.grp J).Nonempty) →
      (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((k : ℝ) ^ 20) t) →
      (∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B,
        ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) →
      (∀ J, ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) → (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0) →
      ∀ φ : ℝ → ℝ, (∀ c, |φ c| ≤ 1) → LipschitzWith 1 φ →
      |responseFunctional P (k ^ 19) pr.m (respShift μ k t) pr.q (scaleR μ ((k : ℝ) ^ 20) t) (pr.grp
      .A) (pr.grp .B)
          (pr.price .A) (pr.price .B) φ -
        ∑ o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m,
          ∫ ω, siteX μ t (k ^ 19) (respShift μ k t) (k ^ 20) pr (lagWindow μ t B₀ (k ^ 20) (k ^ 19))
          ω o * φ (levelGap μ t (k ^ 19) pr (primaryField ω) / scaleR μ ((k : ℝ) ^ 20) t) ∂sampleLaw
          F| ≤
        C * ((k : ℝ) ^ 20) ^ (-c₁) := by
  exact sumX_bound_of_useful_of_inputs
    (h_siteLambda_pos_mem_encounterSet := @siteLambda_pos_mem_encounterSet)
    (h_ae_existsUnique_isLexOptimal := @ae_existsUnique_isLexOptimal)
    (h_encounterSet_moment_le_of_useful := @encounterSet_moment_le_of_useful)
    (h_lagValues_near_lagMin := @lagValues_near_lagMin)
    (h_optionWalk_repair := @optionWalk_repair)
    (h_continuation_shift_near := @continuation_shift_near)
    (h_ae_levelMin_eq := @ae_levelMin_eq)
    (h_resp_units_of_useful := @resp_units_of_useful)
    (h_siteLambda_outside_le := @siteLambda_outside_le)
    (h_strict_labels := @strict_labels)
    (h_levelGap_le_holdsWOP := @levelGap_le_holdsWOP)
    (h_response_sub_sum_dStar_le := @response_sub_sum_dStar_le)
    (h_groupValue_crude_of_useful := @groupValue_crude_of_useful)
    F hU P hP μ hμ

end FPPCurvature
