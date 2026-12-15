/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Sites
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Curvature.Identity.Tel.Integral
import LeanPool.FPPFluctuations.Curvature.Identity.Attain.Finw08
import LeanPool.FPPFluctuations.Curvature.Brownian.Layer.Finw08
import LeanPool.FPPFluctuations.Curvature.Identity.Tel.Response
import LeanPool.FPPFluctuations.Curvature.Brownian.Tilts.Finw08
import LeanPool.FPPFluctuations.Curvature.Brownian.Crude.Finw08

/-! Unconditional exports for CG-TEL. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology BigOperators

/-- (CG-TEL) The changed layer keeps its law (pl:3380, 3388): `E V_i^-(b) = E P_i(b)`. -/
theorem integral_vMinus_eq_integral_dispMin
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀ pr : LayerProblem,
      pr.q = respTilt μ k t x → 1 ≤ pr.m → (∀ J, (pr.grp J).Nonempty) →
      (∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B, y < y') →
      ∀ i : ℕ, i < pr.m → ∀ b : ℝ, |b| ≤ ((k : ℝ) ^ 20) ^ 4 →
        Integrable (fun ω => (vMinus μ t ((k ^ 19)) (respShift μ k t) (k ^ 20) pr ω i b).toReal)
          (sampleLaw F) ∧
        Integrable (fun ω => (dispMin μ t ((k ^ 19)) (respShift μ k t) pr (primaryField ω) i
          b).toReal)
          (sampleLaw F) ∧
        ∫ ω, (vMinus μ t ((k ^ 19)) (respShift μ k t) (k ^ 20) pr ω i b).toReal ∂sampleLaw F =
          ∫ ω, (dispMin μ t ((k ^ 19)) (respShift μ k t) pr (primaryField ω) i b).toReal ∂sampleLaw
            F := by
  exact @integral_vMinus_eq_integral_dispMin_of_inputs
    @ae_levelMin_eq
    @layeredProfile_attain_moments_of_useful
    F _ hU P _ hP μ hμ

/-- **Prop i:tel** (pl:3422–3428). `ζ = h₀/100`, `a = ζ/200` (PL-FOUND schedule). -/
theorem response_sub_sum_dStar_le
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (h₀ : ℝ) (hh₀ : 0 < h₀) (hh₀' : h₀ < 1 / 10000) :
    ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, ∀ D : ℝ, 0 < D → ∃ CD : ℝ, 0 < CD ∧
    ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀ pr : LayerProblem,
      pr.q = respTilt μ k t x →
      respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 * respLayers (h₀ / 100) k →
      (∀ J, (pr.grp J).Nonempty) →
      (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((k : ℝ) ^ 20) t) →
      (∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B,
        ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) →
      (∀ J, ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) → (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0) →
      ∀ φ : ℝ → ℝ, (∀ c, |φ c| ≤ 1) → LipschitzWith 1 φ →
      1 ≤ respShift μ k t ∧
      (∀ i ∈ Finset.range pr.m, Integrable (fun ω => ∫ b in (-(((k : ℝ) ^ 20) ^ 4))..(((k : ℝ) ^
        20) ^ 4),
          φ ((b - (pr.q - deriv (slopeCost μ) t) * respShift μ k t) / scaleR μ ((k : ℝ) ^ 20) t) *
            dStar μ t ((k ^ 19)) (respShift μ k t) (k ^ 20) pr ω i b) (sampleLaw F)) ∧
      |responseFunctional P (k ^ 19) pr.m (respShift μ k t) pr.q (scaleR μ ((k : ℝ) ^ 20) t)
        (pr.grp .A) (pr.grp .B)
          (pr.price .A) (pr.price .B) φ -
        (1 / (respShift μ k t : ℝ)) * ∑ i ∈ Finset.range pr.m,
          ∫ ω, (∫ b in (-(((k : ℝ) ^ 20) ^ 4))..(((k : ℝ) ^ 20) ^ 4),
            φ ((b - (pr.q - deriv (slopeCost μ) t) * respShift μ k t) / scaleR μ ((k : ℝ) ^ 20) t) *
              dStar μ t ((k ^ 19)) (respShift μ k t) (k ^ 20) pr ω i b) ∂sampleLaw F| ≤
        C * respShift μ k t / scaleW μ ((k : ℝ) ^ 20) t + CD * ((k : ℝ) ^ 20) ^ (-D) := by
  exact @response_sub_sum_dStar_le_of_inputs
    @ae_levelMin_eq
    @resp_units_of_useful
    @groupValue_crude_of_useful
    @responseFunctional_one_of_useful
    F _ hU P _ hP μ hμ h₀ hh₀ hh₀'

end FPPCurvature
