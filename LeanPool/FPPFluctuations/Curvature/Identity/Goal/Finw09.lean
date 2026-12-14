/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Sites
import LeanPool.FPPFluctuations.Curvature.Brownian.Crude.Finw08
import LeanPool.FPPFluctuations.Curvature.Brownian.Tilts.Finw08
import LeanPool.FPPFluctuations.Curvature.Identity.Attain.Finw08
import LeanPool.FPPFluctuations.Curvature.Identity.Attain.SiteMeasurable
import LeanPool.FPPFluctuations.Curvature.Identity.Goal.Response
import LeanPool.FPPFluctuations.Curvature.Identity.Tel.Measurable

/-! Unconditional exports for CG-GOAL. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology BigOperators

/-- **Deduction of (R)** from i:sumX, i:sumY, i:mass, i:exchange (pl:3522–3545), conditional on the
four contract statements (`sumX_bound_of_useful`, `sumY_bound_of_useful`, `mass_bound_of_useful`,
`exchange_identity_of_useful`). The conclusion is VERBATIM the body of F2's
`response_formula_of_useful` (PL-F2), which only CX-RESP states and proves. -/
theorem response_formula_of_inputs (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (hsumX :
      ∃ h₁ : ℝ, 0 < h₁ ∧ ∀ h₀ : ℝ, 0 < h₀ → h₀ < h₁ → ∃ B₁ : ℝ, ∀ B₀ : ℝ, B₁ ≤ B₀ →
        ∃ c₁ C : ℝ, 0 < c₁ ∧ 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1
        → ∀ pr : LayerProblem,
        pr.q = respTilt μ k t x →
        respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 * respLayers (h₀ / 100) k →
        (∀ J, (pr.grp J).Nonempty) →
        (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((k : ℝ) ^ 20) t)
        →
        (∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B,
          ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) →
        (∀ J, ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) → (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0) →
        ∀ φ : ℝ → ℝ, (∀ c, |φ c| ≤ 1) → LipschitzWith 1 φ →
        |responseFunctional P (k ^ 19) pr.m (respShift μ k t) pr.q (scaleR μ ((k : ℝ) ^ 20) t)
        (pr.grp .A) (pr.grp .B)
            (pr.price .A) (pr.price .B) φ -
          ∑ o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m,
            ∫ ω, siteX μ t (k ^ 19) (respShift μ k t) (k ^ 20) pr (lagWindow μ t B₀ (k ^ 20) (k ^
            19)) ω o * φ (levelGap μ t (k ^ 19) pr (primaryField ω) / scaleR μ ((k : ℝ) ^ 20) t)
            ∂sampleLaw F| ≤
          C * ((k : ℝ) ^ 20) ^ (-c₁))
    (hsumY :
      ∃ h₁ : ℝ, 0 < h₁ ∧ ∀ h₀ : ℝ, 0 < h₀ → h₀ < h₁ → ∃ B₁ : ℝ, ∀ B₀ : ℝ, B₁ ≤ B₀ →
        ∃ c₁ C : ℝ, 0 < c₁ ∧ 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1
        → ∀ pr : LayerProblem,
        pr.q = respTilt μ k t x →
        respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 * respLayers (h₀ / 100) k →
        (∀ J, (pr.grp J).Nonempty) →
        (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((k : ℝ) ^ 20) t)
        →
        (∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B,
          ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) →
        (∀ J, ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) → (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0) →
        ∀ φ : ℝ → ℝ, (∀ c, |φ c| ≤ 1) → LipschitzWith 1 φ →
        |(∫ ω, φ (levelGap μ t (k ^ 19) pr (primaryField ω) / scaleR μ ((k : ℝ) ^ 20) t) ∂sampleLaw
        F) -
          ∑ o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m,
            ∫ ω, siteY μ t (k ^ 19) (respShift μ k t) pr ω o * φ (levelGap μ t (k ^ 19) pr
            (primaryField ω) / scaleR μ ((k : ℝ) ^ 20) t) ∂sampleLaw F| ≤
          C * ((k : ℝ) ^ 20) ^ (-c₁))
    (hmass :
      ∃ h₁ : ℝ, 0 < h₁ ∧ ∀ h₀ : ℝ, 0 < h₀ → h₀ < h₁ → ∃ B₁ : ℝ, ∀ B₀ : ℝ, B₁ ≤ B₀ →
        ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ,
        |x| ≤ 1 → ∀ pr : LayerProblem,
        pr.q = respTilt μ k t x →
        respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 * respLayers (h₀ / 100) k →
        (∀ J, (pr.grp J).Nonempty) →
        (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((k : ℝ) ^ 20) t)
        →
        (∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B,
          ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) →
        (∀ J, ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) → (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0) →
        (∀ o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m,
          Integrable (fun ω => siteLambda μ t (k ^ 19) (respShift μ k t) (k ^ 20) pr (lagWindow μ t
          B₀ (k ^ 20) (k ^ 19)) ω o) (sampleLaw F)) ∧
        ∑ o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m,
            ∫ ω, siteLambda μ t (k ^ 19) (respShift μ k t) (k ^ 20) pr (lagWindow μ t B₀ (k ^ 20) (k
            ^ 19)) ω o ∂sampleLaw F ≤
          C * ((k : ℝ) ^ 20) ^ ε)
    (hexch :
      ∃ h₁ : ℝ, 0 < h₁ ∧ ∀ h₀ : ℝ, 0 < h₀ → h₀ < h₁ → ∃ B₁ : ℝ, ∀ B₀ : ℝ, B₁ ≤ B₀ →
        ∃ c₂ C : ℝ, 0 < c₂ ∧ 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1
        → ∀ pr : LayerProblem,
        pr.q = respTilt μ k t x →
        respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 * respLayers (h₀ / 100) k →
        (∀ J, (pr.grp J).Nonempty) →
        (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((k : ℝ) ^ 20) t)
        →
        (∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B,
          ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) →
        (∀ J, ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) → (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0) →
        ∀ φ : ℝ → ℝ, (∀ c, |φ c| ≤ 1) → LipschitzWith 1 φ →
        |∑ o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m, ∑ o' ∈ siteSet h₀ (k ^ 20) (k ^
        19) (respShift μ k t) (respLayers (h₀ / 100) k),
          ∫ x, φ (levelGap μ t (k ^ 19) pr (primaryField (sampleOf false x)) / scaleR μ ((k : ℝ) ^
          20) t) *
            (siteX μ t (k ^ 19) (respShift μ k t) (k ^ 20) pr (lagWindow μ t B₀ (k ^ 20) (k ^ 19))
            (sampleOf false x) o *
                siteY μ t (k ^ 19) (respShift μ k t) (refProblem μ t (h₀ / 100) k) (sampleOf true x)
                o' -
              siteY μ t (k ^ 19) (respShift μ k t) pr (sampleOf false x) o *
                siteX μ t (k ^ 19) (respShift μ k t) (k ^ 20) (refProblem μ t (h₀ / 100) k)
                (lagWindow μ t B₀ (k ^ 20) (k ^ 19)) (sampleOf true x) o') ∂pairLaw F| ≤
          C * ((k : ℝ) ^ 20) ^ (-c₂)) :
    ∃ ζ a θ C : ℝ, 0 < ζ ∧ ζ < 1 / 100 ∧ 0 < a ∧ 0 < θ ∧ 0 < C ∧ ∃ k₀ : ℕ,
      ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → 1 ≤ respShift μ k t ∧ ∃ κ : ℝ,
      ∀ m : ℕ, respLayers ζ k ≤ m → m < 2 * respLayers ζ k → ∀ x : ℝ, |x| ≤ 1 →
      ∀ IA IB : Finset ℤ, IA.Nonempty → IB.Nonempty →
      (∀ y ∈ IA ∪ IB, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ a * scaleW μ ((k : ℝ) ^ 20) t) →
      (∀ y ∈ IA, ∀ y' ∈ IB,
        ((k : ℝ) ^ 20) ^ (-a) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) →
      ∀ fA fB : ℤ → ℝ, ∀ φ : ℝ → ℝ, (∀ c, |φ c| ≤ 1) → LipschitzWith 1 φ →
      |responseFunctional P (k ^ 19) m (respShift μ k t) (respTilt μ k t x)
          (scaleR μ ((k : ℝ) ^ 20) t) IA IB fA fB φ -
        κ * ∫ ω, φ ((groupValue (k ^ 19) m (respTilt μ k t x) IA fA 0 ω -
            groupValue (k ^ 19) m (respTilt μ k t x) IB fB 0 ω) /
              scaleR μ ((k : ℝ) ^ 20) t) ∂P| ≤
        C * ((k : ℝ) ^ 20) ^ (-θ) := by
  exact @response_formula_of_inputs_of_inputs
    @ae_levelMin_eq
    @measurable_siteX
    @measurable_siteY
    @groupValue_crude_of_useful
    @resp_units_of_useful
    F _ hU P _ hP μ hμ hsumX hsumY hmass hexch

/-- (CG-GOAL) The reference problem satisfies the data hypotheses of the four contracts
(finding G1a-SF9; pl:3531): `q = p = respTilt μ k t 0`, `m = M`, singletons `0, ⌊W⌋` in the window
and spaced by at least `n^{−a} W`, prices `0`. From CJ-TILTS `resp_units_of_useful`
(`W ≥ c n^{1/2}`). -/
theorem refProblem_data (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (h₀ : ℝ) (hh₀ : 0 < h₀) (hh₀' : h₀ < 1 / 10000) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 →
      (refProblem μ t (h₀ / 100) k).q = respTilt μ k t 0 ∧
      respLayers (h₀ / 100) k ≤ (refProblem μ t (h₀ / 100) k).m ∧
      (refProblem μ t (h₀ / 100) k).m < 2 * respLayers (h₀ / 100) k ∧
      (∀ J, ((refProblem μ t (h₀ / 100) k).grp J).Nonempty) ∧
      (∀ J, ∀ y ∈ (refProblem μ t (h₀ / 100) k).grp J,
        |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((k : ℝ) ^ 20) t) ∧
      (∀ y ∈ (refProblem μ t (h₀ / 100) k).grp .A, ∀ y' ∈ (refProblem μ t (h₀ / 100) k).grp .B,
        ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) ∧
      (∀ J, ∀ y ∈ (refProblem μ t (h₀ / 100) k).grp J, 0 ≤ (refProblem μ t (h₀ / 100) k).price J y)
      ∧
      (∀ J, ∃ y ∈ (refProblem μ t (h₀ / 100) k).grp J, (refProblem μ t (h₀ / 100) k).price J y = 0)
      := by
  exact @refProblem_data_of_inputs
    @resp_units_of_useful
    F _ hU P _ hP μ hμ h₀ hh₀ hh₀'

end FPPCurvature
