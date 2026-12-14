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
import LeanPool.FPPFluctuations.Curvature.Brownian.Loc.Localize
import LeanPool.FPPFluctuations.Curvature.Profile.Scale.Finw08
import LeanPool.FPPFluctuations.Curvature.Profile.Cost.Finw08
import LeanPool.FPPFluctuations.Curvature.Profile.Compact.Finw08
import LeanPool.FPPFluctuations.Curvature.Lower.Angle.Finw08

/-! Unconditional exports for CJ-LOC. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology BigOperators

/-- j:loc (pl:3161–3181), for any process with `B(0) = 0` and the window tail of g:holder;
`V_R = min_{|Y| ≤ R} V`, `R ≤ R'` replaces `V_∞` (j:bound, j:out). -/
theorem costField_localize_of_useful
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (C₁ c₁ θ₁ : ℝ) (hC₁ : 0 < C₁) (hc₁ : 0 < c₁) (hθ₁ : 0 < θ₁) (r : ℝ) (hr : 1 ≤ r) :
    ∃ C c θ : ℝ, 0 < C ∧ 0 < c ∧ 0 < θ ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 →
      ∀ {Ω : Type} [MeasurableSpace Ω] (ρ : Measure Ω) [IsProbabilityMeasure ρ]
        (B : Ω → ℤ → ℝ), (∀ i, Measurable fun z => B z i) → (∀ z, B z 0 = 0) →
      (∀ w : ℝ, 1 ≤ w → ∀ v : ℝ, 1 ≤ v →
        ρ {z | ∃ i : ℤ, |(i : ℝ)| ≤ w * scaleW μ ((k : ℝ) ^ 20) t ∧ v * Real.sqrt w < |B z i|} ≤
          ENNReal.ofReal (C₁ * Real.exp (-(c₁ * v ^ θ₁)))) →
      ∀ x : ℝ, |x| ≤ 2 →
      let W := scaleW μ ((k : ℝ) ^ 20) t
      let V := fun (R : ℝ) (z : Config 1 × Ω) => ⨅ i : {i : ℤ // |(i : ℝ)| ≤ R * W},
        (costField μ (k ^ 20) t z.1 i - x * ((i : ℝ) / W) + B z.2 i)
      Integrable (fun ω => |costField μ (k ^ 20) t ω 0| ^ r) P ∧
      ∫ ω, |costField μ (k ^ 20) t ω 0| ^ r ∂P ≤ C ∧
      ∀ R : ℝ, 1 ≤ R →
        Integrable (fun z => |V R z| ^ r) (P.prod ρ) ∧ ∫ z, |V R z| ^ r ∂(P.prod ρ) ≤ C ∧
        ∀ R' : ℝ, R ≤ R' →
          ∫ z, |V R' z - V R z| ^ r ∂(P.prod ρ) ≤ C * Real.exp (-(c * R ^ θ)) ∧
          (P.prod ρ) {z | V R' z < V R z} ≤ ENNReal.ofReal (C * Real.exp (-(c * R ^ θ))) := by
  exact @costField_localize_of_useful_of_inputs
    @tangent_secondDiff_scaleR_powers_of_useful
    @profileE_profileK_bounds_of_useful
    @profile_cost_window_of_useful
    @profile_compact_of_useful
    @dualSlopeCost_hasDerivAt_of_useful
    @exists_abs_deriv_slopeCost_le_of_useful
    F _ hU P _ hP μ hμ C₁ c₁ θ₁ hC₁ hc₁ hθ₁ r hr

end FPPCurvature
