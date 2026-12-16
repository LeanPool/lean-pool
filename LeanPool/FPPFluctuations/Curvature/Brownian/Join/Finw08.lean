/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Brownian.Defs.Response
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.ReducedCost
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Curvature.Brownian.Join.Estimate
import LeanPool.FPPFluctuations.Curvature.Brownian.Tilts.Finw08
import LeanPool.FPPFluctuations.Curvature.Brownian.Repair.Finw08
import LeanPool.FPPFluctuations.Curvature.Profile.Root.Finw08
import LeanPool.FPPFluctuations.Curvature.Profile.Scale.Finw08
import LeanPool.FPPFluctuations.Curvature.Lower.Angle.Finw08

/-! Unconditional exports for CJ-JOIN. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology BigOperators

/-- h:join (pl:3064–3067): the layered and ordinary tilted profiles agree to `n^{1/12}` in every
`L^r`, uniformly over polynomially many heights; `F_{N,q}(y) = corLinearExit 0 N q y` (c:flat). -/
theorem layeredProfile_sub_linearExit_of_useful
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (ζ : ℝ) (hζ : 0 < ζ) (hζ' : ζ < 1 / 100) (B r : ℝ) (hB : 0 < B) (hr : 1 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 →
      ∀ m : ℕ, respLayers ζ k ≤ m → m < 2 * respLayers ζ k → ∀ x : ℝ, |x| ≤ 1 →
      let G := fun (ω : Config 1) (y : ℤ) =>
        |(layeredProfile (k ^ 19) m (respTilt μ k t x) ω y).toReal -
          (corLinearExit 0 ((m * k ^ 19 : ℕ) : ℤ) (respTilt μ k t x) y ω).toReal|
      let Y := ⌊((k : ℝ) ^ 20) ^ B⌋
      Integrable (fun ω => (⨆ y : Finset.Icc (-Y) Y, G ω y) ^ r) P ∧
      ∫ ω, (⨆ y : Finset.Icc (-Y) Y, G ω y) ^ r ∂P ≤
        C * (((k : ℝ) ^ 20) ^ (1 / 12 : ℝ)) ^ r := by
  exact @layeredProfile_sub_linearExit_of_useful_of_inputs
    @respTilt_slope_scales_of_useful
    @layeredTime_sub_passageTime_le_of_useful
    @profile_hits_of_useful
    @profile_flat_of_useful
    @tangent_secondDiff_scaleR_powers_of_useful
    @exists_abs_deriv_slopeCost_le_of_useful
    F _ hU P _ hP μ hμ ζ hζ hζ' B r hB hr

end FPPCurvature
