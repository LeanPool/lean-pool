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
public import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Cylinder
public import LeanPool.FPPFluctuations.Curvature.Brownian.Defs.Response
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
import LeanPool.FPPFluctuations.Curvature.Approach.Cylinder.Finw11
import LeanPool.FPPFluctuations.Curvature.Brownian.Layer.Finw08
import LeanPool.FPPFluctuations.Curvature.Identity.Whole.Finw08
import LeanPool.FPPFluctuations.Curvature.Marks.Long.Main
import LeanPool.FPPFluctuations.Curvature.Natural.Swap.Finw08

/-! Tightness of long layered crossings. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

/-- **m:long** (pl:4310–4318): for the combined problem with free terminal, reduction at a slope
`t'` (`|t'| ≤ 5/4`, `g'(t') = q` a tilt of the window, so that h:layer gives attainment),
  and prices of minimum zero on a finite set of starts in `[−W'_N, W'_N]`
(`f y = ⊤` off the starts), outside probability `C n^{−h_e}` all walks of slack `n^{−e} Q'_N` have
(1) cut heights of diameter `≤ n^{−h_e} W'_N` on the cuts in `[N n^{−h_e}, N − N n^{−h_e}]`,
  and (2) a
common edge between times `N/4` and `N/3`. `h_e` depends only on the law and `e`. -/
theorem long_tight (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∀ e : ℝ, 0 < e → ∃ he : ℝ, 0 < he ∧ ∀ ζ : ℝ, 0 < ζ → ζ < 1 / 100 →
    ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 →
    ∀ t' : ℝ, |t'| ≤ 5 / 4 → deriv (slopeCost μ) t' = respTilt μ k t x →
    ∀ m : ℕ, respLayers ζ k ≤ m → m < 2 * respLayers ζ k →
    ∀ f : ℤ → EReal, (∀ y, f y ≠ ⊥) → (∃ y, f y = 0) → {y : ℤ | f y ≠ ⊤}.Finite →
      (∀ y, f y ≠ ⊤ → 0 ≤ f y ∧ |(y : ℝ)| ≤ scaleW μ ((m * k ^ 19 : ℕ) : ℝ) t') →
      P {ω | ¬ ∀ (a b a' b' : ℤ) (π : (latticeGraph 1).Walk (cutSite (k ^ 19) 0 a) (cutSite (k ^ 19)
      m b))
          (π' : (latticeGraph 1).Walk (cutSite (k ^ 19) 0 a') (cutSite (k ^ 19) m b')),
          IsLayeredWalk (k ^ 19) 0 m π → IsLayeredWalk (k ^ 19) 0 m π' →
          pricedCost μ t' (k ^ 19) 0 m f (fun _ => 0) ω π ≤ layeredValue μ t' (k ^ 19) 0 m f (fun _
          => 0) ω +
            ((((k : ℝ) ^ 20) ^ (-e) * scaleR μ ((m * k ^ 19 : ℕ) : ℝ) t' : ℝ) : EReal) →
          pricedCost μ t' (k ^ 19) 0 m f (fun _ => 0) ω π' ≤ layeredValue μ t' (k ^ 19) 0 m f (fun _
          => 0) ω +
            ((((k : ℝ) ^ 20) ^ (-e) * scaleR μ ((m * k ^ 19 : ℕ) : ℝ) t' : ℝ) : EReal) →
          (∀ c : ℤ, ((m * k ^ 19 : ℕ) : ℝ) * ((k : ℝ) ^ 20) ^ (-he) ≤ ((c * (k ^ 19 : ℕ) : ℤ) : ℝ) →
            ((c * (k ^ 19 : ℕ) : ℤ) : ℝ) ≤
              ((m * k ^ 19 : ℕ) : ℝ) - ((m * k ^ 19 : ℕ) : ℝ) * ((k : ℝ) ^ 20) ^ (-he) →
            |((walkCutHeight (k ^ 19) c π - walkCutHeight (k ^ 19) c π' : ℤ) : ℝ)| ≤
              ((k : ℝ) ^ 20) ^ (-he) * scaleW μ ((m * k ^ 19 : ℕ) : ℝ) t') ∧
          ∃ e ∈ walkEdgeSet π, e ∈ walkEdgeSet π' ∧
            ((m * k ^ 19 : ℕ) : ℝ) / 4 ≤ (edgeMidpoint e).1 ∧
            (edgeMidpoint e).1 ≤ ((m * k ^ 19 : ℕ) : ℝ) / 3} ≤
        ENNReal.ofReal (C * ((k : ℝ) ^ 20) ^ (-he)) := by
  exact long_tight_of_inputs
    (h_cylinderTight_of_useful := @cylinderTight_of_useful)
    (h_whole_holdsWOP := @whole_holdsWOP)
    (h_layeredProfile_attain_moments_of_useful := @layeredProfile_attain_moments_of_useful)
    (h_scaleR_growth := @scaleR_growth)
    F hU P hP μ hμ

end FPPCurvature
