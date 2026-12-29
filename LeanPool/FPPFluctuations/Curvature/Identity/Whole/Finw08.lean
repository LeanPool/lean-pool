/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Sites
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.Predicates
import LeanPool.FPPFluctuations.Curvature.Identity.Whole.Main
import LeanPool.FPPFluctuations.Curvature.Identity.One.Finw08
import LeanPool.FPPFluctuations.Curvature.Identity.Contract.Finw08
import LeanPool.FPPFluctuations.Curvature.Profile.Scale.Finw08
import LeanPool.FPPFluctuations.Curvature.Lower.Angle.Finw08
import LeanPool.FPPFluctuations.Curvature.Identity.Whole.Unprimed

/-! Unconditional exports for CG-WHOLE. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology BigOperators

/-- **Proposition l:whole** (pl:3746–3767), in the units of an arbitrary slope `t'` with
`|t'| ≤ 5/4` (the source's `t_q`; `q = g'(t')`): w.o.p., on every interval of whole layers
`[a, b) ⊆ [0, N]`, from every start `|y| ≤ n³` at the initial cut, for every `s₀ ∈ [L, (b − a)L]`,
every walk to the terminal cut of slack `(log n)^{A₀} Q'_{s₀}` over the free-terminal minimum
has, on every portion between cuts at time distance `s ≥ s₀`, `|P'(w)| ≤ P_* W'_s` and
`|A'(π)| ≤ P_* Q'_s`; for `s₀ = L`, every visit in the closed strip of a layer `c` is within
`P_* W'_L` of the line of slope `t'` through the walk's site on cut `c` (pl:3755, 3761: the
layer's starting line); and every visit is within `P_* W'_{(b−a)L}` of the line of slope `t'`
through the start (pl:3759, the split of the whole walk at the full scale). -/
theorem whole_holdsWOP
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (A₀ : ℝ) (hA₀ : 0 < A₀) (ζ : ℝ) (_hζ : 0 < ζ)
    (hζ' : ζ < 1 / 100) :
       ∃ Cp Bp : ℝ, 0 < Cp ∧ 0 < Bp ∧
      HoldsWOP P (fun q : {q : ℕ × ℝ // 2 ≤ q.1 ∧ |q.2| ≤ 5 / 4} => q.val.1 ^ 20) fun q =>
        {ω | ∀ (a b : ℤ), 0 ≤ a → a < b →
          (b * (q.val.1 ^ 19) : ℝ) ≤ 2 * respLayers ζ q.val.1 * (q.val.1 ^ 19) →
          ∀ y : ℤ, |(y : ℝ)| ≤ ((q.val.1 : ℝ) ^ 20) ^ 3 →
          ∀ s₀ : ℝ, ((q.val.1 : ℝ) ^ 19) ≤ s₀ → s₀ ≤ (b - a) * (q.val.1 ^ 19) →
          ∀ (w : ℤ) (π : (latticeGraph 1).Walk (cutSite ((q.val.1 ^ 19)) a y)
              (cutSite ((q.val.1 ^ 19)) b w)), IsLayeredWalk ((q.val.1 ^ 19)) a b π →
            (∀ (w' : ℤ) (π' : (latticeGraph 1).Walk (cutSite ((q.val.1 ^ 19)) a y)
                (cutSite ((q.val.1 ^ 19)) b w')), IsLayeredWalk ((q.val.1 ^ 19)) a b π' →
              reducedCost μ q.val.2 (deriv (slopeCost μ) q.val.2) ω π ≤
                reducedCost μ q.val.2 (deriv (slopeCost μ) q.val.2) ω π' +
                  Real.log ((q.val.1 : ℝ) ^ 20) ^ A₀ * scaleR μ s₀ q.val.2) →
            (∀ i j : ℕ, i ≤ j → j ≤ π.length →
              (π.getVert i).1 ∈ Set.range (fun c : ℤ => c * ((q.val.1 : ℤ) ^ 19)) →
              (π.getVert j).1 ∈ Set.range (fun c : ℤ => c * ((q.val.1 : ℤ) ^ 19)) →
              s₀ ≤ ((π.getVert j).1 - (π.getVert i).1 : ℤ) →
                |lineOffset q.val.2 0 (π.getVert j - π.getVert i)| ≤
                    Cp * Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp *
                      scaleW μ (((π.getVert j).1 - (π.getVert i).1 : ℤ) : ℝ) q.val.2 ∧
                |segmentReduced μ q.val.2 ω π i j| ≤
                    Cp * Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp *
                      scaleR μ (((π.getVert j).1 - (π.getVert i).1 : ℤ) : ℝ) q.val.2) ∧
            (s₀ = (q.val.1 ^ 19) → ∀ c : ℤ, a ≤ c → c < b → ∀ x ∈ π.support,
              c * ((q.val.1 : ℤ) ^ 19) ≤ x.1 → x.1 ≤ (c + 1) * ((q.val.1 : ℤ) ^ 19) →
              |lineOffset q.val.2 0 (x - cutSite ((q.val.1 ^ 19)) c (walkCutHeight
                  ((q.val.1 ^ 19)) c π))|
              ≤
                Cp * Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp * scaleW μ ((q.val.1 ^ 19)) q.val.2) ∧
            (∀ x ∈ π.support,
              |lineOffset q.val.2 ((y : ℝ) - q.val.2 * (a * (q.val.1 ^ 19))) x| ≤
                Cp * Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp *
                  scaleW μ ((b - a) * (q.val.1 ^ 19)) q.val.2)} := by
  exact @whole_holdsWOP_of_inputs
    @intervalZ_tail
    @displacement_iterate
    @profileE_profileK_bounds_of_useful
    @strictConvex_timeConstant_of_useful
    F _ hU P _ hP μ hμ A₀ hA₀ ζ _hζ hζ'

/-- (CG-WHOLE) Last sentence of l:whole (pl:3755, 3763–3767): in the units of `t` at lengths at
most `n`, for slopes `t'` with `|t' − t| ≤ C₀ u_n` (h:tilts). -/
theorem whole_unprimed_holdsWOP
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (A₀ C₀ : ℝ) (hA₀ : 0 < A₀) (hC₀ : 0 < C₀) (ζ : ℝ)
    (hζ : 0 < ζ) (hζ' : ζ < 1 / 100) :
       ∃ Cp Bp : ℝ, 0 < Cp ∧ 0 < Bp ∧
      HoldsWOP P (fun q : {q : ℕ × ℝ × ℝ // 2 ≤ q.1 ∧ |q.2.1| ≤ 1 ∧
          |q.2.2 - q.2.1| ≤ C₀ * scaleU μ ((q.1 : ℝ) ^ 20) q.2.1} => q.val.1 ^ 20) fun q =>
        {ω | ∀ (a b : ℤ), 0 ≤ a → a < b →
          (b * (q.val.1 ^ 19) : ℝ) ≤ 2 * respLayers ζ q.val.1 * (q.val.1 ^ 19) →
          ∀ y : ℤ, |(y : ℝ)| ≤ ((q.val.1 : ℝ) ^ 20) ^ 3 →
          ∀ s₀ : ℝ, ((q.val.1 : ℝ) ^ 19) ≤ s₀ → s₀ ≤ (b - a) * (q.val.1 ^ 19) →
          ∀ (w : ℤ) (π : (latticeGraph 1).Walk (cutSite ((q.val.1 ^ 19)) a y)
              (cutSite ((q.val.1 ^ 19)) b w)), IsLayeredWalk ((q.val.1 ^ 19)) a b π →
            (∀ (w' : ℤ) (π' : (latticeGraph 1).Walk (cutSite ((q.val.1 ^ 19)) a y)
                (cutSite ((q.val.1 ^ 19)) b w')), IsLayeredWalk ((q.val.1 ^ 19)) a b π' →
              reducedCost μ q.val.2.2 (deriv (slopeCost μ) q.val.2.2) ω π ≤
                reducedCost μ q.val.2.2 (deriv (slopeCost μ) q.val.2.2) ω π' +
                  Real.log ((q.val.1 : ℝ) ^ 20) ^ A₀ * scaleR μ s₀ q.val.2.2) →
            ∀ i j : ℕ, i ≤ j → j ≤ π.length →
              (π.getVert i).1 ∈ Set.range (fun c : ℤ => c * ((q.val.1 : ℤ) ^ 19)) →
              (π.getVert j).1 ∈ Set.range (fun c : ℤ => c * ((q.val.1 : ℤ) ^ 19)) →
              s₀ ≤ ((π.getVert j).1 - (π.getVert i).1 : ℤ) →
              (((π.getVert j).1 - (π.getVert i).1 : ℤ) : ℝ) ≤ q.val.1 ^ 20 →
                |lineOffset q.val.2.1 0 (π.getVert j - π.getVert i)| ≤
                    Cp * Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp *
                      scaleW μ (((π.getVert j).1 - (π.getVert i).1 : ℤ) : ℝ) q.val.2.1 ∧
                |segmentReduced μ q.val.2.1 ω π i j| ≤
                    Cp * Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp *
                      scaleR μ (((π.getVert j).1 - (π.getVert i).1 : ℤ) : ℝ) q.val.2.1} := by
  exact @whole_unprimed_holdsWOP_of_inputs
    @intervalZ_tail
    @displacement_iterate
    @profileE_profileK_bounds_of_useful
    @strictConvex_timeConstant_of_useful
    @tangent_secondDiff_scaleR_powers_of_useful
    F _ hU P _ hP μ hμ A₀ C₀ hA₀ hC₀ ζ hζ hζ'

end FPPCurvature
