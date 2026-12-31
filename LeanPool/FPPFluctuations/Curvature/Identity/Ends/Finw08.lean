/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.Predicates
public import LeanPool.FPPFluctuations.Lattice.Strip.Defs
import LeanPool.FPPFluctuations.Curvature.Identity.Ends.Main
import LeanPool.FPPFluctuations.Curvature.Profile.Compact.Finw08
import LeanPool.FPPFluctuations.Curvature.Identity.One.Finw08

/-! Unconditional exports for CG-ENDS. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology BigOperators

/-- **l:ends** (pl:3740–3744): w.o.p. every site of `[−n⁴, n⁴]²` in either layer copy connects from
the initial face and to the final face of its layer, at the rounded heights on its slope-`t` line,
with reduced cost `≤ P_* Q_L` and offset `≤ P_* W_L`. Fixed modifications enter through
measure-preserving maps to `P` and `HoldsWOP.biInter_finset`. -/
theorem layerEnds_holdsWOP
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ Cp Bp : ℝ, 0 < Cp ∧ 0 < Bp ∧
      HoldsWOP P (fun q : {q : ℕ × ℝ // 2 ≤ q.1 ∧ |q.2| ≤ 5 / 4} => q.val.1 ^ 20) fun q =>
        {ω | ∀ (i : ℤ) (v : Vertex 1), |(v.1 : ℝ)| ≤ ((q.val.1 : ℝ) ^ 20) ^ 4 →
          |(v.2 0 : ℝ)| ≤ ((q.val.1 : ℝ) ^ 20) ^ 4 →
          i * ((q.val.1 : ℤ) ^ 19) ≤ v.1 → v.1 ≤ (i + 1) * ((q.val.1 : ℤ) ^ 19) →
          (∃ π : (latticeGraph 1).Walk
              (cutSite ((q.val.1 ^ 19)) i (round ((v.2 0 : ℝ) - q.val.2 * (v.1 - i *
                  (q.val.1 ^ 19))))) v,
            IsLayeredWalk ((q.val.1 ^ 19)) i (i + 1) π ∧
            reducedCost μ q.val.2 (deriv (slopeCost μ) q.val.2) ω π ≤
              Cp * Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp * scaleR μ ((q.val.1 ^ 19)) q.val.2 ∧
            ∀ x ∈ π.support, |lineOffset q.val.2 ((v.2 0 : ℝ) - q.val.2 * v.1) x| ≤
              Cp * Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp * scaleW μ ((q.val.1 ^ 19)) q.val.2) ∧
          (∃ π : (latticeGraph 1).Walk v
              (cutSite ((q.val.1 ^ 19)) (i + 1)
                (round ((v.2 0 : ℝ) + q.val.2 * ((i + 1) * (q.val.1 ^ 19) - v.1)))),
            IsLayeredWalk ((q.val.1 ^ 19)) i (i + 1) π ∧
            reducedCost μ q.val.2 (deriv (slopeCost μ) q.val.2) ω π ≤
              Cp * Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp * scaleR μ ((q.val.1 ^ 19)) q.val.2 ∧
            ∀ x ∈ π.support, |lineOffset q.val.2 ((v.2 0 : ℝ) - q.val.2 * v.1) x| ≤
              Cp * Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp * scaleW μ ((q.val.1 ^ 19)) q.val.2)} := by
  exact @layerEnds_holdsWOP_of_inputs
    @profile_compact_of_useful
    @intervalZ_tail
    F _ hU P _ hP μ hμ

end FPPCurvature
