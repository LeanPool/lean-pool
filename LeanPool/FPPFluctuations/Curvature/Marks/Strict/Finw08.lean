/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Options
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
public import LeanPool.FPPFluctuations.Curvature.Brownian.Defs.Response
import LeanPool.FPPFluctuations.Curvature.Marks.Strict.Main
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Finw08
import LeanPool.FPPFluctuations.Curvature.Identity.Freq.Finw08
import LeanPool.FPPFluctuations.Curvature.Profile.Scale.Finw08
import LeanPool.FPPFluctuations.Curvature.Identity.Attain.Finw08
import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Useful
import LeanPool.FPPFluctuations.Curvature.Natural.Swap.Finw08

/-! Unconditional exports for CM-STRICT. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology BigOperators

/-- **m:strict and m:lag** (pl:4269–4275): w.o.p., for every layer `i` and every lag `b` at which
all
comparisons at cuts `i, i + 1` are strict (finding G2a-SF6), `D_i^*(b) ≠ 0` forces `i ≥ 1`, a finite
cutoff `z` with `|z| ≤ 2n²`, the three bounds (m:lag), and edge-disjointness of ANY two ordinary
minimizing prefixes to `(i, z)` (class `A`) and `(i, z + 1)` (class `B`). -/
theorem strict_labels
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (h₀ : ℝ) (hh₀ : 0 < h₀) (hh₀' : h₀ < 1 / 10000) :
    ∃ B' : ℝ, 0 < B' ∧ ∀ D : ℝ, 0 < D → ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ,
      ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀ pr : LayerProblem,
      pr.q = respTilt μ k t x →
      respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 * respLayers (h₀ / 100) k →
      (∀ J, (pr.grp J).Nonempty) →
      (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((k : ℝ) ^ 20) t) →
      (∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B,
        ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) →
      (∀ J, ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) → (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0) →
      ∃ G : Set RSample, MeasurableSet G ∧
        sampleLaw F Gᶜ ≤ ENNReal.ofReal (C * ((k : ℝ) ^ 20) ^ (-D)) ∧ ∀ ω ∈ G,
        ∀ i : ℕ, i < pr.m → ∀ b : ℝ,
          (∀ y : ℤ, arrival μ t (k ^ 19) pr .A (primaryField ω) i y ≠
            arrival μ t (k ^ 19) pr .B (primaryField ω) i y + (b : EReal)) →
          (∀ y : ℤ, arrival μ t (k ^ 19) pr .A (primaryField ω) (i + 1) y ≠
            arrival μ t (k ^ 19) pr .B (primaryField ω) (i + 1) y + (b : EReal)) →
          dStar μ t (k ^ 19) (respShift μ k t) (k ^ 20) pr ω i b ≠ 0 →
          1 ≤ i ∧ ∃ z : ℤ, cutoff μ t (k ^ 19) pr (primaryField ω) i b = ((z : ℝ) : EReal) ∧
            |(z : ℝ)| ≤ 2 * ((k : ℝ) ^ 20) ^ 2 ∧
            |b - levelGap μ t (k ^ 19) pr (primaryField ω)| ≤ Real.log ((k : ℝ) ^ 20) ^ B' * scaleR
            μ ((k : ℝ) ^ 19) t ∧
            arrival μ t (k ^ 19) pr .A (primaryField ω) i z + continuation μ t (k ^ 19) pr
            (primaryField ω) i z ≤
              levelMin μ t (k ^ 19) pr .A (primaryField ω) + ((Real.log ((k : ℝ) ^ 20) ^ B' * scaleR
              μ ((k : ℝ) ^ 19) t : ℝ) : EReal) ∧
            arrival μ t (k ^ 19) pr .B (primaryField ω) i (z + 1) +
                continuation μ t (k ^ 19) pr (primaryField ω) i (z + 1) ≤
              levelMin μ t (k ^ 19) pr .B (primaryField ω) + ((Real.log ((k : ℝ) ^ 20) ^ B' * scaleR
              μ ((k : ℝ) ^ 19) t : ℝ) : EReal) ∧
            ∀ (a a' : ℤ) (πA : (latticeGraph 1).Walk (cutSite (k ^ 19) 0 a) (cutSite (k ^ 19) i z))
              (πB : (latticeGraph 1).Walk (cutSite (k ^ 19) 0 a') (cutSite (k ^ 19) i (z + 1))),
              IsLayeredWalk (k ^ 19) 0 i πA → IsLayeredWalk (k ^ 19) 0 i πB →
              arrival μ t (k ^ 19) pr .A (primaryField ω) 0 a +
                  ((kernelCost μ t (primaryField ω) πA : ℝ) : EReal) =
                arrival μ t (k ^ 19) pr .A (primaryField ω) i z →
              arrival μ t (k ^ 19) pr .B (primaryField ω) 0 a' +
                  ((kernelCost μ t (primaryField ω) πB : ℝ) : EReal) =
                arrival μ t (k ^ 19) pr .B (primaryField ω) i (z + 1) →
              ∀ e ∈ πA.edges, e ∉ πB.edges := by
  exact @strict_labels_of_inputs
    @optionMin_near_levelMin
    @lagValues_near_lagMin
    @optionWalk_repair
    @continuation_shift_near
    @intervalZ_tail_and_freq
    @tangent_secondDiff_scaleR_powers_of_useful
    @ae_levelMin_eq
    @kernelPrice_eq_tangentLine
    @profileE_profileK_bounds_of_useful
    @scaleR_growth
    F _ hU P _ hP μ hμ h₀ hh₀ hh₀'

end FPPCurvature
