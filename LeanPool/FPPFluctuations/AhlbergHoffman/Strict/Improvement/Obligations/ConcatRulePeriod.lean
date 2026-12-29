/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.World
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ConcatRulePeriodAux

/-!
# Patch concatenation: the period cost and the period excess

Source: Part V, Definition 3.2 and Section 3.3. The cost of the period between the first cuts at
levels `i` and `i + 1` (`roadPeriodCost`, field `finite_period_mean`)
and the period excess `Q_n(γ[i, i+1])` (`periodExcess`, the integrand of `periodMean`) of the
concatenated road, pathwise.
The first cut at integer level `i` is the start `S (i m)` of patch `i m` (`concatRule_clock`; the
clock at `S (i m)` is
`i`), the walk point there is `i m z`, and the occurrence weights between `S (i m)` and `S ((i + 1)
m)` are those of the
patches `i m, …, (i+1) m - 1`, whose costs in `ω` are `walkCost (ω ∘ edgeShift (j z)) (γ (ω ∘
edgeShift (j z)))`
(`Bridge.walkCost_comp_edgeShift`). Hence the period cost is the sum of these `m` patch costs and
the period excess is that
sum minus `tilt n · h(m z)`.
Uses: `concatRule_clock`.

Description of the concatenated rule (`hrule`, common to all the pieces `concatRule_*`). `γ ω` is
the patch from `0` to
`z ≠ 0` read in the configuration `ω`; the patch `k ∈ ℤ` of the road in `ω` is the walk `γ (ω ∘
edgeShift (k z))`,
translated by `k z`, so that it runs from `k z` to `(k+1) z` and pays the weights of `ω`. Writing
`L_k` for its (positive)
length, the road has occurrence labels `S k` (`S 0 = 0`, `S (k+1) = S k + L_k`) at the start of
patch `k`, visits
`k z + (γ …).getVert j` at label `S k + j`, and gives each edge occurrence an equal share of the
nominal interval
`[k/m, (k+1)/m]` (nominal level `(k + (u - S k)/L_k)/m` at the occurrence coordinate `u`). These
conditions determine the
rule uniquely, so a piece quantified over every `rule` satisfying `hrule` is not vacuous
(`concatRule_exists`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The period cost is the sum of the `m` patch costs and the period excess subtracts `tilt n · h(m
z)`.
-/
theorem concatRule_period (n : ℕ+) (h : Plane →L[ℝ] ℝ)
    (m : ℕ) (hm : 1 ≤ m) (z : ℤ × ℤ) (hz : z ≠ 0)
    (γ : Config → grid.Walk 0 z)
    (rule : Config → ParametrizedWalk)
    (hrule : ∀ ω : Config, ∃ S : ℤ → ℤ, S 0 = 0 ∧
      (∀ k : ℤ, S (k + 1) = S k + ((γ (ω ∘ Bridge.edgeShift (k • z))).length : ℤ)) ∧
      (∀ (k : ℤ) (j : ℕ), j ≤ (γ (ω ∘ Bridge.edgeShift (k • z))).length →
        (rule ω).val.1 (S k + j) = k • z + (γ (ω ∘ Bridge.edgeShift (k • z))).getVert j) ∧
      (∀ (k : ℤ) (u : ℝ), (S k : ℝ) ≤ u → u ≤ (S (k + 1) : ℝ) →
        (rule ω).val.2 u =
          ((k : ℝ) + (u - S k) / ((γ (ω ∘ Bridge.edgeShift (k • z))).length : ℝ)) / m)) :
    ∀ (ω : Config) (i : ℤ),
      roadPeriodCost ω (rule ω) i =
        ∑ j ∈ Finset.Ico (i * m) ((i + 1) * m),
          ((walkCost (ω ∘ Bridge.edgeShift (j • z)) (γ (ω ∘ Bridge.edgeShift (j • z))) : ℝ≥0) : ℝ) ∧
      periodExcess h n ω (rule ω) i =
        (∑ j ∈ Finset.Ico (i * m) ((i + 1) * m),
          ((walkCost (ω ∘ Bridge.edgeShift (j • z)) (γ (ω ∘ Bridge.edgeShift (j • z))) : ℝ≥0) : ℝ))
            -
          tilt n * h ((m : ℝ) • toPlane z) := by
  intro ω i
  exact ConcatRulePeriodAux.period_main n h m hm z hz γ rule hrule ω i

end AhlbergHoffman.Strict.Improvement
