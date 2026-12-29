/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module
-- FROZEN_ANCHOR_PREFIX_BEGIN

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.Distributions.SetBernoulli
import LeanPool.FPPFluctuations.Provider.Lattice.PassageTimeOneThirdOfCurvatureBoundsOfAtomLtHalf
public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Strict
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.PassageTime
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Space.Point
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.Vtx
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.SlopeCost
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.MinWeight

/-! Cube-root passage-time fluctuation bounds under the planar curvature hypotheses. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance

/-- **A-L6D (target 4 as Scott stated it, recommended form)** — A-L6 for every law with an
exponential moment and `ν({τ_*}) < 1/2`; neither (S) nor the gap is assumed (both follow). At a
direction `|t₀| ≤ 1` with upper and lower curvature bounds
`κ v² ≤ g(t₀+v) − g(t₀) − b₀ v ≤ K v²` (`|v| ≤ r`): `sd T(0,(n,[nt₀])) ≍ n^{1/3}` and
`P(|T(0,(n,[nt₀])) − μ(n,[nt₀])| > u n^{1/3}) ≤ C exp(−c min(u^{3/2}, u n^{1/3}))`. -/
theorem passageTime_oneThird_of_curvatureBounds_of_atom_lt_half (F : Measure ℝ≥0)
    [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (t₀ : ℝ) (ht₀ : |t₀| ≤ 1)
    (κ K b₀ r : ℝ) (hκ : 0 < κ) (hr : 0 < r)
    (hG : ∀ v : ℝ, |v| ≤ r →
      κ * v ^ 2 ≤ slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ∧
        slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ≤ K * v ^ 2) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ n₀ : ℕ,
      (∀ n : ℕ, n₀ ≤ n →
        ENNReal.ofReal ((c * (n : ℝ) ^ ((1 : ℝ) / 3)) ^ 2) ≤
            evariance (fun ω => (passageTime ω 0 (vtx n (round ((n : ℝ) * t₀))) : ℝ)) P ∧
          evariance (fun ω => (passageTime ω 0 (vtx n (round ((n : ℝ) * t₀))) : ℝ)) P ≤
            ENNReal.ofReal ((C * (n : ℝ) ^ ((1 : ℝ) / 3)) ^ 2)) ∧
      ∀ n : ℕ, 1 ≤ n → ∀ u : ℝ, 1 ≤ u →
        P {ω | u * (n : ℝ) ^ ((1 : ℝ) / 3) <
            |(passageTime ω 0 (vtx n (round ((n : ℝ) * t₀))) : ℝ) -
              μ.val (point (vtx n (round ((n : ℝ) * t₀))))|} ≤
          ENNReal.ofReal
            (C * Real.exp (-(c * min (u ^ ((3 : ℝ) / 2)) (u * (n : ℝ) ^ ((1 : ℝ) / 3))))) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by
    exact FPPLattice.Provider.passageTime_oneThird_of_curvatureBounds_of_atom_lt_half F hexp
      hatom P hP μ hμ t₀ ht₀ κ K b₀ r hκ hr hG
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end FPPLattice

end
-- FROZEN_ANCHOR_SUFFIX_END
