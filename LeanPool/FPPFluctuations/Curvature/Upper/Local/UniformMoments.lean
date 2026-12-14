/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import LeanPool.FPPFluctuations.Curvature.Upper.Local.Defs
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Curvature.Upper.Record.Defs
public import LeanPool.FPPFluctuations.Lattice.CorChart.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import LeanPool.FPPFluctuations.Curvature.Upper.Local.ShortfallMoments

/-! Uniform moments of the global shortfall in tilted coordinates (pl:1010–1050). -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology

/-- Lemma u:local (pl:1010–1014), per instance: the regime facts (u:wbd), (u:strict) and the
pair-tail profile are explicit premises (record regime: CB-RECORD/CB-FRAME; u:regshape regime
`x = Z = 1`: CB-UPPER, (u:wactual)). -/
theorem upper_local_moments
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hF : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F) (μ : PtNorm 1)
    (hμ : IsTimeConstant P μ) (ρ : ℝ) (hρ : 0 < ρ) (hρ' : ρ < 1 / 2)
    (D X₀ Cw cq κ₀ : ℝ) (hD : 0 < D) (hX₀ : 1 ≤ X₀) (hCw : 0 < Cw) (hcq : 0 < cq) (hκ₀ : 0 < κ₀)
    (H ε : ℝ) (hH : 0 < H) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, ∃ (C : ℝ) (n₁ : ℕ), ∀ (n : ℕ) (Z x t : ℝ) (σ : ℤ), n₁ ≤ n →
      1 ≤ Z → 1 ≤ x → x ≤ X₀ → |t| ≤ 1 → (σ = 0 ∨ σ = 1 ∨ σ = -1) → 0 ≤ σ * t →
      UpperTailProfile P μ ρ D x (fun s => Z * max 1 (((s : ℝ) / n) ^ ((1 - ρ) / 4))) →
      Z ^ 2 * upperWidth μ ρ Z n t ≤ envelopeB μ ρ Z n t ^ 2 →
      cq * envelopeB μ ρ Z n t ≤ upperWidth μ ρ Z n t →
      upperWidth μ ρ Z n t ≤ Cw * n →
      |upperForm μ t (upperSecant μ ρ Z n t) (point (corVtx σ 0 1))| ≤ corVertical μ σ - κ₀ →
      ∀ o : Vertex 1,
        ∫⁻ ω, upperLocalShortfall μ σ n t (envelopeB μ ρ Z n t) (upperWidth μ ρ Z n t)
            (upperSecant μ ρ Z n t) c ε H o ω ^ k ∂P ≤ ENNReal.ofReal C :=
  (upper_local_moments_uniform F hF P hP μ hμ ρ hρ hρ' D X₀ Cw cq κ₀ hD hX₀ hCw hcq hκ₀).imp
    fun _ h => ⟨h.1, h.2 H ε hH hε⟩

end FPPCurvature
