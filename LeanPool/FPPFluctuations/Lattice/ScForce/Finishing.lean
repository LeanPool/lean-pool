/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.ScForceCov
public import LeanPool.FPPFluctuations.Lattice.ScWidth.Defs
public import LeanPool.FPPFluctuations.Lattice.ScScale.Defs
public import LeanPool.FPPFluctuations.Lattice.Classical.Bump
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPFluctuations.Lattice.ScForce.Heavy
public import Mathlib.Probability.Moments.Variance
import LeanPool.FPPFluctuations.Lattice.ScTube.Finishing
import LeanPool.FPPFluctuations.Lattice.ScForce
import LeanPool.FPPFluctuations.Lattice.ScMain.Finishing

/-! Unconditional exports for SC-FORCE. -/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

theorem sc_exists_tube_heavy_edges_of_fewHeavy
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ρ : ℝ) (hρ : 0 < ρ)
    (hρ' : ρ < 1 / 2)
    (v : ℝ≥0) (θ c₁ C₁ : ℝ) (hθ : 0 < θ) (hc₁ : 0 < c₁) (hC₁ : 0 < C₁)
    (hfew : ∀ (V : Finset (Vertex 1)) (m : ℕ), 1 ≤ m →
      P {ω | ∃ u ∈ V, ∃ (z : Vertex 1) (γ : (latticeGraph 1).Walk u z), γ.IsPath ∧
        m ≤ γ.length ∧ (heavyCount v ω γ : ℝ) < θ * γ.length} ≤
          ENNReal.ofReal (C₁ * V.card * Real.exp (-(c₁ * m)))) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ t : ℝ, |t| ≤ 2 →
      ∀ n : ℕ, n₀ ≤ n →
        let w := scWidth μ n t (envelopeB μ ρ 1 n t)
        let z := vtx n (round ((n : ℝ) * t))
        ∃ E : Finset (Edge 1), (E.card : ℝ) ≤ C * n * w ∧
          ENNReal.ofReal (1 / 2) ≤ P {ω | c * n ≤
            ∑ e ∈ E, (scHeavyGeodesicEdge v z e).indicator (fun _ => (1 : ℝ)) ω} := by
  exact sc_exists_tube_heavy_edges_of_fewHeavy_of_inputs @sc_tube_of_atom_lt_half F hexp hatom P hP
    μ hμ ρ hρ hρ' v θ c₁ C₁ hθ hc₁ hC₁ hfew

theorem scaleR_mul_envelopeB_pow_three_ge_of_atom_lt_half (F : Measure ℝ≥0)
    [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ρ : ℝ) (hρ : 0 < ρ)
    (hρ' : ρ < 1 / 3) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ t : ℝ, |t| ≤ 2 →
      c * n ≤ scaleR μ n t * envelopeB μ ρ 1 n t ^ 3 := by
  exact scaleR_mul_envelopeB_pow_three_ge_of_atom_lt_half_of_inputs @sc_tube_of_atom_lt_half
    @evariance_passageTime_round_le_envelopeB_of_atom_lt_half F hexp hatom P hP μ hμ ρ hρ hρ'

end FPPLattice
