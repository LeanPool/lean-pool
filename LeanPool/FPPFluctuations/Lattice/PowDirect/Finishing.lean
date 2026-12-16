/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowDirect
public import LeanPool.FPPFluctuations.Lattice.PowPinCore
public import LeanPool.FPPFluctuations.Lattice.ScScale.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.PassageTime
import LeanPool.FPPFluctuations.Lattice.PowDirect.FirstForward
import LeanPool.FPPFluctuations.Lattice.ScForce.Finishing
import LeanPool.FPPFluctuations.Lattice.PowDirect.FreeDirection

/-! Unconditional exports for POW-DIRECT-c. -/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

theorem pow_exists_forwardAt_goodEvent
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (K : ℕ) (A : ℝ) (hA : 0 < A) (a : ℝ) (ha : 0 < a) (ha₁ : a < 1) :
    ∃ η : ℝ, 0 < η ∧ ∀ q : ℝ, 0 < q → ∃ n₀ : ℕ, 2 ≤ n₀ ∧
      ∀ n : ℕ, n₀ ≤ n →
      ∃ G : Set (Config 1), MeasurableSet G ∧ P Gᶜ ≤ ENNReal.ofReal ((n : ℝ) ^ (-q)) ∧
      ∀ (t p : ℝ), |t| ≤ 3 / 2 → |p - deriv (slopeCost μ) t| ≤ η →
      ∀ ψ : ℤ → ℝ, (∀ a b : ℤ, |ψ a - ψ b| ≤ η * |(a : ℝ) - b|) →
      ∀ (ω : Config 1), ω ∈ G → ∀ (k y : ℤ), |(k : ℝ)| ≤ n →
      ∀ (γ : (latticeGraph 1).Walk (vtx 0 k) (vtx n y)),
        PowNearTerminal n ω (fun a => -p * a + ψ a) k y γ 3 →
        ∀ j : ℕ, j ≤ γ.length →
          PowRegularFrom μ n (γ.getVert j) K A a ((powFirstMove a n : ℝ) / 100) ω →
          PowForwardAt γ j (powFirstMove a n) := by
  exact pow_exists_forwardAt_goodEvent_of_inputs @scaleR_mul_envelopeB_pow_three_ge_of_atom_lt_half
    F hexp hatom P hP μ hμ K A hA a ha ha₁

theorem pow_measure_wrong_free_direction_le_of_atom_lt_half
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ε : ℝ) (hε : 0 < ε) :
    ∃ D C : ℝ, 0 < D ∧ 0 < C ∧ ∀ q : ℝ, 0 < q → ∃ Cq : ℝ, 0 < Cq ∧
      ∀ z : Vertex 1, z ≠ 0 →
      P {ω | ∃ γ : (latticeGraph 1).Walk 0 z, γ.IsPath ∧ walkCost ω γ = passageTime ω 0 z ∧
        ∃ i j : ℕ, i < j ∧ j ≤ γ.length ∧
          let d := point (γ.getVert j) - point (γ.getVert i)
          C * (Real.log (2 + ‖point z‖)) ^ D ≤ ‖d‖ ∧
          ε < ‖‖d‖⁻¹ • d - ‖point z‖⁻¹ • point z‖} ≤
        ENNReal.ofReal (Cq * ‖point z‖ ^ (-q)) := by
  exact pow_measure_wrong_free_direction_le_of_atom_lt_half_of_inputs
    @scaleR_mul_envelopeB_pow_three_ge_of_atom_lt_half F hexp hatom P hP μ hμ ε hε

end FPPLattice
