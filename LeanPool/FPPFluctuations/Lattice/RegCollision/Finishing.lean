/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.RegPaths
import LeanPool.FPPFluctuations.Lattice.RegCollision
import LeanPool.FPPFluctuations.Lattice.RegCancel.Finishing

/-! # Collision of first-hit posteriors -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance
open scoped NNReal ENNReal Topology BigOperators

namespace FPPLattice

/-- REG-8, the collision bound in the window used for the variance test. -/
theorem exists_reg_truncated_collision_of_atom_lt_half (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ η θ c : ℝ, 0 < η ∧ 0 < θ ∧ 0 < c ∧ ∃ N : ℕ, 6 ≤ N ∧
      ∀ (t : ℝ), |t| ≤ 1 → ∀ (n : ℕ), N ≤ n →
      ∀ (γ : Config 1 → (latticeGraph 1).Walk 0 (regTarget n t)),
      (∀ p, MeasurableSet {ω | γ ω = p}) →
      (∀ᵐ ω ∂P, (γ ω).IsPath ∧ walkCost ω (γ ω) = passageTime ω 0 (regTarget n t)) →
      c * (n : ℝ) ^ θ / scaleR μ n t ^ 2 ≤
        (∑ i ∈ regMiddle n, ∑ y ∈ regHeights μ η n t i,
           ∫ ω, (regPosterior P γ i y ω) ^ 2 ∂P) / (regMiddle n).card := by
  exact exists_reg_truncated_collision_of_atom_lt_half_of_inputs
    @reg_measure_firstHit_outside_window_le_of_atom_lt_half
    @reg_small_history_of_atom_lt_half F hexp hatom P hP μ hμ

theorem exists_reg_collision_of_atom_lt_half (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ θ c : ℝ, 0 < θ ∧ 0 < c ∧ ∃ N : ℕ, 6 ≤ N ∧
      ∀ (t : ℝ), |t| ≤ 1 → ∀ (n : ℕ), N ≤ n →
      ∀ (γ : Config 1 → (latticeGraph 1).Walk 0 (regTarget n t)),
      (∀ p, MeasurableSet {ω | γ ω = p}) →
      (∀ᵐ ω ∂P, (γ ω).IsPath ∧ walkCost ω (γ ω) = passageTime ω 0 (regTarget n t)) →
      c * (n : ℝ) ^ θ / scaleR μ n t ^ 2 ≤
        (∑ i ∈ regMiddle n, ∑' y : ℤ,
           ∫ ω, (regPosterior P γ i y ω) ^ 2 ∂P) / (regMiddle n).card := by
  exact exists_reg_collision_of_atom_lt_half_of_inputs
    @reg_measure_firstHit_outside_window_le_of_atom_lt_half
    @reg_small_history_of_atom_lt_half F hexp hatom P hP μ hμ

end FPPLattice
