/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.Convex.Defs
public import LeanPool.FPPFluctuations.Lattice.RegFlat.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import LeanPool.FPPFluctuations.Lattice.IntConnectFin
import LeanPool.FPPFluctuations.Lattice.RegConnection

/-! Unconditional exports for REG-CONNECTION. -/

public section

namespace FPPLattice

open CurvatureVariance Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology BigOperators

theorem reg_tangent_connection_of_atom_lt_half (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ θ C : ℝ, 0 < θ ∧ θ ≤ 1 / 4 ∧ 0 < C ∧
      ∀ a : ℝ, 0 < a → a ≤ 1 → ∃ N : ℕ, 2 ≤ N ∧
        ∀ (m : ℕ), N ≤ m → ∀ t : ℝ, |t| ≤ 1 → ∀ x : Vertex 1, ∀ v : ℝ, 1 ≤ v →
          let q := scaleR μ m t
          P {ω | ∃ y : Vertex 1,
            |((y.1 : ℝ) - (x.1 : ℝ)) - a * (m : ℝ)| ≤ θ * a * m ∧
            |regTransverse t x y| ≤ θ * a * q ^ 2 ∧
            C * a ^ (1 / 10 : ℝ) * v ^ 2 * q <
              (passageTime ω x y : ℝ) - regLinear μ t (deriv (slopeCost μ) t) x y} ≤
          ENNReal.ofReal (C * Real.exp (-v)) := by
  exact reg_tangent_connection_of_atom_lt_half_of_inputs
    @int_free_connect_at_scaleR @int_scaleR_growth_and_isC1HolderOnCircle F hexp hatom P hP μ hμ

end FPPLattice
