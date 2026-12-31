/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPFluctuations.Lattice.RegFlat.Defs
public import LeanPool.FPPFluctuations.Lattice.RegLocal.Defs
public import LeanPool.FPPFluctuations.Lattice.RegLocal.Point
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.Moments.Variance
import LeanPool.FPPFluctuations.Lattice.RegConnection.Finishing
import LeanPool.FPPFluctuations.Lattice.RegInputs.Finishing
import LeanPool.FPPFluctuations.Lattice.RegLocal
import LeanPool.FPPFluctuations.Lattice.RegPowers.Finishing

/-! Unconditional exports for REG-LOCAL. -/

public section

namespace FPPLattice

open CurvatureVariance Filter MeasureTheory ProbabilityTheory Set

open scoped NNReal ENNReal Topology BigOperators

theorem reg_measure_point_test_of_atom_lt_half (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ), 2 ≤ m → ∀ t : ℝ, |t| ≤ 1 →
      ∀ x y : Vertex 1, let r := ((y.1 : ℝ) - (x.1 : ℝ)) / m
      0 < r → r ≤ 10 → |(y.2 0 : ℝ) - (x.2 0 : ℝ)| ≤ (2 : ℝ) * m * r →
      ∀ v : ℝ, 1 ≤ v →
        let Q := scaleR μ m t
        P {ω | C * v ^ 2 * (r ^ (1 / 10 : ℝ) + Real.sqrt (|regTransverse t x y| / Q ^ 2)) * Q <
          |(passageTime ω x y : ℝ) - μ.val (point y - point x)|} ≤ ENNReal.ofReal (Real.exp (-v)) :=
            by
  exact reg_measure_point_test_of_atom_lt_half_of_inputs
    @reg_scaleR_bounds_wide_chart @reg_passageTime_scaleR_bounds_wide_chart F hexp hatom P hP μ hμ

theorem reg_measure_local_test_le_of_atom_lt_half (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ θ A c α D₀ : ℝ, 0 < θ ∧ 0 < A ∧ 0 < c ∧ 0 < α ∧ 1 ≤ D₀ ∧
      ∀ D : ℝ, D₀ ≤ D → ∃ N : ℕ, 2 ≤ N ∧
        ∀ (m : ℕ), N ≤ m → ∀ t : ℝ, |t| ≤ 1 → ∀ c₀ : ℤ × ℤ,
          let a := D ^ (4 / 5 : ℝ)
          let q := scaleR μ m t
          let b := deriv (slopeCost μ) t
          P {ω | ∃ x y : Vertex 1, regInCell m μ t θ c₀ x ∧
            |(y.1 : ℝ) - (x.1 : ℝ)| ≤ m ∧
            |regTransverse t x y| ≤ (D + 1) * q ^ 2 ∧
            let cost := (passageTime ω x y : ℝ) - regLinear μ t b x y
            (cost < -(a / 2) * q ∨
              ((D * q ^ 2 ≤ |regTransverse t x y| ∨ (y.1 : ℝ) - (x.1 : ℝ) = -(m : ℝ)) ∧
                cost < 20 * a * q))} ≤
            ENNReal.ofReal (A * Real.exp (-(c * D ^ α))) := by
  exact reg_measure_local_test_le_of_atom_lt_half_of_inputs
    @reg_scaleR_bounds_wide_chart @reg_passageTime_scaleR_bounds_wide_chart
    @reg_tangent_connection_of_atom_lt_half @reg_tangent_and_scale_powers_of_atom_lt_half F hexp
    hatom P hP μ hμ

theorem reg_measure_cheap_witness_le_of_atom_lt_half (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ θ A c α D₀ : ℝ, 0 < θ ∧ 0 < A ∧ 0 < c ∧ 0 < α ∧ 1 ≤ D₀ ∧
      ∀ D : ℝ, D₀ ≤ D → ∃ N : ℕ, 2 ≤ N ∧
        ∀ (m : ℕ), N ≤ m → ∀ t : ℝ, |t| ≤ 1 → ∀ c₀ : ℤ × ℤ,
          P (witnessEvent (regCheapWitnesses μ t (deriv (slopeCost μ) t) θ D m c₀)) ≤
            ENNReal.ofReal (A * Real.exp (-(c * D ^ α))) := by
  exact reg_measure_cheap_witness_le_of_atom_lt_half_of_inputs
    @reg_scaleR_bounds_wide_chart @reg_passageTime_scaleR_bounds_wide_chart
    @reg_tangent_connection_of_atom_lt_half @reg_tangent_and_scale_powers_of_atom_lt_half F hexp
    hatom P hP μ hμ

end FPPLattice
