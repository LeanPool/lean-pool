/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.ScScale.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import LeanPool.FPPFluctuations.Lattice.ScForce.Finishing
import LeanPool.FPPFluctuations.Lattice.ScRegular

/-! Unconditional exports for SC-ASM-B. -/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal

theorem secondDiff_le_rpow_of_atom_lt_half (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ε : ℝ) (hε : 0 < ε)
    (hε' : ε < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 2 → ∀ u : ℝ, 0 < u → u ≤ 1 →
      secondDiff μ t u ≤ C * u ^ ((3 : ℝ) / 2 - ε) := by
  exact secondDiff_le_rpow_of_atom_lt_half_of_inputs
    @scaleR_mul_envelopeB_pow_three_ge_of_atom_lt_half F hexp hatom P hP μ hμ ε hε hε'

theorem slopeCost_deriv_holder_of_atom_lt_half (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ε : ℝ) (hε : 0 < ε)
    (hε' : ε < 1 / 2) :
    (∀ t : ℝ, |t| ≤ 2 → DifferentiableAt ℝ (slopeCost μ) t) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Icc (-2 : ℝ) 2, ∀ t ∈ Icc (-2 : ℝ) 2,
        |deriv (slopeCost μ) s - deriv (slopeCost μ) t| ≤ C * |s - t| ^ ((1 : ℝ) / 2 - ε) := by
  exact slopeCost_deriv_holder_of_atom_lt_half_of_inputs
    @scaleR_mul_envelopeB_pow_three_ge_of_atom_lt_half F hexp hatom P hP μ hμ ε hε hε'

theorem isC1HolderOnCircle_of_atom_lt_half (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ε : ℝ) (hε : 0 < ε)
    (hε' : ε < 1 / 2) : IsC1HolderOnCircle μ (1 / 2 - ε) := by
  exact isC1HolderOnCircle_of_atom_lt_half_of_inputs
    @scaleR_mul_envelopeB_pow_three_ge_of_atom_lt_half F hexp hatom P hP μ hμ ε hε hε'

end FPPLattice
