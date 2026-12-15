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
public import LeanPool.FPPFluctuations.Lattice.IntCoordinates
public import LeanPool.FPPFluctuations.Lattice.IntNegative.Finite
public import LeanPool.FPPFluctuations.Lattice.ScScale.Defs
import LeanPool.FPPFluctuations.Lattice.IntCompareFin
import LeanPool.FPPFluctuations.Lattice.IntNegative
import LeanPool.FPPFluctuations.Lattice.IntReturn.Finishing
import LeanPool.FPPFluctuations.Lattice.ScMain.Finishing

/-! Unconditional exports for INT-NEGATIVE. -/

public section

namespace FPPLattice

open CurvatureVariance Filter MeasureTheory ProbabilityTheory Set

open scoped NNReal ENNReal Topology BigOperators

theorem int_exists_finite_cheap_durations
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ β : ℝ, 0 < β ∧ Integrable (fun x : ℝ≥0 => Real.exp (β * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (hcompare : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ s : ℝ, 1 ≤ s →
      envelopeB μ (1 / 10) 1 s t ≤ C * scaleR μ s t) :
    ∃ H : Finset ℚ, H.Nonempty ∧ (∀ h ∈ H, 0 < h) ∧
      ∃ η : ℝ, 0 < η ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧
        ∀ t : ℝ, |t| ≤ 1 → ∀ n : ℕ, n₀ ≤ n →
          ∃ h ∈ H, ENNReal.ofReal η ≤ P (intCheapEvent μ n t h η) := by
  exact int_exists_finite_cheap_durations_of_inputs (Adm := fun F _ => F {minWeight F} < 1 / 2)
    @int_cheap_subseq_of_envelope_le F hexp hatom P hP μ hμ hcompare

theorem int_negative_deviation
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ n : ℕ, n₀ ≤ n →
      ENNReal.ofReal c ≤ P {ω | (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ) <
        n * slopeCost μ t - c * scaleR μ n t} := by
  exact int_negative_deviation_of_inputs (Adm := fun F _ => F {minWeight F} < 1 / 2)
    @int_envelope_le_scaleR @int_cheap_subseq_of_envelope_le
    @measure_abs_passageTime_round_sub_gt_le_envelopeB_of_atom_lt_half F hexp hatom P hP μ hμ

end FPPLattice
