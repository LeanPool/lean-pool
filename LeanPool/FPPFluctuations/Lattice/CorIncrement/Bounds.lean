/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.CorIncrement.Isometry
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Lattice.CorCharge.Uniform
import LeanPool.FPPFluctuations.Lattice.CorIncrement
import LeanPool.FPPFluctuations.Lattice.Exploration.ChartCoupling
import LeanPool.FPPFluctuations.Lattice.StrictCmp.HighEdges

/-! Second moment bounds for linear-tilt exit and entry increments. -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance

theorem integral_sq_sub_corLinearExit_le (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (κ : ℝ) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k N : ℤ), |k| ≤ 1 → 2 ≤ N →
      ∀ q : ℝ, |q| ≤ corVertical μ k - κ → ∀ i j : ℤ,
        (∀ᵐ ω ∂P, ∃ u v : ℝ,
          corLinearExit k N q i ω = (u : EReal) ∧ corLinearExit k N q j ω = (v : EReal)) ∧
        Integrable (fun ω => ((corLinearExit k N q i ω).toReal -
          (corLinearExit k N q j ω).toReal) ^ 2) P ∧
        (∫ ω, ((corLinearExit k N q i ω).toReal -
          (corLinearExit k N q j ω).toReal) ^ 2 ∂P) ≤ C * |(i : ℝ) - j| :=
  integral_sq_sub_corLinearExit_le_of_inputs
    exists_cor_shift_donor_coupling F hexp (zero_atom_lt_bondCriticalProb_of_minWeight hatom)
    P hP μ hμ (corShiftCharge_lintegral_le F hexp hatom P hP μ hμ) κ hκ

theorem integral_sq_sub_corLinearEntry_le (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (κ : ℝ) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k N : ℤ), |k| ≤ 1 → 2 ≤ N →
      ∀ q : ℝ, |q| ≤ corVertical μ k - κ → ∀ i j : ℤ,
        (∀ᵐ ω ∂P, ∃ u v : ℝ,
          corLinearEntry k N q i ω = (u : EReal) ∧ corLinearEntry k N q j ω = (v : EReal)) ∧
        Integrable (fun ω => ((corLinearEntry k N q i ω).toReal -
          (corLinearEntry k N q j ω).toReal) ^ 2) P ∧
        (∫ ω, ((corLinearEntry k N q i ω).toReal -
          (corLinearEntry k N q j ω).toReal) ^ 2 ∂P) ≤ C * |(i : ℝ) - j| :=
  integral_sq_sub_corLinearEntry_le_of_inputs
    exists_cor_shift_donor_coupling F hexp (zero_atom_lt_bondCriticalProb_of_minWeight hatom)
    P hP μ hμ (corShiftCharge_lintegral_le F hexp hatom P hP μ hμ) κ hκ

end FPPLattice
