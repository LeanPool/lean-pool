/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.Defs
import LeanPool.FPPFluctuations.Lattice.RegAssembly
import LeanPool.FPPFluctuations.Lattice.IntConnectFin
import LeanPool.FPPFluctuations.Lattice.RegGain.Finishing

/-! # The A-L2D provider conditional on intrinsic growth and regularity gain -/

public section

open CurvatureVariance MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPLattice.Provider

/-- The improved circle Hölder exponent of `regularity.tex:105–113`, given the
published conclusions of INT-GROWTH and REG-GAIN. -/
theorem AsmL2D.isC1HolderOnCircle_timeConstant_of_atom_lt_half_of_inputs
    (h_int_scaleR_growth_and_isC1HolderOnCircle :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : F {minWeight F} < 1 / 2)
        (P : Measure (Config 1)) [IsProbabilityMeasure P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        IsC1HolderOnCircle μ (1 / 2) ∧
          ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
            c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
            scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
            c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t)
    (h_exists_reg_scaleR_gt_quarter_of_atom_lt_half :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : F {minWeight F} < 1 / 2)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ β c : ℝ, (1 / 4 : ℝ) < β ∧ β < 1 / 3 ∧ 0 < c ∧
          ∀ (t : ℝ), |t| ≤ 1 → ∀ (s : ℝ), 1 ≤ s → c * s ^ β ≤ scaleR μ s t)
    (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x))
    F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ ε : ℝ, 0 < ε ∧ IsC1HolderOnCircle μ (1 / 2 + ε) := by
  exact FPPLattice.Provider.isC1HolderOnCircle_timeConstant_of_atom_lt_half_of_inputs
    h_int_scaleR_growth_and_isC1HolderOnCircle
    h_exists_reg_scaleR_gt_quarter_of_atom_lt_half F hexp hatom P hP μ hμ

theorem isC1HolderOnCircle_timeConstant_of_atom_lt_half (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x))
    F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ ε : ℝ, 0 < ε ∧ IsC1HolderOnCircle μ (1 / 2 + ε) := by
  exact isC1HolderOnCircle_timeConstant_of_atom_lt_half_of_inputs
    @int_scaleR_growth_and_isC1HolderOnCircle
    @exists_reg_scaleR_gt_quarter_of_atom_lt_half
    F hexp hatom P hP μ hμ

end FPPLattice.Provider

end
