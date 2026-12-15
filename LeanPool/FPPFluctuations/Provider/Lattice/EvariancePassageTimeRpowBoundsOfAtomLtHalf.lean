/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.RegAssembly
import LeanPool.FPPFluctuations.Lattice.IntConnectFin
import LeanPool.FPPFluctuations.Lattice.IntMainFinalFin
import LeanPool.FPPFluctuations.Lattice.PowFluc.Finishing
import LeanPool.FPPFluctuations.Lattice.RegGain.Finishing

/-!
# All-vertex variance power bounds

The conditional A-L1D provider is exported by `Lattice.RegAssembly` as
`FPPLattice.Provider.evariance_passageTime_rpow_bounds_of_atom_lt_half_of_inputs`.
It takes the intrinsic variance, intrinsic regularity, power fluctuation, and
strict scale growth results as inputs.
-/

public section

open CurvatureVariance MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPLattice.Provider

theorem evariance_passageTime_rpow_bounds_of_atom_lt_half (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x))
      F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ z : Vertex 1, z ≠ 0 →
      ENNReal.ofReal ((c * ‖point z‖ ^ ((1 : ℝ) / 4 + ε)) ^ 2) ≤
          evariance (fun ω => (passageTime ω 0 z : ℝ)) P ∧
        evariance (fun ω => (passageTime ω 0 z : ℝ)) P ≤
          ENNReal.ofReal ((C * ‖point z‖ ^ ((1 : ℝ) / 2 - ε)) ^ 2) := by
  exact evariance_passageTime_rpow_bounds_of_atom_lt_half_of_inputs
    @int_passageTime_scaleR_bounds_of_atom_lt_half
    @int_scaleR_growth_and_isC1HolderOnCircle
    @pow_fluctuations_of_atom_lt_half
    @exists_reg_scaleR_gt_quarter_of_atom_lt_half
    F hexp hatom P hP μ hμ

end FPPLattice.Provider
