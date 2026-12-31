/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.PowTree.Defs
public import LeanPool.FPPFluctuations.Lattice.Strip.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPFluctuations.Lattice.PowTree.Upper
public import LeanPool.FPPFluctuations.Lattice.PowPinCore
import LeanPool.FPPFluctuations.Lattice.ScMain.Finishing
import LeanPool.FPPFluctuations.Lattice.ScRegular.Finishing
import LeanPool.FPPFluctuations.Lattice.PowTree

/-! Unconditional exports for POW-TREE. -/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal

theorem pow_binary_tree_of_atom_lt_half
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    :
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      ∀ t w : ℝ, |t| ≤ 3 / 2 → 1 ≤ w → w ≤ n / 4 → ∀ k : ℤ,
      ∃ V : Config 1 → ℝ, Integrable V P ∧ (∀ᵐ ω ∂P, 0 ≤ V ω) ∧
        (∫ ω, V ω ∂P) ≤ C * powErrorScale μ n t w ∧
        (∀ᵐ ω ∂P, ∀ y : ℤ, |(y : ℝ) - k - n * t| ≤ w / 2 →
          (stripTime 0 n ω (vtx 0 k) (vtx n y)).toReal -
            powTangent μ t (point (vtx n y) - point (vtx 0 k)) ≤ V ω) := by
  exact pow_binary_tree_of_atom_lt_half_of_inputs
    @measure_abs_passageTime_sub_gt_le_envelopeB_of_atom_lt_half @isC1HolderOnCircle_of_atom_lt_half
    F hexp hatom P hP μ hμ

theorem pow_pin_sup_of_atom_lt_half
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (κ : ℝ) (hκ : 0 < κ)
    :
    ∃ C : ℝ, 0 < C ∧ ∀ c₀ : ℝ, 0 < c₀ → ∃ n₀ : ℕ, 2 ≤ n₀ ∧
      ∀ n : ℕ, n₀ ≤ n → ∀ t w lam : ℝ, |t| ≤ 3 / 2 →
      (n : ℝ) ^ c₀ ≤ w → w ≤ n / 4 →
      |deriv (slopeCost μ) t| ≤ μ.val (pt2 0 1) - 4 * κ →
      (Real.log n) ^ (-4 : ℝ) ≤ lam → lam ≤ κ →
      powErrorScale μ n t w ≤ Real.sqrt w →
      ∀ k : ℤ, |(k : ℝ)| ≤ w / 8 →
      ∃ V : Config 1 → ℝ, Integrable V P ∧ (∀ᵐ ω ∂P, 0 ≤ V ω) ∧
        (∫ ω, V ω ∂P) ≤ C * powErrorScale μ n t w ∧
        (∀ᵐ ω ∂P, ∀ a : ℤ, |(a : ℝ) - n * t| ≤ w / 8 →
          |(powPinCost μ n t (deriv (slopeCost μ) t) lam k a ω).toReal| ≤ V ω) := by
  exact pow_pin_sup_of_atom_lt_half_of_inputs
    @measure_abs_passageTime_sub_gt_le_envelopeB_of_atom_lt_half @isC1HolderOnCircle_of_atom_lt_half
    F hexp hatom P hP μ hμ κ hκ

end FPPLattice
