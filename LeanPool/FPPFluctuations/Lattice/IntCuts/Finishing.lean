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
public import LeanPool.FPPFluctuations.Lattice.IntCuts.Defs
public import LeanPool.FPPFluctuations.Lattice.ScWidth.Defs
public import LeanPool.FPPFluctuations.Lattice.ScScale.Defs
public import LeanPool.FPPFluctuations.Lattice.Convex.Defs
public import LeanPool.FPPFluctuations.Lattice.IntCoordinates.Frame
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Lattice.IntCuts
import LeanPool.FPPFluctuations.Lattice.IntCells.Finishing
import LeanPool.FPPFluctuations.Lattice.ScMain.Finishing
import LeanPool.FPPFluctuations.Lattice.ScRegular.Finishing
import LeanPool.FPPFluctuations.Lattice.ThmD

/-! Unconditional exports for INT-CUTS. -/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

theorem int_measure_good_cuts
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ β : ℝ, 0 < β ∧ Integrable (fun x : ℝ≥0 => Real.exp (β * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (n : ℕ → ℕ) (t : ℕ → ℝ) (hn : Tendsto n atTop atTop) (ht : ∀ j, |t j| ≤ 1)
    (hplateau : ∀ k : ℝ, 1 ≤ k → ∀ᶠ j in atTop,
      envelopeB μ (1 / 10) 1 (k * n j) (t j) = k ^ (1 / 10 : ℝ) * envelopeB μ (1 / 10) 1 (n j) (t
        j))
    (hnear : ∀ᶠ j in atTop, envelopeB μ (1 / 10) 1 (n j) (t j) ≤ 2 * scaleR μ (n j) (t j)) :
    ∃ M : ℝ, 0 < M ∧ ∀ L : ℕ, 1 ≤ L →
      ∃ A : ℝ, 0 < A ∧ ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k →
        ∀ᶠ j in atTop,
          let N := L * n j
          let Q := envelopeB μ (1 / 10) 1 N (t j)
          let w := scWidth μ N (t j) Q
          ∃ hw : 0 < w, ENNReal.ofReal (1 / 2 : ℝ) ≤
            P (intGoodCuts μ (t j) (symmSecant μ (t j) (w / N)) Q w M A hw N k) := by
  exact int_measure_good_cuts_of_inputs (Adm := fun F _ => F {minWeight F} < 1 / 2)
    @strictConvex_timeConstant_of_atom_lt_half
    (fun F _ => assumptionW_of_atom_lt_half F) @int_cell_deficit
    @measure_abs_passageTime_round_sub_gt_le_envelopeB_of_atom_lt_half
    @isC1HolderOnCircle_of_atom_lt_half F hexp hatom P hP μ hμ n t hn ht hplateau hnear

end FPPLattice
