/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.IntChainDiscrete.Costs
public import LeanPool.FPPFluctuations.Lattice.IntChainDiscrete.Fields
public import LeanPool.FPPFluctuations.Lattice.IntCoordinates
public import LeanPool.FPPFluctuations.Lattice.ScScale.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Lattice.IntChainDiscrete
import LeanPool.FPPFluctuations.Lattice.IntPair.Finishing
import LeanPool.FPPFluctuations.Lattice.IntCells.Finishing
import LeanPool.FPPFluctuations.Lattice.IntStripWindow.Finishing
import LeanPool.FPPFluctuations.Lattice.ThmD

/-! Unconditional exports for INT-CHAIN-DISCRETE. -/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

theorem int_discrete_low_cost_chains
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (n : ℕ → ℕ) (t : ℕ → ℝ) (hn : Tendsto n atTop atTop) (ht : ∀ j, |t j| ≤ 1)
    (hq : ∀ j, 0 < scaleR μ (n j) (t j))
    (K : ℝ) (hK : 1 ≤ K)
    (hcmp : ∀ᶠ j in atTop,
      envelopeB μ (1 / 10) 1 (n j) (t j) ≤ K * scaleR μ (n j) (t j))
    (γ : ℝ) (hγ : |γ| ≤ 1) :
    ∃ A D : ℝ, 0 < A ∧ 0 < D ∧ ∃ k₀ : ℕ, 2 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k → Even k →
      ∃ B : ℝ, 0 < B ∧ ∀ᶠ l in atTop,
        let q := scaleR μ (n l) (t l)
        let w := q ^ 2
        let hw := sq_pos_of_pos (hq l)
        let b := symmSecant μ (t l) (w / n l)
        ENNReal.ofReal (3 / 4 : ℝ) ≤ P {ω |
          ∃ (u : Fin (k + 1) → ℤ) (z : Fin k → ℝ) (a : Fin (k + 1) → ℤ),
            let x := fun i : Fin (k + 1) => intSpace (t l) w hw ((i : ℕ) * n l) (u i)
            u 0 = 0 ∧ u (Fin.last k) = round ((k : ℝ) * n l * t l) ∧
            a 0 = 0 ∧ intEpiChainInCells a x ∧ intVariation a ≤ D * k ∧
            (∀ i, |z i| ≤ B ∧ intEpiReach
              (intGridEpi μ (t l) b q w (hq l) hw ((i : ℕ) * n l)
                (((i : ℕ) + 1) * n l) ω)
              (x i.castSucc) (x i.succ) (z i + γ * (x i.succ - x i.castSucc))) ∧
            ∑ i : Fin k, z i ≤ A * Real.sqrt k} := by
  exact int_discrete_low_cost_chains_of_inputs (Adm := fun F _ => F {minWeight F} < 1 / 2)
    (fun F _ => assumptionW_of_atom_lt_half F) @int_pair_tail @int_cell_deficit
    @int_strip_compare_on_window F hexp hatom P hP μ hμ n t hn ht hq K hK hcmp γ hγ

end FPPLattice
