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
public import LeanPool.FPPFluctuations.Lattice.IntCoordinates.Frame
public import LeanPool.FPPFluctuations.Lattice.ScScale.Defs
public import LeanPool.FPPFluctuations.Lattice.Strip.Defs
import LeanPool.FPPFluctuations.Lattice.IntStripWindow
import LeanPool.FPPFluctuations.Lattice.ScRegular.Finishing
import LeanPool.FPPFluctuations.Lattice.PowFluc.Finishing
import LeanPool.FPPFluctuations.Lattice.ThmD

/-! Unconditional exports for INT-STRIP-WINDOW. -/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

theorem int_strip_compare_on_window
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (n : ℕ → ℕ) (t : ℕ → ℝ) (hn : Tendsto n atTop atTop) (ht : ∀ j, |t j| ≤ 1)
    (hq : ∀ j, 0 < scaleR μ (n j) (t j))
    (a : ℕ → ℤ) (m : ℕ → ℕ) (α β : ℝ) (hα : 0 < α)
    (hm : ∀ᶠ j in atTop, α * n j ≤ (m j : ℝ) ∧ (m j : ℝ) ≤ β * n j)
    (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε) :
    Tendsto (fun j =>
      let q := scaleR μ (n j) (t j)
      let w := q ^ 2
      let hw := sq_pos_of_pos (hq j)
      let b := a j + (m j : ℤ)
      P {ω | ∃ u v : ℤ, |intSpace (t j) w hw (a j) u| ≤ B ∧
        |intSpace (t j) w hw b v| ≤ B ∧
        (passageTime ω (vtx (a j) u) (vtx b v) : ℝ≥0∞) + ENNReal.ofReal (ε * q) <
          stripTime (a j) b ω (vtx (a j) u) (vtx b v)}) atTop (𝓝 0) := by
  exact int_strip_compare_on_window_of_inputs (Adm := fun F _ => F {minWeight F} < 1 / 2)
    @strictConvex_timeConstant_of_atom_lt_half (fun F _ => assumptionW_of_atom_lt_half F)
    @secondDiff_le_rpow_of_atom_lt_half
    @pow_scaleB_le_rpow_of_atom_lt_half F hexp hatom P hP μ hμ n t hn ht hq a m α β hα hm B ε hB hε

end FPPLattice
