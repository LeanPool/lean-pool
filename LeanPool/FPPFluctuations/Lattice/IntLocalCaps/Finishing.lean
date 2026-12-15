/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntWindow
public import LeanPool.FPPFluctuations.Lattice.IntPair
public import LeanPool.FPPFluctuations.Lattice.ScScale.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Lattice.IntLocalCaps
import LeanPool.FPPFluctuations.Lattice.IntCaps.Finishing
import LeanPool.FPPFluctuations.Lattice.IntPair.Finishing
import LeanPool.FPPFluctuations.Lattice.IntCells.Finishing
import LeanPool.FPPFluctuations.Lattice.ScRegular.Finishing
import LeanPool.FPPFluctuations.Lattice.ThmD

/-! Unconditional exports for INT-LOCAL-CAPS. -/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

theorem int_measure_windowed_caps
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ β : ℝ, 0 < β ∧ Integrable (fun x : ℝ≥0 => Real.exp (β * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (K : ℝ) (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ D : ℝ, 12 ≤ D →
      ∃ R p : ℝ, 0 < R ∧ 0 < p ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧
        ∀ n : ℕ, n₀ ≤ n → ∀ t : ℝ, |t| ≤ 1 →
        envelopeB μ (1 / 10) 1 n t ≤ K * scaleR μ n t →
        let q := scaleR μ n t
        let w := q ^ 2
        let b := symmSecant μ t (w / n)
        ∃ hw : 0 < w, ∀ (a u v : ℤ) (m : ℕ) (s : ℝ),
          D * n ≤ (m : ℝ) → (m : ℝ) ≤ 2 * D * n →
          (|intSpace t w hw (a + m) v - s| ≤ 1 →
            ENNReal.ofReal p ≤ P (intWindowLinks μ t b w hw a (a + m) s R (C * D * q)
              {i | |intSpace t w hw a i - s| ≤ D / 4} {v})) ∧
          (|intSpace t w hw a u - s| ≤ 1 →
            ENNReal.ofReal p ≤ P (intWindowLinks μ t b w hw a (a + m) s R (C * D * q)
              {u} {i | |intSpace t w hw (a + m) i - s| ≤ D / 4})) := by
  exact int_measure_windowed_caps_of_inputs (Adm := fun F _ => F {minWeight F} < 1 / 2)
    @strictConvex_timeConstant_of_atom_lt_half
    (fun F _ => assumptionW_of_atom_lt_half F) @int_free_connect
    @int_pair_tail @int_cell_deficit
    @isC1HolderOnCircle_of_atom_lt_half F hexp hatom P hP μ hμ K hK

end FPPLattice
