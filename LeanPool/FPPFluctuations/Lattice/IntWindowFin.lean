/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntWindow
import LeanPool.FPPFluctuations.Lattice.IntCells.Finishing
import LeanPool.FPPFluctuations.Lattice.ScRegular.Finishing
import LeanPool.FPPFluctuations.Lattice.ThmD

/-! Unconditional exports for INT-WINDOW. -/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

theorem int_measure_windowed_cheap_crossing
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ β : ℝ, 0 < β ∧ Integrable (fun x : ℝ≥0 => Real.exp (β * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (n : ℕ → ℕ) (t : ℕ → ℝ) (hn : Tendsto n atTop atTop) (ht : ∀ j, |t j| ≤ 1)
    (hnear : ∀ᶠ j in atTop, envelopeB μ (1 / 10) 1 (n j) (t j) ≤ 2 * scaleR μ (n j) (t j))
    (h : ℚ) (hh : 0 < h) (η : ℝ) (hη : 0 < η)
    (hcheap : ∀ᶠ j in atTop, ENNReal.ofReal η ≤ P (intCheapEvent μ (n j) (t j) h η)) :
    ∃ R p : ℝ, 0 < R ∧ 0 < p ∧ ∀ᶠ j in atTop,
      let m := intDuration h (n j)
      let q := scaleR μ (n j) (t j)
      let w := q ^ 2
      ∃ hw : 0 < w, ∀ a i v : ℤ,
        |v - i - round ((m : ℝ) * t j)| ≤ 1 →
        ENNReal.ofReal p ≤ P (intWindowLinks μ (t j) (symmSecant μ (t j) (w / n j)) w hw
          a (a + m) (intSpace (t j) w hw a i) R (-(η / 4) * q) {i} {v}) := by
  exact int_measure_windowed_cheap_crossing_of_inputs (Adm := fun F _ => F {minWeight F} < 1 / 2)
    @strictConvex_timeConstant_of_atom_lt_half
    (fun F _ => assumptionW_of_atom_lt_half F) @int_cell_deficit
    @isC1HolderOnCircle_of_atom_lt_half F hexp hatom P hP μ hμ n t hn ht hnear h hh η hη hcheap

end FPPLattice
