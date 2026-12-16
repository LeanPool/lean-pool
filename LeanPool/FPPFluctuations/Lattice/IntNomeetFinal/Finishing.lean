/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntNomeetFrame
import LeanPool.FPPFluctuations.Lattice.IntNomeetFinal
import LeanPool.FPPFluctuations.Lattice.IntNomeetScale.Finishing
import LeanPool.FPPFluctuations.Lattice.IntNomeetDomain.Finishing
import LeanPool.FPPFluctuations.Lattice.IntNomeetLoss.Finishing
import LeanPool.FPPFluctuations.Lattice.IntNomeetSave.Finishing

/-! Unconditional exports for INT-NOMEET-FINAL. -/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

theorem int_nomeet_of_atom_lt_half
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ β : ℝ, 0 < β ∧ Integrable (fun x : ℝ≥0 => Real.exp (β * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ C ξ : ℝ, 0 < C ∧ 0 < ξ ∧ ξ ≤ 1 / 6 ∧
      (∀ n : ℕ+, ∀ t : ℝ, |t| ≤ 1 →
        scaleR μ (n : ℕ) t ≤ C * ((n : ℕ) : ℝ) ^ (1 / 2 - ξ)) ∧
      ∀ (h M a b d e u v : ℝ), 0 < h → 10 ≤ M →
        ∀ (hab : a ≤ b) (hde : d ≤ e) (huv : u ≤ v), b < d →
        ∀ ε : ℝ, 0 < ε → ∃ δ₀ : ℝ, 0 < δ₀ ∧
          ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
          ∀ (t γ : ℕ+ → ℝ), (∀ n, |t n| ≤ 1) → (∀ n, |γ n| ≤ 1) →
          Filter.limsup
            (fun n => P (intNomeetMeet μ n (t n) (γ n) h ξ M δ a b d e u v hab hde huv))
            atTop ≤ ENNReal.ofReal ε := by
  exact int_nomeet_of_atom_lt_half_of_inputs (Adm := fun F _ => F {minWeight F} < 1 / 2)
    @int_nomeet_scale_bounds_of_atom_lt_half
    @int_nomeet_ordered_offers_of_atom_lt_half @int_nomeet_domain_comparison_of_atom_lt_half
    @int_nomeet_integrated_loss @int_nomeet_integrated_saving_of_atom_lt_half F hexp hatom P hP μ hμ

end FPPLattice
