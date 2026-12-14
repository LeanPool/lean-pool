/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntNomeetFrame
import LeanPool.FPPFluctuations.Lattice.IntNomeetSave
import LeanPool.FPPFluctuations.Lattice.PowMove.Finishing
import LeanPool.FPPFluctuations.Lattice.IntNomeetScale.Finishing
import LeanPool.FPPFluctuations.Lattice.IntNomeetDomain.Minima
import LeanPool.FPPFluctuations.Lattice.IntNomeetSeparation.Finishing
import LeanPool.FPPFluctuations.Lattice.ThmD

/-! Unconditional exports for INT-NOMEET-SAVE. -/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

theorem int_nomeet_integrated_saving_of_atom_lt_half
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ β : ℝ, 0 < β ∧ Integrable (fun x : ℝ≥0 => Real.exp (β * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (ξ h M a b d e u v : ℝ) (hξ : 0 < ξ) (hh : 0 < h) (hM : 10 ≤ M)
    (hab : a ≤ b) (hbd : b < d) (hde : d ≤ e) (huv : u ≤ v) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ δ₁ ≤ 1 ∧ ∀ ε : ℝ, 0 < ε →
      ∃ s : ℝ, 0 < s ∧ ∀ τ : ℝ, 0 < τ → ∃ m₀ : ℕ, 1 ≤ m₀ ∧
      ∀ m : ℕ, m₀ ≤ m → ∀ δ : ℝ, 0 < δ → δ ≤ δ₁ →
      ∀ᶠ n : ℕ+ in atTop, ∀ (t γ : ℝ), |t| ≤ 1 → |γ| ≤ 1 →
        let q := scaleR μ (n : ℕ) t
        let N := intNomeetLength n h
        let K := intNomeetCompetition μ n t γ h ξ M 0 (Icc a b) (Icc d e) (Icc u v)
        let E := intNomeetMeet μ n t γ h ξ M δ a b d e u v hab hde huv
        let L := intNomeetLagWindow q δ
        ∃ (ℓ : ℝ → ℝ≥0∞) (G : Set (ℝ × Config 1)),
          Measurable ℓ ∧ (∫⁻ c, ℓ c) ≤ ENNReal.ofReal τ ∧
          MeasurableSet G ∧ G ⊆ intNomeetLagWitness K E ∧
          s * ((P E).toReal - ε) ≤ ∫ c in L, s * (P {ω | (c, ω) ∈ G}).toReal ∧
          (∀ᵐ c ∂volume,
            intNomeetShiftedMean P N m K c - intNomeetMean P K c +
              s * (P {ω | (c, ω) ∈ G}).toReal ≤ (ℓ c).toReal) := by
  exact int_nomeet_integrated_saving_of_atom_lt_half_of_inputs (Adm := fun F _ => F {minWeight F} <
    1 / 2)
    @pow_move_save_of_atom_lt_half
    @int_nomeet_ordered_offers_of_atom_lt_half
    (int_nomeet_minima_integrable (Adm := fun F _ => F {minWeight F} < 1 / 2)
      (fun F _ => assumptionW_of_atom_lt_half F))
    @int_nomeet_switch_of_atom_lt_half F hexp hatom P hP μ hμ ξ h M a b d e u v hξ hh hM hab hbd hde
    huv

end FPPLattice
