/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntNomeetFrame
import LeanPool.FPPFluctuations.Lattice.IntNomeetLoss
import LeanPool.FPPFluctuations.Lattice.IntNomeetDomain.Minima
import LeanPool.FPPFluctuations.Lattice.ThmD

/-! Unconditional exports for INT-NOMEET-LOSS. -/

public section

namespace FPPLattice

open MeasureTheory ProbabilityTheory Set Filter CurvatureVariance CurvatureVariance.Infra.FPP
open scoped ENNReal NNReal Topology

theorem int_nomeet_integrated_loss
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ β : ℝ, 0 < β ∧ Integrable (fun x : ℝ≥0 => Real.exp (β * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (n : ℕ+) (t γ h ξ M δ : ℝ) (m : ℕ) (I J Y : Set ℝ)
    (hN : 2 ≤ intNomeetLength n h) (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (hb : |intNomeetTilt μ n t γ| < μ.val (pt2 0 1))
    (ℓ : ℝ → ℝ≥0∞) (hℓ : Measurable ℓ) (hfinite : (∫⁻ c, ℓ c) < ⊤) :
    let q := scaleR μ (n : ℕ) t
    let N := intNomeetLength n h
    let K := intNomeetCompetition μ n t γ h ξ M 0 I J Y
    let K' := intNomeetCompetition μ n t γ h ξ M m I J Y
    let L := intNomeetLagWindow q δ
    let D := fun c => intNomeetMean P K' c - intNomeetShiftedMean P N m K c
    IntegrableOn D L ∧
      (∫ c in L, (ℓ c).toReal + D c) ≤ (∫⁻ c, ℓ c).toReal +
        12 * M * m * δ + 6 * δ * q * m * intNomeetPerturbation n := by
  exact int_nomeet_integrated_loss_of_inputs (Adm := fun F _ => F {minWeight F} < 1 / 2)
    (int_nomeet_minima_integrable (Adm := fun F _ => F {minWeight F} < 1 / 2)
      (fun F _ => assumptionW_of_atom_lt_half F))
    F hexp hatom P hP μ hμ n t γ h ξ M δ m I J Y hN hM hδ hb ℓ hℓ hfinite

end FPPLattice
