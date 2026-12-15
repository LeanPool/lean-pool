/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntNomeetFrame
public import LeanPool.FPPFluctuations.Lattice.IntNomeetDomain.Minima
import LeanPool.FPPFluctuations.Lattice.IntNomeetDomain
import LeanPool.FPPFluctuations.Lattice.ScRegular.Finishing
import LeanPool.FPPFluctuations.Lattice.IntNomeetScale.Finishing
import LeanPool.FPPFluctuations.Lattice.ThmD

/-! Unconditional exports for INT-NOMEET-DOMAIN. -/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

theorem int_nomeet_domain_comparison_of_atom_lt_half
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ β : ℝ, 0 < β ∧ Integrable (fun x : ℝ≥0 => Real.exp (β * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (C ξ : ℝ) (hC : 0 < C) (hξ : 0 < ξ) (hξ' : ξ ≤ 1 / 6)
    (hupper : ∀ n : ℕ+, ∀ t : ℝ, |t| ≤ 1 →
      scaleR μ (n : ℕ) t ≤ C * ((n : ℕ) : ℝ) ^ (1 / 2 - ξ))
    (h M a b d e u v : ℝ) (hh : 0 < h) (hM : 10 ≤ M)
    (hab : a ≤ b) (hbd : b < d) (hde : d ≤ e) (huv : u ≤ v)
    (m k : ℕ) :
    ∀ᶠ n : ℕ+ in atTop, ∀ (t γ δ : ℝ), |t| ≤ 1 → |γ| ≤ 1 → 0 < δ → δ ≤ 1 →
      let q := scaleR μ (n : ℕ) t
      let K := intNomeetCompetition μ n t γ h ξ M 0 (Icc a b) (Icc d e) (Icc u v)
      let K' := intNomeetCompetition μ n t γ h ξ M m (Icc a b) (Icc d e) (Icc u v)
      ∀ c ∈ intNomeetLagWindow q δ,
        |intNomeetMean P K' c - intNomeetMean P K c| ≤ (((n : ℕ) : ℝ) ^ k)⁻¹ := by
  exact int_nomeet_domain_comparison_of_atom_lt_half_of_inputs (Adm := fun F _ => F {minWeight F} <
    1 / 2)
    @strictConvex_timeConstant_of_atom_lt_half (fun F _ => assumptionW_of_atom_lt_half F)
    @isC1HolderOnCircle_of_atom_lt_half
    @int_nomeet_ordered_offers_of_atom_lt_half F hexp hatom P hP μ hμ C ξ hC hξ hξ' hupper h M a b d
    e u v hh hM hab hbd hde huv m k

end FPPLattice
