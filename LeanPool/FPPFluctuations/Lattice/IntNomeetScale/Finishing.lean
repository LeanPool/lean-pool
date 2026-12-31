/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntNomeetFrame
public import LeanPool.FPPFluctuations.Lattice.ScScale.Defs
import LeanPool.FPPFluctuations.Lattice.IntNomeetScale
import LeanPool.FPPFluctuations.Lattice.ScRegular.Finishing
import LeanPool.FPPFluctuations.Lattice.PowFluc.Finishing
import LeanPool.FPPFluctuations.Lattice.ThmD

/-! Unconditional exports for INT-NOMEET-SCALE. -/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

theorem int_nomeet_scale_bounds_of_atom_lt_half
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ β : ℝ, 0 < β ∧ Integrable (fun x : ℝ≥0 => Real.exp (β * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ c C ξ : ℝ, 0 < c ∧ 0 < C ∧ 0 < ξ ∧ ξ ≤ 1 / 6 ∧
      ∀ n : ℕ+, ∀ t : ℝ, |t| ≤ 1 →
        c * ((n : ℕ) : ℝ) ^ (1 / 6 : ℝ) ≤ scaleR μ (n : ℕ) t ∧
        scaleR μ (n : ℕ) t ≤ C * ((n : ℕ) : ℝ) ^ (1 / 2 - ξ) := by
  exact int_nomeet_scale_bounds_of_atom_lt_half_of_inputs (Adm := fun F _ => F {minWeight F} < 1 /
    2)
    @secondDiff_le_rpow_of_atom_lt_half
    @pow_scaleB_le_rpow_of_atom_lt_half F hexp hatom P hP μ hμ

theorem int_nomeet_ordered_offers_of_atom_lt_half
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ β : ℝ, 0 < β ∧ Integrable (fun x : ℝ≥0 => Real.exp (β * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ η : ℝ, 0 < η →
      ∀ (h M : ℝ), 0 < h → 10 ≤ M →
      ∀ᶠ n : ℕ+ in atTop, ∀ (t γ ξ : ℝ), |t| ≤ 1 → |γ| ≤ 1 →
      ∀ (Y : Set ℝ) (a b d e : ℝ), a ≤ b → b < d → d ≤ e →
        let N := intNomeetLength n h
        let p := intNomeetTilt μ n t γ
        let K := intNomeetCompetition μ n t γ h ξ M 0 (Icc a b) (Icc d e) Y
        2 ≤ N ∧ |p| ≤ μ.val (pt2 0 1) - 4 * κ ∧
        |p - deriv (slopeCost μ) t| ≤ η ∧
        (∀ i j : ℤ, |(K.F i + p * i) - (K.F j + p * j)| ≤ η * |(i : ℝ) - j|) ∧
        PowOrderedOffers μ κ K.I₁ K.I₂ K.G₁ K.G₂ K.F := by
  exact int_nomeet_ordered_offers_of_atom_lt_half_of_inputs (Adm := fun F _ => F {minWeight F} < 1
    / 2)
    @strictConvex_timeConstant_of_atom_lt_half @secondDiff_le_rpow_of_atom_lt_half
    @slopeCost_deriv_holder_of_atom_lt_half F hexp hatom P hP μ hμ

end FPPLattice
