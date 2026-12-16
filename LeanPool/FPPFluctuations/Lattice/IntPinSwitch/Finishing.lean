/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntPinSwitch.Costs
public import LeanPool.FPPFluctuations.Lattice.IntCoordinates
public import LeanPool.FPPFluctuations.Lattice.IntNomeetFrame
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
import LeanPool.FPPFluctuations.Lattice.IntPinSwitch
import LeanPool.FPPFluctuations.Lattice.PowEndpoint.Finishing
import LeanPool.FPPFluctuations.Lattice.PowFluc.Finishing
import LeanPool.FPPFluctuations.Lattice.ScRegular.Finishing
import LeanPool.FPPFluctuations.Lattice.ThmD

/-! The displaced-pin switch estimate from the common-endpoint and scale bounds. -/

public section

open CurvatureVariance CurvatureVariance.Infra.FPP Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPLattice

theorem int_pin_switch_lag_mass
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ Λ : ℝ, 0 < Λ ∧ ∀ lam : ℝ, 0 < lam → lam ≤ Λ →
    ∀ (m : ℕ) (n : ℕ → ℕ) (t : ℕ → ℝ), Tendsto n atTop atTop → (∀ j, |t j| ≤ 1) →
    ∀ h : ℚ, 1 ≤ h → h ≤ 2 → ∀ γ : ℝ, |γ| ≤ 1 →
    ∀ r v₀ : ℝ, 0 < r → r < 1 →
    ∀ (H : ℕ → ℝ), Tendsto (fun j => H j / scaleR μ (n j) (t j) ^ 2) atTop (𝓝 0) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      let N := intDuration h (n j)
      let q := scaleR μ (n j) (t j)
      let p := symmSecant μ (t j) (q ^ 2 / n j) + γ / q
      let W := scaleR μ (n j) (t j) ^ 2
      ∀ i a : ℤ, |(a : ℝ) - t j * N - v₀ * W| ≤ r * W →
        -(r * W / 2) ≤ (i : ℝ) → (i : ℝ) ≤ -(r * W / 4) →
        let C := intPinCompetition μ N (t j) p lam i a
        let E := intPinSmallEvent μ N (t j) p lam (H j) i a ∩
          intPinSmallEvent μ N (t j) p lam (H j) 0 a
        (volume.prod P) {s : ℝ × Config 1 | s ∈ intNomeetLagWitness C E ∧
          ¬ PowSwitch N (4 * m : ℝ) s.2 C.I₁ C.I₂ C.G₁ C.G₂ C.F s.1} ≤ ENNReal.ofReal ε := by
  exact int_pin_switch_lag_mass_of_inputs (Adm := fun F _ => F {minWeight F} < 1 / 2)
    @strictConvex_timeConstant_of_atom_lt_half (fun F _ => assumptionW_of_atom_lt_half F)
    @pow_common_endpoint_of_atom_lt_half
    @pow_scaleR_le_rpow_of_atom_lt_half @secondDiff_le_rpow_of_atom_lt_half
    @slopeCost_deriv_holder_of_atom_lt_half F hexp hatom P hP μ hμ

end FPPLattice
