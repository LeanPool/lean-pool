/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.RegCancel.Localization
public import LeanPool.FPPFluctuations.Lattice.RegHistory.Fields
import LeanPool.FPPFluctuations.Lattice.IntConnectFin
import LeanPool.FPPFluctuations.Lattice.IntMainFinalFin
-- The conditional history statement contains a private proof of its length bound.
import all LeanPool.FPPFluctuations.Lattice.RegCancel
import LeanPool.FPPFluctuations.Lattice.RegDirection.Finishing
import LeanPool.FPPFluctuations.Lattice.RegHistory.Finishing
import LeanPool.FPPFluctuations.Lattice.RegLow.Finishing

/-! Unconditional exports for REG-CANCEL. -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance
open scoped NNReal ENNReal Topology BigOperators

namespace FPPLattice

theorem reg_prefixCost_mean_bound_of_atom_lt_half (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 6 ≤ N ∧
      ∀ t : ℝ, |t| ≤ 1 → ∀ n : ℕ, N ≤ n →
      ∀ (γ : Config 1 → (latticeGraph 1).Walk 0 (regTarget n t)),
      (∀ w, MeasurableSet {ω | γ ω = w}) →
      (∀ᵐ ω ∂P, (γ ω).IsPath ∧ walkCost ω (γ ω) = passageTime ω 0 (regTarget n t)) →
      ∀ i : ℤ, 0 < i → i < n →
        let A := fun ω => regPrefixCost μ t (deriv (slopeCost μ) t) i ω (γ ω)
        Integrable A P ∧ Integrable (fun ω => A ω ^ 2) P ∧
        (∫ ω, A ω ^ 2 ∂P) ≤ C * (n : ℝ) ^ 2 ∧ |∫ ω, A ω ∂P| ≤ C * scaleR μ n t := by
  exact reg_prefixCost_mean_bound_of_atom_lt_half_of_inputs
    @reg_measure_low_le_of_atom_lt_half @int_passageTime_scaleR_bounds_of_atom_lt_half F hexp hatom
      P hP μ hμ

theorem reg_measure_firstHit_outside_window_le_of_atom_lt_half (F : Measure ℝ≥0)
  [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∀ η : ℝ, 0 < η → ∀ p : ℝ, 0 < p → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 6 ≤ N ∧
      ∀ t : ℝ, |t| ≤ 1 → ∀ n : ℕ, N ≤ n →
      ∀ (γ : Config 1 → (latticeGraph 1).Walk 0 (regTarget n t)),
      (∀ w, MeasurableSet {ω | γ ω = w}) →
      (∀ᵐ ω ∂P, (γ ω).IsPath ∧ walkCost ω (γ ω) = passageTime ω 0 (regTarget n t)) →
        P {ω | ∃ i ∈ regMiddle n, ∃ y : ℤ, regFirstHit i (γ ω) = some (vtx i y) ∧
          y ∉ regHeights μ η n t i} ≤ ENNReal.ofReal (C * (n : ℝ) ^ (-p)) := by
  exact reg_measure_firstHit_outside_window_le_of_atom_lt_half_of_inputs
    @reg_measure_low_le_of_atom_lt_half @int_passageTime_scaleR_bounds_of_atom_lt_half F hexp hatom
      P hP μ hμ

theorem reg_small_history_of_atom_lt_half (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ (L : ℕ) (M a₀ ε lam γ c C : ℝ) (hL : 2 ≤ L),
      0 < a₀ ∧ 2 * a₀ + 1 < M ∧ 0 < ε ∧ 0 < lam ∧ 0 < γ ∧ 0 < c ∧ 0 < C ∧
      ∀ η : ℝ, 0 < η → ∀ δ : ℝ, 0 < δ → ∃ (N : ℕ) (_hN : 6 ≤ N),
      ∀ (n : ℕ) (_hn : N ≤ n), ∀ t : ℝ, |t| ≤ 1 →
      ∀ (γpath : Config 1 → (latticeGraph 1).Walk 0 (regTarget n t)),
      (∀ w, MeasurableSet {ω | γpath ω = w}) →
      (∀ᵐ ω ∂P, (γpath ω).IsPath ∧ walkCost ω (γpath ω) = passageTime ω 0 (regTarget n t)) →
        let J := regHistoryIndices L n
        let H := fun i y => regHistory μ t (deriv (slopeCost μ) t) M a₀ ε L n hL (by omega) i y
        c * Real.log n ≤ J.card ∧
        (∀ i ∈ regMiddle n, ∀ y : ℤ, StronglyMeasurable[regPast i] (H i y) ∧
          Integrable (H i y) P ∧ Integrable (fun ω => Real.exp (-lam * H i y ω)) P ∧
          (∫ ω, Real.exp (-lam * H i y ω) ∂P) ≤ Real.exp (-γ * J.card)) ∧
        (∑ i ∈ regMiddle n, ∑ y ∈ regHeights μ η n t i,
           ∫ ω in {ω | regFirstHit i (γpath ω) = some (vtx i y)}, H i y ω ∂P) /
             (regMiddle n).card ≤ δ * J.card := by
  exact reg_small_history_of_atom_lt_half_of_inputs
    @reg_measure_low_le_of_atom_lt_half @int_passageTime_scaleR_bounds_of_atom_lt_half
    @reg_history_test_of_atom_lt_half @reg_measure_geodesic_direction_failure_le
    @int_scaleR_growth_and_isC1HolderOnCircle F hexp hatom P hP μ hμ

end FPPLattice
