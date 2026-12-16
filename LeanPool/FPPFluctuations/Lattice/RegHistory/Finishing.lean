/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.RegHistory.Fields
public import Mathlib.Analysis.Calculus.Deriv.Basic
import LeanPool.FPPFluctuations.Lattice.RegHistory
import LeanPool.FPPFluctuations.Lattice.RegPowers.Finishing
import LeanPool.FPPFluctuations.Lattice.RegSoft.Finishing

/-! Unconditional exports for REG-HISTORY. -/

public section

namespace FPPLattice

open CurvatureVariance Filter MeasureTheory ProbabilityTheory Set

open scoped NNReal ENNReal Topology BigOperators

theorem reg_history_test_of_atom_lt_half (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ (L : ℕ) (M a₀ ε lam γ c C : ℝ) (hL : 2 ≤ L),
      0 < a₀ ∧ 2 * a₀ + 1 < M ∧ 0 < ε ∧ 0 < lam ∧ 0 < γ ∧ 0 < c ∧ 0 < C ∧
      ∃ (N : ℕ) (_hN : 6 ≤ N),
      ∀ (n : ℕ) (_hn : N ≤ n), ∀ t : ℝ, |t| ≤ 1 → ∀ i y : ℤ,
        let b := deriv (slopeCost μ) t
        let J := regHistoryIndices L n
        let H := regHistory μ t b M a₀ ε L n hL (by omega) i y
        c * Real.log n ≤ J.card ∧ StronglyMeasurable[regPast i] H ∧
        Integrable H P ∧ Integrable (fun ω => H ω ^ 2) P ∧
        Integrable (fun ω => Real.exp (-lam * H ω)) P ∧
        (∫ ω, H ω ^ 2 ∂P) ≤ C * (J.card : ℝ) ^ 2 ∧
        (∫ ω, Real.exp (-lam * H ω) ∂P) ≤ Real.exp (-γ * J.card) ∧
        (∀ᵐ ω ∂P, ∀ hgt : ℕ → ℤ, hgt 0 = y →
          H ω ≤ ∑ l ∈ J,
            (∑ j ∈ Finset.range (l + 1),
              (regStripCost μ t b (i - (regLag L n j : ℤ)) (i - (regLag L n (j + 1) : ℤ))
                (hgt j) (hgt (j + 1)) ω).toReal) / regLagScale μ t L n l) := by
  exact reg_history_test_of_atom_lt_half_of_inputs
    @reg_soft_mean_and_deficit_of_atom_lt_half @reg_tangent_and_scale_powers_of_atom_lt_half F hexp
    hatom P hP μ hμ

end FPPLattice
