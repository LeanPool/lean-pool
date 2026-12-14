/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowTest.Defs
public import LeanPool.FPPFluctuations.Lattice.PowCopy.Defs
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.MinWeight
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Lattice.PowRare
import LeanPool.FPPFluctuations.Lattice.CorErase
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Percolation.BondCriticalProb

/-! Rare contacts and large movement charges from power.tex, lines 234–248, 381–387 and 427. -/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators

namespace FPPLattice

open CurvatureVariance

open scoped Classical in
theorem pow_rare_contact_of_contactBound
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hzero : F {0} < ENNReal.ofReal (bondCriticalProb 1))
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (κ a : ℝ) (hκ : 0 < κ) (ha : 0 < a)
    (hcontact : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      ∀ (I₁ I₂ : Finset ℤ) (g₁ g₂ f : ℤ → ℝ),
        PowOrderedOffers μ κ I₁ I₂ g₁ g₂ f →
        ∀ h : ℝ, 1 ≤ h →
          (powCompetition n I₁ I₂ g₁ g₂ f).contactMass P h ≤
            ENNReal.ofReal (C * Real.exp (C * h / (Real.log (2 + h)) ^ (a)))) :
    ∃ (K : ℕ) (A : ℝ), 2 ≤ K ∧ 0 < A ∧
    ∀ C₀ : ℝ, 0 < C₀ → ∃ l₀ c C : ℝ, 2 ≤ l₀ ∧ 0 < c ∧ 0 < C ∧
      ∀ n : ℕ, 2 ≤ n → ∀ (I₁ I₂ : Finset ℤ) (g₁ g₂ f : ℤ → ℝ),
      PowOrderedOffers μ κ I₁ I₂ g₁ g₂ f → ∀ l : ℝ, l₀ ≤ l →
      (∫⁻ lag : ℝ, ∑' x : Vertex 1, P {ω |
        (powCompetition n I₁ I₂ g₁ g₂ f).IsContact ω lag (C₀ * l) x ∧
        ∃ y ∈ stripCompareBox x 1, ¬ PowRegularFrom μ n y K A a l ω}) ≤
          ENNReal.ofReal (C * Real.exp (-(c * l / (Real.log l) ^ (4 * a / 10)))) ∧
      (∀ m : ℕ, 1 ≤ m → m ≤ C₀ * l →
        (∫⁻ lag : ℝ, ∫⁻ ω, ∑' x : Vertex 1,
          if C * l < powMoveCharge n m x ω ∧
            (powCompetition n I₁ I₂ g₁ g₂ f).IsContact ω lag (powMoveCharge n m x ω) x then
            ENNReal.ofReal (powMoveCharge n m x ω) else 0 ∂P) ≤
          ENNReal.ofReal (C * Real.exp (-(c * l / (Real.log l) ^ (4 * a / 10))))) :=
  pow_rare_contact_of_contactBound_of_inputs cor_lintegral_erase_le
    F hexp hzero P hP μ hμ κ a hκ ha hcontact

end FPPLattice
