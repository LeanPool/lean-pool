/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Curvature.Lower.Defs.Defs
public import LeanPool.FPPFluctuations.Lattice.PowTest.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Curvature.Contact.Basic.Contacts
import LeanPool.FPPFluctuations.Curvature.Found.Useful.Basic
import LeanPool.FPPFluctuations.Lattice.CorErase
import LeanPool.FPPFluctuations.Lattice.PowRare

/-! Rare contacts and large movement charges under a useful law (pl:1333–1345). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

open scoped Classical in
/-- `s:bad` and `s:big` (pl:1333–1345) under (U). -/
theorem rare_contact_of_useful
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ (K : ℕ) (A : ℝ), 2 ≤ K ∧ 0 < A ∧
    ∀ κ a : ℝ, 0 < κ → 0 < a → ContactBound P μ a →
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
          ENNReal.ofReal (C * Real.exp (-(c * l / (Real.log l) ^ (4 * a / 10))))) := by
  obtain ⟨K, A, hK, hA, hmain⟩ :=
    powRare_contact_uniform_of_inputs cor_lintegral_erase_le F hU.exp_moment hU.assumptionW.2
      P hP μ hμ
  refine ⟨K, A, hK, hA, fun κ a hκ ha hcb => ?_⟩
  exact hmain κ a hκ ha (powCompetition_contactMass_le_of_contactBound P μ a hcb κ hκ)

end FPPCurvature
