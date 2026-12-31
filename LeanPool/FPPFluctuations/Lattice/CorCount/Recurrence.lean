/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.CorCount
import LeanPool.FPPFluctuations.Lattice.CorActivate.SharedWitness
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Percolation.BondCriticalProb

/-! The contact-mass recurrence using the shared witnesses for activation and the bad-chain tail. -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance

theorem corContactMass_le_recurrence_of_rate_witness
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hzero : F {0} < ENNReal.ofReal (bondCriticalProb 1))
    (hgap : ∃ c : ℝ, 0 < c ∧ ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P], IsIIDWeights P F →
      ∀ μ : PtNorm 1, IsTimeConstant P μ → ∀ a b : ℝ,
        ((minWeight F : ℝ) + c) * (|a| + |b|) ≤ μ.val (pt2 a b)) (P : Measure (Config 1))
          [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (κ : ℝ) (hκ : 0 < κ) :
    ∃ aMax C c D M : ℝ, 0 < aMax ∧ 2 ≤ C ∧ 0 < c ∧ 1 ≤ D ∧ 1 ≤ M ∧
      ∀ (k N : ℤ), |k| ≤ 1 → 2 ≤ N →
      ∀ (S T : Finset ℤ) (G H f : ℤ → ℝ),
        corOrderedOffers S T G H (corVertical μ k - κ) →
        (∀ x y : ℤ, |f x - f y| ≤ (corVertical μ k - κ) * |(x : ℝ) - y|) →
        ∀ (b L h : ℝ) (j : ℕ), 0 < b → b ≤ 1 → 2 ≤ L → C * (L / b) ^ D ≤ h →
          let R : ℕ := 2 ^ j
          let ℓ := ⌈L * h⌉₊
          C * ℓ ≤ (R : ℝ) →
          (∀ z : {z : Vertex 1 // z ≠ 0}, corRadius k z.val = ℓ →
            ∃ a ∈ Ioo 0 aMax,
              corRate P μ k z a = ((b * h / ℓ : ℝ) : EReal) ∧
              ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ a →
                corRate P μ k z t ≤ corRate P μ k z s +
                  ((b / (100 * M) * (t - s) : ℝ) : EReal)) →
          corContactMass P k N S T G H f h ≤
            ENNReal.ofReal (C * (R : ℝ) ^ 6 * Real.exp ((6 / 5 : ℝ) * b * h)) +
            ENNReal.ofReal (C * Real.exp (-(c * R / L ^ D))) *
              ((R : ℝ≥0∞) ^ 3 + corContactMass P k N S T G H f (C * R)) +
            ∑' i : ℕ, ENNReal.ofReal (C * Real.exp (-(c * (2 : ℝ) ^ (j + i)))) *
              (((2 : ℝ≥0∞) ^ (j + i)) ^ 3 +
                corContactMass P k N S T G H f (C * (2 : ℝ) ^ (j + i))) := by
  exact corContactMass_le_recurrence_of_rate_witness_of_inputs
    ae_cor_exists_activation_with_badChain_tail F hexp hzero hgap P hP μ hμ κ hκ

end FPPLattice
