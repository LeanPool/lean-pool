/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Cylinder
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
import LeanPool.FPPFluctuations.Curvature.Approach.Cylinder.Main
import LeanPool.FPPFluctuations.Curvature.Stability.Twin.Finw09

/-! Cylinder tightness for useful laws. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

/-- o:cylinder (pl:4100–4110): there is `Γ` such that for large `H` and `k ≥ k₀`, `s/L = m ≥ H^Γ`
and
`0 ≤ v ≤ H^{−Γ}`, the conclusions `CylinderTight` hold with probability at least `1 − C/H`,
uniformly over the prices (and hence conditionally on any exterior that determines them; the
cylinder problem reads only the weights of the cylinder). Prices are real or `+∞` (never `⊥`); the
attainment premise ("a finite attained minimum almost surely when crossings are available",
pl:4101) is stated on the configurations with an available crossing (one inside the cylinder with a
finite price on its end pair). -/
theorem cylinderTight_of_useful (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ Γ C H₀ : ℝ, 0 < Γ ∧ 0 < C ∧ 0 < H₀ ∧ ∃ k₀ : ℕ, ∀ H : ℝ, H₀ ≤ H → ∀ k : ℕ, k₀ ≤ k →
      ∀ m : ℕ, H ^ Γ ≤ (m : ℝ) → ((m * k ^ 19 : ℕ) : ℝ) ≤ 4 * ((k ^ 20 : ℕ) : ℝ) ^ (1.01 : ℝ) →
      ∀ v : ℝ, 0 ≤ v → v ≤ H ^ (-Γ) → ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ (κ : ℤ) (h : ℝ) (D : EReal)
      (φ : ℤ → ℤ → EReal),
      (∀ y₀ y₁ : ℤ, φ y₀ y₁ ≠ ⊥) →
      (∀ᵐ ω ∂P, (∃ (y₀ y₁ : ℤ) (π : (latticeGraph 1).Walk (cutSite (k ^ 19) κ y₀)
            (cutSite (k ^ 19) (κ + m) y₁)),
          IsLayeredWalk (k ^ 19) κ (κ + m) π ∧
          (∀ w ∈ π.support, w ∈ cylinderRegion μ t (k ^ 19) m κ h D) ∧ φ y₀ y₁ ≠ ⊤) →
        ∃ (y₀ y₁ : ℤ) (π : (latticeGraph 1).Walk (cutSite (k ^ 19) κ y₀)
            (cutSite (k ^ 19) (κ + m) y₁)),
          IsLayeredWalk (k ^ 19) κ (κ + m) π ∧
          (∀ w ∈ π.support, w ∈ cylinderRegion μ t (k ^ 19) m κ h D) ∧ φ y₀ y₁ ≠ ⊤ ∧
          φ y₀ y₁ + ((reducedCost μ t (deriv (slopeCost μ) t) ω π : ℝ) : EReal) =
            cylinderValue μ t (k ^ 19) m κ h D φ ω) →
      P {ω | ¬ CylinderTight μ t (k ^ 19) m κ h D φ H v ω} ≤ ENNReal.ofReal (C / H) := by
  exact cylinderTight_of_useful_of_inputs
    (h_twinEvent_le_of_useful := @twinEvent_le_of_useful)
    F hU P hP μ hμ

end FPPCurvature
