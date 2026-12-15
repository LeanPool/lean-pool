/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Marks.Defs.Boxes
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
import LeanPool.FPPFluctuations.Curvature.Marks.Tubes.Target
import LeanPool.FPPFluctuations.Curvature.Marks.Units.Finw08
import LeanPool.FPPFluctuations.Curvature.Natural.Swap.Finw08

/-! Unconditional exports for CM-TUBES. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology BigOperators

/-- CM-TUBES (v:diff, v:S, v:target; pl:4503–4528): along one admissible curve, the strength rule
keeps the tube minimum within `3 B₂ Q_s` of the target line `(−S + b) Q j/K`. -/
theorem tubeMin_target
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (h₀ : ℝ) (hh₀ : 0 < h₀) (hh₀' : h₀ < 1 / 10000)
    (D δ₀ : ℝ) (hD : 2 ≤ D) (hδ₀ : 0 < δ₀) (hδ₀' : δ₀ < 1)
    (c₁ A A₂ D₁ : ℝ) (hc₁ : 0 < c₁) (hA : 1 ≤ A) (_hA₂ : 1 ≤ A₂) (hD₁ : 1 ≤ D₁) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → (∃ b : ℕ, K = 2 ^ b) →
      ∀ H₁ B₁ B₂ : ℝ, Cs * Real.log K ^ A ≤ H₁ → H₁ ≤ B₁ → 20 * B₁ ≤ B₂ →
      B₂ ≤ Real.log K ^ A₂ →
      ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ r ∈ markRadii h₀ k,
      ∀ α : ℝ, (α = 1 ∨ α = 1 / 2) → ∀ (i₀ : ℤ) (ℓ : ℕ), ((ℓ : ℝ) * (k ^ 19 : ℕ) = α * r) →
      2 ^ 8 * K ∣ ℓ → ∀ y₀ : ℤ, ∀ (ω : Config 1) (ω' : ℕ × ℤ × Fin 2 → Config 1),
      ChannelSuccess μ t (k ^ 19) i₀ ℓ y₀ K D c₁ (Real.log K ^ A)
        (scaleW μ (shortLen (k ^ 19) ℓ K) t) (D₁ * scaleW μ (shortLen (k ^ 19) ℓ K) t)
        (scaleR μ (shortLen (k ^ 19) ℓ K) t) (scaleW μ r t) H₁ B₁ B₂
        (fun m => scaleR μ (m * shortLen (k ^ 19) ℓ K) t) ω ω' →
      ∀ (f : ℝ → ℝ) (b : ℝ), (∀ a ∈ Set.Icc (0 : ℝ) α, |f a| ≤ D) →
        LipschitzOnWith (Real.toNNReal D) f (Set.Icc (0 : ℝ) α) → |b| ≤ D →
        ∀ j : ℕ, j ≤ K →
          let S := 4 * B₁ * K * scaleR μ (shortLen (k ^ 19) ℓ K) t / scaleR μ r t
          let σ := (-S + b) * scaleR μ r t
          let U := fun i : ℕ => tubeMin μ t r α δ₀ (k ^ 19) i₀ ℓ y₀ K i f
            (gluedField t (k ^ 19) i₀ y₀ ℓ K (scaleW μ (shortLen (k ^ 19) ℓ K) t)
              (D₁ * scaleW μ (shortLen (k ^ 19) ℓ K) t) ω ω'
              (curveChoice α K f (scaleW μ (shortLen (k ^ 19) ℓ K) t) (scaleW μ r t)
                (strengthRule μ t r α δ₀ (k ^ 19) i₀ ℓ y₀ K f
                  (scaleW μ (shortLen (k ^ 19) ℓ K) t) (D₁ * scaleW μ (shortLen (k ^ 19) ℓ K) t)
                  (scaleW μ r t) σ ω ω' i)))
          ∃ u : ℝ, U j = (u : EReal) ∧
            |u - σ * j / K| ≤ 3 * B₂ * scaleR μ (shortLen (k ^ 19) ℓ K) t := by
  exact @tubeMin_target_of_inputs
    @channel_units
    @scaleR_growth
    F _ hU P _ hP μ hμ h₀ hh₀ hh₀' D δ₀ hD hδ₀ hδ₀' c₁ A A₂ D₁ hc₁ hA _hA₂ hD₁

end FPPCurvature
