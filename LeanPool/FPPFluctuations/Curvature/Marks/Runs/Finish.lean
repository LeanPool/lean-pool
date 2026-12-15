/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Marks.Defs.Boxes
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
import LeanPool.FPPFluctuations.Curvature.Marks.Runs.Force
import LeanPool.FPPFluctuations.Curvature.Marks.Tubes.Finw08
import LeanPool.FPPFluctuations.Curvature.Marks.Units.Finw08
import LeanPool.FPPFluctuations.Curvature.Natural.Swap.Finw08

/-! Unconditional forcing theorem for CM-RUNS. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice MeasureTheory
open scoped NNReal

/-- CM-RUNS (v:run, v:lengths, v:bridge, v:switch, v:total, v:one, proof of (b); pl:4564–4619), one
environment: the rule's choice is a choice of the list, and (b) holds in the glued field, with the
strengthened motion estimate (AUD-P3 P15): every layered walk of the interval that VISITS a chosen
  box
(`VisitsBox`) with scaled cost at most `−S + H` stays within `ε` of one curve at EVERY vertex. -/
theorem channelChoice_forces (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (h₀ : ℝ) (hh₀ : 0 < h₀) (hh₀' : h₀ < 1 / 10000)
    (D δ₀ H ε : ℝ) (hD : 2 ≤ D) (hδ₀ : 0 < δ₀) (hδ₀' : δ₀ < 1) (hH : D + 1 ≤ H)
    (hε : 0 < ε) (hε' : ε < δ₀ / 20)
    (c₁ A A₂ D₁ : ℝ) (hc₁ : 0 < c₁) (hA : 1 ≤ A) (hA₂ : 1 ≤ A₂) (hD₁ : 1 ≤ D₁) :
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
      ∀ (c : ℕ) (f : Fin c → ℝ → ℝ) (b : Fin c → ℝ), IsChannelData D δ₀ α f b →
        let w := scaleW μ (shortLen (k ^ 19) ℓ K) t
        let R := D₁ * scaleW μ (shortLen (k ^ 19) ℓ K) t
        let S := 4 * B₁ * K * scaleR μ (shortLen (k ^ 19) ℓ K) t / scaleR μ r t
        let Ach := channelChoice μ t r α δ₀ (k ^ 19) i₀ ℓ y₀ K w R (scaleW μ r t) S f b ω ω'
        let ω₁ := gluedField t (k ^ 19) i₀ y₀ ℓ K w R ω ω' Ach
        IsChannelChoice t (k ^ 19) i₀ y₀ ℓ K w R (scaleW μ r t) D Ach ∧
        ∀ (u v : Vertex 1) (p : (latticeGraph 1).Walk u v),
          IsLayeredWalk (k ^ 19) i₀ (i₀ + ℓ) p →
          VisitsBox (k ^ 19) (⋃ a ∈ Ach, candidateBox t (k ^ 19) i₀ y₀ ℓ K a.1 a.2.1 w R) p →
          reducedCost μ t (deriv (slopeCost μ) t) ω₁ p / scaleR μ r t ≤ -S + H →
          channelTime (k ^ 19) r i₀ u ≤ ε ∧ α - ε ≤ channelTime (k ^ 19) r i₀ v ∧
          ∃ l, (∀ z ∈ p.support,
              |channelHeight μ t r (k ^ 19) i₀ y₀ z - f l (channelTime (k ^ 19) r i₀ z)| ≤ ε) ∧
            -S + b l - ε ≤ reducedCost μ t (deriv (slopeCost μ) t) ω₁ p / scaleR μ r t := by
  exact @channelChoice_forces_of_inputs
    @channel_units
    @scaleR_growth
    @tubeMin_target
    F _ hU P _ hP μ hμ h₀ hh₀ hh₀' D δ₀ H ε hD hδ₀ hδ₀' hH hε hε'
    c₁ A A₂ D₁ hc₁ hA hA₂ hD₁

end FPPCurvature
