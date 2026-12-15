/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Marks.Defs.Boxes
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Curvature.Marks.VMain.Deterministic
import LeanPool.FPPFluctuations.Curvature.Marks.VMain.Main
import LeanPool.FPPFluctuations.Curvature.Marks.Old.Finw08
import LeanPool.FPPFluctuations.Curvature.Marks.Runs.Finish
import LeanPool.FPPFluctuations.Curvature.Marks.Tubes.Finw08

/-! Unconditional exports for the channel proposition and its deterministic core. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice MeasureTheory
open scoped NNReal ENNReal

/-- CM-RUNS + CM-FORCE (v:run … v:one, proof of (b) and (a); pl:4564–4621): the deterministic core
of v:main. On tests and joint success in every environment, with agreement on the common region,
for every admissible data some choice of candidates prescribes (a)–(b) in every environment. -/
theorem channel_deterministic (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (h₀ : ℝ) (hh₀ : 0 < h₀) (hh₀' : h₀ < 1 / 10000)
    (m : ℕ) (D δ₀ H ε : ℝ) (hD : 2 ≤ D) (hδ₀ : 0 < δ₀) (hδ₀' : δ₀ < 1) (hH : D + 1 ≤ H)
    (hε : 0 < ε) (hε' : ε < δ₀ / 20)
    (c₁ A A₂ D₁ : ℝ) (hc₁ : 0 < c₁) (hA : 1 ≤ A) (hA₂ : 1 ≤ A₂) (hD₁ : 1 ≤ D₁) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → (∃ b : ℕ, K = 2 ^ b) →
      ∀ H₁ B₁ B₂ : ℝ, Cs * Real.log K ^ A ≤ H₁ → H₁ ≤ B₁ → 20 * B₁ ≤ B₂ →
      B₂ ≤ Real.log K ^ A₂ →
      ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ r ∈ markRadii h₀ k,
      ∀ α : ℝ, (α = 1 ∨ α = 1 / 2) → ∀ (i₀ : ℤ) (ℓ : ℕ), ((ℓ : ℝ) * (k ^ 19 : ℕ) = α * r) →
      2 ^ 8 * K ∣ ℓ → ∀ y₀ : ℤ,
      10 * H ≤ 4 * B₁ * K * scaleR μ (shortLen (k ^ 19) ℓ K) t / scaleR μ r t ∧
      4 * B₁ * K * scaleR μ (shortLen (k ^ 19) ℓ K) t / scaleR μ r t ≤ 4 * B₁ * K ∧
      ∀ (ω : Fin m → Config 1) (ω' : Fin m → ℕ × ℤ × Fin 2 → Config 1),
      (∀ κ, ChannelSuccess μ t (k ^ 19) i₀ ℓ y₀ K D c₁ (Real.log K ^ A)
        (scaleW μ (shortLen (k ^ 19) ℓ K) t) (D₁ * scaleW μ (shortLen (k ^ 19) ℓ K) t)
        (scaleR μ (shortLen (k ^ 19) ℓ K) t) (scaleW μ r t) H₁ B₁ B₂
        (fun m => scaleR μ (m * shortLen (k ^ 19) ℓ K) t) (ω κ) (ω' κ)) →
      (∀ κ κ', ∀ e ∈ channelRegion μ t r (k ^ 19) i₀ ℓ y₀ D, ω κ e = ω κ' e) →
      (∀ κ κ', ∀ c ∈ channelCands K (scaleW μ (shortLen (k ^ 19) ℓ K) t) (scaleW μ r t) D,
        ∀ e ∈ edgesWithin (k ^ 19) (candidateBox t (k ^ 19) i₀ y₀ ℓ K c.1 c.2.1
          (scaleW μ (shortLen (k ^ 19) ℓ K) t) (D₁ * scaleW μ (shortLen (k ^ 19) ℓ K) t)),
        ω' κ c e = ω' κ' c e) →
      ∀ (c : ℕ) (f : Fin c → ℝ → ℝ) (b : Fin c → ℝ), IsChannelData D δ₀ α f b →
        ∃ Ach : Finset (ℕ × ℤ × Fin 2),
          IsChannelChoice t (k ^ 19) i₀ y₀ ℓ K (scaleW μ (shortLen (k ^ 19) ℓ K) t)
            (D₁ * scaleW μ (shortLen (k ^ 19) ℓ K) t) (scaleW μ r t) D Ach ∧
          ∀ κ, ChannelPrescribes μ t r α
            (4 * B₁ * K * scaleR μ (shortLen (k ^ 19) ℓ K) t / scaleR μ r t) H ε (k ^ 19) i₀ ℓ y₀
            f b (⋃ a ∈ Ach, candidateBox t (k ^ 19) i₀ y₀ ℓ K a.1 a.2.1
              (scaleW μ (shortLen (k ^ 19) ℓ K) t) (D₁ * scaleW μ (shortLen (k ^ 19) ℓ K) t))
            (gluedField t (k ^ 19) i₀ y₀ ℓ K (scaleW μ (shortLen (k ^ 19) ℓ K) t)
              (D₁ * scaleW μ (shortLen (k ^ 19) ℓ K) t) (ω κ) (ω' κ) Ach) := by
  exact @channel_deterministic_of_inputs
    @tubeMin_target
    @channelChoice_forces
    F _ hU P _ hP μ hμ h₀ hh₀ hh₀' m D δ₀ H ε hD hδ₀ hδ₀' hH hε hε'
    c₁ A A₂ D₁ hc₁ hA hA₂ hD₁

/-- Proposition v:main (pl:4444–4449), as one measurable witness event (pl:4449). The gain `S` is
chosen
after `k, t, r, α, ℓ` and before the initial cut `i₀` and offset `y₀` (AUD-P4c P7: y:main uses one
  gain
per row for both environments and fixes `S_*` before the problem and the sites; the deterministic
  core
gives `S = 4 B₁ K Q_s / Q_r`, a function of `ℓ, r, t`). -/
theorem channel_main (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (h₀ : ℝ) (hh₀ : 0 < h₀) (hh₀' : h₀ < 1 / 10000)
    (m : ℕ) (D δ₀ H ε η₀ : ℝ) (hD : 2 ≤ D) (hδ₀ : 0 < δ₀) (hδ₀' : δ₀ < 1) (hH : D + 1 ≤ H)
    (hε : 0 < ε) (hε' : ε < δ₀ / 20) (hη₀ : 0 < η₀) :
    ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 →
      ∀ r ∈ markRadii h₀ k, ∀ α : ℝ, (α = 1 ∨ α = 1 / 2) →
      ∀ ℓ : ℕ, ((ℓ : ℝ) * (k ^ 19 : ℕ) = α * r) →
      ∃ S : ℝ, 10 * H ≤ S ∧ S ≤ C ∧
      ∀ (i₀ y₀ : ℤ), ∃ (N : ℕ) (V : Fin N → Set (Vertex 1))
        (T : ∀ j : Fin N, LocalChange (fun _ : Edge 1 => F) (edgesWithin (k ^ 19) (V j))
          (ENNReal.ofReal C)),
        (N : ℝ) ≤ C ∧
        (∀ j, edgesWithin (k ^ 19) (V j) ⊆ channelRegion μ t r (k ^ 19) i₀ ℓ y₀ D) ∧
        (∀ j, (T j).IsDecreasing) ∧
        (∀ j, (T j).ReadsOutside (edgesWithin (k ^ 19) (V j))ᶜ) ∧
      ∃ (Pass : Set (Fin m → Config 1)) (E : Set ((Fin m → Config 1) × Fresh)),
        MeasurableSet Pass ∧ MeasurableSet E ∧
        (∀ Pm : Measure (Fin m → Config 1), IsProbabilityMeasure Pm →
          (∀ κ, Pm.map (fun ω => ω κ) = P) → Pm Passᶜ ≤ ENNReal.ofReal η₀) ∧
        (∀ ω ω' : Fin m → Config 1,
          (∀ κ, ∀ e ∈ layerBand (k ^ 19) i₀ (i₀ + ℓ), ω κ e = ω' κ e) →
          (ω ∈ Pass ↔ ω' ∈ Pass)) ∧
        (∀ ω ω' : Fin m → Config 1, ∀ u : Fresh,
          (∀ κ, ∀ e ∈ layerBand (k ^ 19) i₀ (i₀ + ℓ), ω κ e = ω' κ e) →
          ((ω, u) ∈ E ↔ (ω', u) ∈ E)) ∧
        ∀ ω ∈ Pass, (∀ κ κ', ∀ e ∈ channelRegion μ t r (k ^ 19) i₀ ℓ y₀ D, ω κ e = ω κ' e) →
          1 / 2 ≤ freshLaw {u | (ω, u) ∈ E} ∧
          ∀ u, (ω, u) ∈ E → ∀ (c : ℕ) (f : Fin c → ℝ → ℝ) (b : Fin c → ℝ),
            IsChannelData D δ₀ α f b → ∃ j : Fin N, ∀ κ,
              ChannelPrescribes μ t r α S H ε (k ^ 19) i₀ ℓ y₀ f b (V j)
                ((T j).toFun (ω κ, u)) := by
  exact @channel_main_of_inputs
    @channelOldTests_fail_le
    @channelChoice_forces
    F _ hU P _ hP μ hμ h₀ hh₀ hh₀' m D δ₀ H ε η₀ hD hδ₀ hδ₀' hH hε hε' hη₀

end FPPCurvature
