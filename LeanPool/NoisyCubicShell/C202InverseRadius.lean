/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.C202OpenFace
public import LeanPool.NoisyCubicShell.C202PearsonBinding
public import Mathlib.Analysis.Asymptotics.Defs

/-! # Inverse Radius -/

public section

namespace C202
open Filter
open scoped Topology

/-- Explicit weak-channel converse for the physical shell-only Bayes decision. -/
theorem weakPrediction (r : ℕ) (u δ : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1) (hδ₀ : 0 ≤ δ)
    (hδ₁ : δ ≤ 1) {a₀ : ℝ} (ha : biasScale r (δ ^ 2) ≤ a₀) (ha₁ : a₀ < 1) :
    0 ≤ 1 / 2 - bayesRisk (r + 1) u δ ∧
      1 / 2 - bayesRisk (r + 1) u δ ≤
        Real.sqrt (16 / sideLength r * (a₀ / (1 - a₀) ^ 2)) / 2 :=
  by
  rw [bayesRisk_eq_native (r + 1) u hu hs]
  exact U1.Chi.cubicSelectedHaarRisk_weak r u hu hs δ hδ₀ hδ₁ ha ha₁

/-- The actual shell-only risk tends to chance and the heat-retaining joint law smooths. -/
theorem weakLimits (u : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1) (δ : ℕ → ℝ) (hδ₀ : ∀ r, 0 ≤ δ r)
    (hδ₁ : ∀ r, δ r ≤ 1) {a₀ : ℝ} (ha₀ : 0 ≤ a₀) (ha₁ : a₀ < 1)
    (ha : ∀ᶠ r in atTop, biasScale r ((δ r) ^ 2) ≤ a₀) :
    Tendsto (fun r => bayesRisk (r + 1) u (δ r)) atTop (𝓝 (1 / 2 : ℝ)) ∧
      Tendsto (fun r => jointPearson (r + 1) u (δ r)) atTop (𝓝 0) :=
  by
  constructor
  · exact
      (U1.Chi.cubicSelectedHaarRisk_weak_limit u hu hs δ hδ₀ hδ₁ ha₁ ha).congr
        (fun r => (bayesRisk_eq_native (r + 1) u hu hs (δ r)).symm)
  · have hδ : ∀ᶠ r in atTop, |δ r| ≤ 1 :=
      .of_forall fun r => by rw [abs_of_nonneg (hδ₀ r)]; exact hδ₁ r
    exact
      (U1.Chi.selectedJointPearson_weak_limit u hu hs δ hδ ha₀ ha₁ ha).congr
        (fun r => (jointPearson_eq_native r u (δ r) hu hs).symm)

/-- For every physical heat pattern the conditional target-and-shell divergence is the same.
-/
theorem conditionalPatternIndependence (r : ℕ) (δ : ℝ) (hδ : |δ| ≤ 1)
    (τ₁ τ₂ : Phase (r + 1)) :
    conditionalPearson (r + 1) δ τ₁ = conditionalPearson (r + 1) δ τ₂ := by
  simp only [conditionalPearson_eq_native r δ hδ]

/-- Matching strong-channel limit and achievability by a decision on the open negative face.
-/
theorem strongPrediction (u B : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1)
    (hAct : 157464 * (u * Real.exp (8 * 3 * B)) ≤ 1 / 9) (hB : 131072 ≤ B) (δ : ℕ → ℝ)
    (hδ₀ : ∀ R, 0 ≤ δ R) (hδ₁ : ∀ R, δ R ≤ 1)
    (hScale : ∀ᶠ R : ℕ in atTop, 52428800 ≤ (δ R) ^ 2 * (R : ℝ)) :
    Tendsto (fun R => bayesRisk R u (δ R)) atTop (𝓝 ((1 - magnetization u) / 2)) ∧
      ∃ D : ∀ R, OpenFaceWord R → Bit,
        Tendsto (fun R => decisionRisk R u (δ R) (D R ∘ observeOpenFace R)) atTop
          (𝓝 ((1 - magnetization u) / 2)) :=
  by
  refine ⟨?_, decisionRisk_face_tendsto u B hu hs hAct hB δ hδ₀ hδ₁ hScale⟩
  rw [magnetization_eq_native u hu hs]
  exact
    (U1.Chi.cubicSelectedHaarRisk_strong_verified u B hu hs hAct hB δ hδ₀ hδ₁ hScale).congr
      (fun R => (bayesRisk_eq_native R u hu hs (δ R)).symm)

/--
The least admissible squared bias is attained and bounded above and below at inverse radius.
-/
theorem inverseRadiusThreshold (u B : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1)
    (hAct : 157464 * (u * Real.exp (8 * 3 * B)) ≤ 1 / 9) (hB : 131072 ≤ B) {e : ℝ}
    (heq : (1 - magnetization u) / 2 < e) (he : e < 1 / 2) :
    (∀ᶠ r : ℕ in atTop,
        ∃ α : ℝ,
          IsLeast (admissible (r + 1) u e) α ∧
            (1 / (1152 * Real.exp 1)) / ((r : ℝ) + 1) ≤ α ∧ α ≤ 52428800 / ((r : ℝ) + 1)) ∧
      (fun r : ℕ => sInf (admissible (r + 1) u e)) =Θ[atTop]
        (fun r : ℕ => 1 / ((r : ℝ) + 1)) :=
  by
  rw [magnetization_eq_native u hu hs] at heq
  simp only [admissible_eq_native _ _ _ hu hs]
  exact
    ⟨U1.Chi.cubicSelected_minSquaredBias_bounds u B hu hs hAct hB heq he,
      U1.Chi.cubicSelected_minSquaredBias_isTheta u B hu hs hAct hB heq he⟩

end C202
