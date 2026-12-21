/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicSelectedHaarRisk
public import LeanPool.NoisyCubicShell.U1.PhysicalProductDetector

/-! # Cubic Verified Strong Prediction -/

@[expose] public section

namespace U1.Chi
open Finset Filter U1.OpenFace
open scoped Topology
noncomputable section

/-- Discharge the clean Cloud interface with the separately compiled exact
finite product measure theorem. This is the same detector law and same event. -/
theorem nativeDetectorContest_verified : NativeDetectorContest :=
  by
  intro W _ _ S hS δ h₀ h₁ bad hgood
  exact finite_physical_detector_contest S hS δ h₀ h₁ bad hgood

/-- Native strong half of the matching physical prediction scale: the actual
Haar+thermal+detector shell-only Bayes risk tends to the thermal error floor.
There is no remaining free detector, ground-law, or mixing premise. -/
theorem cubicSelectedHaarRisk_strong_verified (u B : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1)
    (hAct : 157464 * (u * Real.exp (8 * 3 * B)) ≤ 1 / 9) (hB : 131072 ≤ B) (δ : ℕ → ℝ)
    (hδ₀ : ∀ R, 0 ≤ δ R) (hδ₁ : ∀ R, δ R ≤ 1)
    (hScale : ∀ᶠ R : ℕ in atTop, 52428800 ≤ (δ R) ^ 2 * (R : ℝ)) :
    Tendsto (fun R => cubicSelectedHaarRisk R u hu hs (δ R)) atTop
      (𝓝 ((1 - selectedMagnetization u hu hs) / 2)) :=
  cubicSelectedHaarRisk_strong nativeDetectorContest_verified u B hu hs hAct hB δ hδ₀ hδ₁
    hScale

end
end U1.Chi
