/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.PhysicalDetectorPairedRisk
public import LeanPool.NoisyCubicShell.U1.CubicSelectedThermalRiskTransfer

/-! # Cubic Selected Detector Lower -/

@[expose] public section

namespace U1.Chi
open Finset U1.OpenFace

noncomputable section
attribute [local instance] Classical.propDecidable

/-- Actual selected physical readings on a finite list of sites. Compare
`selectedShellOutput` for the special case of the whole cubic shell. -/
def selectedCharacterReadings {G W : Type*} (q : W → Site) (g : G → RF →+ Bit)
    (heat : W → Bit) (data : G × (W → Bool)) : W → Bit := fun w =>
  g data.1 (siteM (q w)) + heat w + detectorBit (data.2 w)

/-- A fixed additive character that changes the target gives a lower bound for every
clean-target decision on the available physical readings. Only its actual
number of nonzero observed labels enters the bound. -/
theorem selectedCharacterReadings_cleanRisk_lower {H G W : Type*} [Fintype H] [Fintype G]
    [Fintype W] [DecidableEq W] (δ : ℝ) (h₀ : 0 ≤ δ) (h₁ : δ ≤ 1) (μ : H → ℝ)
    (hμ : ∀ h, 0 ≤ μ h) (hμN : ∑ h, μ h = 1) (ν : G → ℝ) (hν : ∀ c, 0 ≤ ν c)
    (hνN : ∑ c, ν c = 1) (q : W → Site) (g : G → RF →+ Bit) (label : RF) (ℓ : RF →+ Bit)
    (flip : G ≃ G) (hνflip : ∀ c, ν (flip c) = ν c) (hg : ∀ c, g (flip c) = g c + ℓ)
    (hℓ : ℓ label = 1) (heat : H → W → Bit) (d : H → (W → Bit) → Bit) :
    (1 - δ ^ 2) ^ (univ.filter fun w => ℓ (siteM (q w)) ≠ 0).card / 4 ≤
      bitRisk (spinDataProduct μ (spinDataProduct ν (physicalDetectorMass δ)))
        (fun p => d p.1 (selectedCharacterReadings q g (heat p.1) p.2))
        (fun p => g p.2.1 label) :=
  by
  have hword (c : G) (x : RF) : g (flip c) x = g c x + ℓ x := by rw [hg]; rfl
  exact
    physicalDetector_cleanRisk_lower δ h₀ h₁ μ hμ hμN ν hν hνN flip hνflip
      (fun c => g c label) (fun c w => g c (siteM (q w))) (fun w => ℓ (siteM (q w)))
      (fun c => by rw [hword, hℓ]) (fun c w => hword c _) heat d

/-- The attained clean and physical risks for the same actual available
readings satisfy the two-branch lower bound and its selected Gibbs transfer. -/
theorem selectedCharacterReadings_risk_min_lower {Z G W : Type*} [Fintype Z] [Fintype G]
    [Fintype W] [DecidableEq W] (u : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1) (Q : Z → Site)
    (z : Z) (a : W → Z) (hz : Q z = 0) (M : ℕ)
    (hfar : ∀ w, ¬cubicShort (3 * M) (Q z - Q (a w))) (δ : ℝ) (h₀ : 0 ≤ δ) (h₁ : δ ≤ 1)
    (ν : G → ℝ) (hν : ∀ c, 0 ≤ ν c) (hνN : ∑ c, ν c = 1) (g : G → RF →+ Bit) (label : RF)
    (ℓ : RF →+ Bit) (flip : G ≃ G) (hνflip : ∀ c, ν (flip c) = ν c)
    (hg : ∀ c, g (flip c) = g c + ℓ) (hℓ : ℓ label = 1) :
    let q := Q ∘ a
    let P :=
      spinDataProduct (selectedThermalAtom u hu hs Q)
        (spinDataProduct ν (physicalDetectorMass δ))
    let obs (p : (Z → Bit) × (G × (W → Bool))) := selectedCharacterReadings q g (p.1 ∘ a) p.2
    let reference (d : (W → Bit) → Bit) := bitRisk P (d ∘ obs) (fun p => g p.2.1 label)
    let physical (d : (W → Bit) → Bit) := bitRisk P (d ∘ obs) (fun p => g p.2.1 label + p.1 z)
    let m := selectedMagnetization u hu hs
    let L := (1 - δ ^ 2) ^ (univ.filter fun w => ℓ (siteM (q w)) ≠ 0).card / 4
    ∃ rp rc : ℝ,
      IsLeast (Set.range physical) rp ∧
        IsLeast (Set.range reference) rc ∧
          L ≤ rc ∧ m * L - (629856 * u) ^ M / (1 - 629856 * u) ≤ rp - (1 - m) / 2 :=
  by
  dsimp only
  let μ := selectedThermalAtom u hu hs Q
  let νd := spinDataProduct ν (physicalDetectorMass (W := W) δ)
  let read := selectedCharacterReadings (Q ∘ a) g
  let clean (data : G × (W → Bool)) := g data.1 label
  have hνd :=
    spinDataProduct_nonneg ν (physicalDetectorMass (W := W) δ) hν
      (physicalDetectorMass_nonneg δ h₀ h₁)
  have hνdN :=
    spinDataProduct_total ν (physicalDetectorMass (W := W) δ) hνN
      (physicalDetectorMass_total δ)
  obtain ⟨rp, rc, hp, hc, hb⟩ :=
    selectedThermal_risk_transfer_min u hu hs Q z a hz M hfar νd hνd hνdN read clean
  have hrc := hc.1
  obtain ⟨d, hd⟩ := hrc
  have hLower :=
    selectedCharacterReadings_cleanRisk_lower δ h₀ h₁ μ (selectedThermalAtom_nonneg u hu hs Q)
      (selectedThermalAtom_total u hu hs Q) ν hν hνN (Q ∘ a) g label ℓ flip hνflip hg hℓ
      (fun h => h ∘ a) (fun _ => d)
  have hLower' := hLower.trans_eq hd
  refine ⟨rp, rc, hp, hc, hLower', ?_⟩
  have h := mul_le_mul_of_nonneg_left hLower' (selectedMagnetization_pos u hu hs).le
  have hbound := (abs_le.mp hb).1
  linarith only [h, hbound]

end
end U1.Chi
