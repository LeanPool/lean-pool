/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicOppositePanelReindex
public import LeanPool.NoisyCubicShell.U1.CubicOppositePanelHaarReindex
public import LeanPool.NoisyCubicShell.U1.CubicOppositeUpperRisk
public import LeanPool.NoisyCubicShell.U1.CubicOppositePanelDecisionReduction

/-! # Cubic Opposite Panel Experiment -/

@[expose] public section

namespace U1.N5
open Finset U1.Chi U1.OpenFace Submodule
noncomputable section
attribute [local instance] Classical.propDecidable

instance lowerPanelDualFintype (R : ℕ) : Fintype (LowerPanelDual R) :=
  Fintype.ofFinite _

/-- A lower panel ground character, heat bits and detector bits, indexed on the actual panel. -/
abbrev LowerPanelLatent (R : ℕ) :=
  LowerPanelDual R × ((OppositePanelIndex R → Bit) × (OppositePanelIndex R → Bool))

/-- The normalized label of the indexed lower panel site, as an element of its panel span. -/
def lowerPanelLabel (R : ℕ) (i : OppositePanelIndex R) : lowerPanelSpan R :=
  ⟨oppositePanelNormalizedLabel R (lowerPanelSite R i.1 i.2),
    subset_span (Set.mem_range_self i)⟩

/-- The normalized center label, as an element of the lower panel span. -/
def lowerPanelCenter (R : ℕ) : lowerPanelSpan R :=
  ⟨oppositePanelNormalizedLabel R 0, centerPanelNormalizedLabel_mem_lowerPanelSpan R⟩

/-- Product mass of a uniform lower panel character, the joint panel heat law
and the detector word.
-/
def lowerPanelMass (R : ℕ) (u : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1) (δ : ℝ) :
    LowerPanelLatent R → ℝ :=
  spinDataProduct (fun _ : LowerPanelDual R => 1 / (Nat.card (LowerPanelDual R) : ℝ))
    (spinDataProduct
      (selectedThermalAtom u hu hs (fun i : OppositePanelIndex R => lowerPanelSite R i.1 i.2))
      (physicalDetectorMass δ))

/-- Add the ground character reading, heat bit and detector flip at one lower panel site. -/
def lowerPanelRead (R : ℕ) (z : LowerPanelLatent R) (i : OppositePanelIndex R) : Bit :=
  z.1 (lowerPanelLabel R i) + z.2.1 i + detectorBit (z.2.2 i)

/-- Add the supplied orientation bit only to the reading at the corner index `(0, 0)`. -/
def orientLowerPanelRead (R : ℕ) (b : Bit) (w : OppositePanelIndex R → Bit)
    (i : OppositePanelIndex R) : Bit :=
  w i + (if i = (0, 0) then b else 0)

theorem orientLowerPanelRead_involutive (R : ℕ) (b : Bit) :
    Function.Involutive (orientLowerPanelRead R b) :=
  by
  intro w
  funext i
  unfold orientLowerPanelRead
  rw [add_assoc, bit_add_self_eq_zero, add_zero]

/-- The lower panel word with its corner adjusted by the character value on the shared label. -/
def lowerPanelOrientedRead (R : ℕ) (z : LowerPanelLatent R) : OppositePanelIndex R → Bit :=
  orientLowerPanelRead R (z.1 (lowerPanelKey R)) (lowerPanelRead R z)

/-- The ground character evaluated on the sum of the center label and the shared label. -/
def lowerPanelOrientedTarget (R : ℕ) (z : LowerPanelLatent R) : Bit :=
  z.1 (lowerPanelCenter R + lowerPanelKey R)

/-- Minimum weighted decision error for the oriented target over lower panel word rules. -/
def lowerPanelOrientedRisk (R : ℕ) (u : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1) (δ : ℝ) : ℝ :=
  finiteBitMinimum fun d : (OppositePanelIndex R → Bit) → Bit =>
    bitRisk (lowerPanelMass R u hu hs δ) (d ∘ lowerPanelOrientedRead R)
      (lowerPanelOrientedTarget R)

/-- Regroup the heat words, characters and detector words into one latent state per panel. -/
def panelLatentArrange (R : ℕ) :
    (((OppositePanelIndex R → Bit) × (OppositePanelIndex R → Bit)) ×
        ((LowerPanelDual R × UpperPanelDual R) ×
          ((OppositePanelIndex R → Bool) × (OppositePanelIndex R → Bool)))) ≃
      LowerPanelLatent R × UpperPanelLatent R
    where
  toFun z := ((z.2.1.1, z.1.1, z.2.2.1), (z.2.1.2, z.1.2, z.2.2.2))
  invFun z := ((z.1.2.1, z.2.2.1), ((z.1.1, z.2.1), (z.1.2.2, z.2.2.2)))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Group the extra bit with the packet character while retaining both heat words
and the detector word.
-/
def panelGroundNoiseArrange (R : ℕ) :
    OppositePanelIndependentLatent R × Bit ≃
      (((OppositePanelIndex R → Bit) × (OppositePanelIndex R → Bit)) ×
        ((CubicGroundDual (puncturePacket (oppositePanelNativeSites R)) × Bit) ×
          (↥(oppositePanelNativeSites R) → Bool)))
    where
  toFun z := (z.1.1, (z.1.2.1, z.2), z.1.2.2)
  invFun z := ((z.1, z.2.1.1, z.2.2), z.2.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Literal finite reindexing from the two-panel latent plus one redundant
fair bit to the independent oriented lower latent and upper latent. -/
def oppositePanelProductEquiv (R : ℕ) (hR : 0 < R) (τ : LowerPanelDual R)
    (hτ : τ (lowerPanelKey R) = 1) :
    OppositePanelIndependentLatent R × Bit ≃ LowerPanelLatent R × UpperPanelLatent R :=
  ((panelGroundNoiseArrange R).trans
        ((Equiv.refl _).prodCongr
          ((oppositePanelPacketExtraKeyEquiv R τ hτ).prodCongr
            (oppositePanelWordEquiv R hR Bool)))).trans
    (panelLatentArrange R)

theorem oppositePanelProductEquiv_apply (R : ℕ) (hR : 0 < R) (τ : LowerPanelDual R)
    (hτ : τ (lowerPanelKey R) = 1) (z : OppositePanelIndependentLatent R × Bit) :
    oppositePanelProductEquiv R hR τ hτ z =
      (let c := oppositePanelNormalizedCharacter R z.1.2.1
      let p := oppositePanelDualRestrict R c
      let e := oppositePanelWordEquiv R hR Bool z.1.2.2
      ((p.1 + (z.2 + c (oppositePanelKey R)) • τ, z.1.1.1, e.1), (p.2, z.1.1.2, e.2))) :=
  rfl

theorem oppositePanelProductEquiv_mass (R : ℕ) (hR : 0 < R) (τ : LowerPanelDual R)
    (hτ : τ (lowerPanelKey R) = 1) (u : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1) (δ : ℝ)
    (z : OppositePanelIndependentLatent R × Bit) :
    spinDataProduct (oppositePanelIndependentMass R u hu hs δ) (fun _ : Bit => 1 / 2) z =
      spinDataProduct (lowerPanelMass R u hu hs δ) (upperPanelMass R u hu hs δ)
        (oppositePanelProductEquiv R hR τ hτ z) :=
  by
  rw [oppositePanelProductEquiv_apply]
  unfold oppositePanelIndependentMass lowerPanelMass upperPanelMass upperPanelHeatDetectorMass
  simp only [spinDataProduct]
  rw [oppositePanelDetector_split R hR]
  have h := oppositePanelPacketExtraKeyEquiv_mass R τ hτ z.1.2.1
  convert
      congrArg
        (fun y =>
          y *
            (selectedThermalAtom u hu hs
                    (fun i : OppositePanelIndex R => lowerPanelSite R i.1 i.2) z.1.1.1 *
                  selectedThermalAtom u hu hs
                    (fun i : OppositePanelIndex R => upperPanelSite R i.1 i.2) z.1.1.2 *
                physicalDetectorMass δ (oppositePanelWordEquiv R hR Bool z.1.2.2).1 *
              physicalDetectorMass δ (oppositePanelWordEquiv R hR Bool z.1.2.2).2))
        h using
      1 <;>
    ring

theorem bitRisk_add_unused_bit {A : Type*} [Fintype A] (μ : A → ℝ) (d t : A → Bit) :
    bitRisk (spinDataProduct μ (fun _ : Bit => 1 / 2)) (d ∘ Prod.fst) (t ∘ Prod.fst) =
      bitRisk μ d t :=
  by
  unfold bitRisk finiteEventMass spinDataProduct
  rw [Fintype.sum_prod_type (α₁ := A)]
  apply sum_congr rfl
  intro a _
  by_cases h : d a ≠ t a
  · simp [h]
    ring
  · simp [h]

end
end U1.N5
