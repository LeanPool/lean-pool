/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicMissingBitObservation
public import LeanPool.NoisyCubicShell.U1.CubicOppositePanelLabels

/-! # Cubic Missing Bit Panels -/

@[expose] public section

namespace U1.Chi

open Finset U1.OpenFace

noncomputable section

/-- The original lower-panel indexing with the northeast corner removed. -/
abbrev MissingBitLowerIndex (R : ℕ) :=
  { i : OppositePanelIndex R // lowerPanelSite R i.1 i.2 ≠ lowerPanelCorner R }

/-- A punctured lower-panel reading, as a coordinate in the original shell. -/
def missingBitLowerReadSite (R : ℕ) (i : MissingBitLowerIndex R) : ↥(sites R) :=
  ⟨lowerPanelSite R i.val.1 i.val.2, oppositePanelSite_mem_sites R (Sum.inl i.val)⟩

/-- An upper-panel reading, as a coordinate in the original shell. -/
def missingBitUpperReadSite (R : ℕ) (i : OppositePanelIndex R) : ↥(sites R) :=
  ⟨upperPanelSite R i.1 i.2, oppositePanelSite_mem_sites R (Sum.inr i)⟩

private theorem missingBitLowerPanel_cover {R l : ℕ} (hl : 1 ≤ l) (hR : l ≤ 2 * R) {q : Site}
    (h : missingBitNortheastSquare (missingBitLowerAnchor R l) (l / 2) q) :
    ∃ i : MissingBitLowerIndex R, (missingBitLowerReadSite R i).val = q :=
  by
  obtain ⟨hx₀, hx₁, hy₀, hy₁, hz, _⟩ := h
  change (R : ℤ) - l ≤ q.1 at hx₀
  change q.1 ≤ (R : ℤ) - l + ((l / 2 : ℕ) : ℤ) at hx₁
  change (R : ℤ) - l ≤ q.2.1 at hy₀
  change q.2.1 ≤ (R : ℤ) - l + ((l / 2 : ℕ) : ℤ) at hy₁
  change q.2.2 = -(R : ℤ) - 0 at hz
  have hstrict : q.1 < (R : ℤ) := by omega
  have hp : q ∈ {p | IsZPanelSite R (-(R : ℤ)) p} :=
    ⟨by omega, hstrict.le, by omega, by omega, by omega⟩
  rw [← range_lowerPanelSite] at hp
  obtain ⟨i, hi⟩ := hp
  have hc : lowerPanelSite R i.1 i.2 ≠ lowerPanelCorner R :=
    by
    intro he
    exact hstrict.ne (congrArg Prod.fst (hi.symm.trans he))
  exact ⟨⟨i, hc⟩, hi⟩

private theorem missingBitUpperPanel_cover {R l : ℕ} (hR : l ≤ 2 * R) {q : Site}
    (h : missingBitNortheastSquare (missingBitUpperAnchor R) (l / 2) q) :
    ∃ i : OppositePanelIndex R, (missingBitUpperReadSite R i).val = q :=
  by
  obtain ⟨hx₀, hx₁, hy₀, hy₁, hz, _⟩ := h
  change -(R : ℤ) ≤ q.1 at hx₀
  change q.1 ≤ -(R : ℤ) + ((l / 2 : ℕ) : ℤ) at hx₁
  change -(R : ℤ) ≤ q.2.1 at hy₀
  change q.2.1 ≤ -(R : ℤ) + ((l / 2 : ℕ) : ℤ) at hy₁
  change q.2.2 = (R : ℤ) at hz
  have hp : q ∈ {p | IsZPanelSite R (R : ℤ) p} := ⟨hx₀, by omega, hy₀, by omega, hz⟩
  rw [← range_upperPanelSite] at hp
  exact hp

/-- The physical upper southwest corner is the key in the lower-corner normalization. -/
theorem missingBitUpperAnchor_normalizedLabel (R : ℕ) :
    oppositePanelNormalizedLabel R (missingBitUpperAnchor R) = oppositePanelRatio ^ (2 * R) :=
  by
  let zeroIndex : Fin (2 * R + 1) := ⟨0, by omega⟩
  have hsite : upperPanelSite R zeroIndex zeroIndex = missingBitUpperAnchor R := by
    simp [upperPanelSite, zeroIndex, missingBitUpperAnchor]
  rw [← hsite, upperPanelNormalizedLabel]
  simp [zeroIndex]

/-- The same bound, uniform in the radius and clean ground character, applies to
the literal punctured lower panel and the shared key on the literal upper panel.
Detector flips are indexed by the physical panel reads and selected heat may
remain jointly coupled to all the sites in the ambient packet. -/
theorem missingBitOppositePanels_polynomial (u : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1) (δ : ℝ)
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (k : ℕ) :
    ∃ D : ℝ,
      0 < D ∧
        ∀ {Z : Type} [Fintype Z] [DecidableEq Z] {R l : ℕ},
          1 ≤ l →
            l ≤ 2 * R →
              ∀ (Q : Z → Site) (a : ↥(sites R) → Z),
                (∀ i, Q (a i) = i.val) →
                  (∃ decode : (MissingBitLowerIndex R → Bit) → Bit,
                      ∀ C : RF →+ Bit,
                        bitRisk
                            (spinDataProduct (selectedThermalAtom u hu hs Q)
                              (physicalDetectorMass δ))
                            (fun x =>
                              decode
                                (missingBitRead Q (a ∘ missingBitLowerReadSite R) C x.1 x.2))
                            (fun _ => C (siteM (missingBitLowerAnchor R l))) ≤
                          D / (1 + (l : ℝ)) ^ k) ∧
                    (∃ decode : (OppositePanelIndex R → Bit) → Bit,
                      ∀ C : RF →+ Bit,
                        bitRisk
                            (spinDataProduct (selectedThermalAtom u hu hs Q)
                              (physicalDetectorMass δ))
                            (fun x =>
                              decode
                                (missingBitRead Q (a ∘ missingBitUpperReadSite R) C x.1 x.2))
                            (fun _ => C (siteM (missingBitUpperAnchor R))) ≤
                          D / (1 + (l : ℝ)) ^ k) :=
  by
  obtain ⟨D, hD, hRate⟩ := missingBitObservation_polynomial u hu hs δ hδ₀ hδ₁ k
  refine ⟨D, hD, ?_⟩
  intro Z _ _ R l hl hR Q a hQ
  constructor
  · apply hRate Q (a ∘ missingBitLowerReadSite R) (missingBitLowerAnchor R l) l
    intro q h
    obtain ⟨i, hi⟩ := missingBitLowerPanel_cover hl hR h
    exact ⟨i, (hQ _).trans hi⟩
  · apply hRate Q (a ∘ missingBitUpperReadSite R) (missingBitUpperAnchor R) l
    intro q h
    obtain ⟨i, hi⟩ := missingBitUpperPanel_cover hR h
    exact ⟨i, (hQ _).trans hi⟩

private theorem missingBitLowerReadSite_injective {R : ℕ} (hR : 0 < R) :
    Function.Injective (missingBitLowerReadSite R) :=
  by
  intro i j h
  apply Subtype.ext
  apply Sum.inl.inj (β := OppositePanelIndex R)
  apply oppositePanelSite_injective R hR
  exact congrArg Subtype.val h

private theorem missingBitUpperReadSite_injective {R : ℕ} (hR : 0 < R) :
    Function.Injective (missingBitUpperReadSite R) :=
  by
  intro i j h
  apply Sum.inr.inj (α := OppositePanelIndex R)
  apply oppositePanelSite_injective R hR
  exact congrArg Subtype.val h

/-- The two estimators can be applied to the native physical shell word by
literal restriction. The first ignores the removed lower corner and the
second uses only the upper panel. -/
theorem missingBitOppositeShell_polynomial (u : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1) (δ : ℝ)
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (k : ℕ) :
    ∃ D : ℝ,
      0 < D ∧
        ∀ {Z : Type} [Fintype Z] [DecidableEq Z] {R l : ℕ},
          1 ≤ l →
            l ≤ 2 * R →
              ∀ (Q : Z → Site) (a : ↥(sites R) → Z),
                (∀ i, Q (a i) = i.val) →
                  (∃ decode : (MissingBitLowerIndex R → Bit) → Bit,
                      ∀ C : RF →+ Bit,
                        bitRisk (selectedShellMass Q a u hu hs δ C)
                            (fun y => decode (y ∘ missingBitLowerReadSite R))
                            (fun _ => C (siteM (missingBitLowerAnchor R l))) ≤
                          D / (1 + (l : ℝ)) ^ k) ∧
                    (∃ decode : (OppositePanelIndex R → Bit) → Bit,
                      ∀ C : RF →+ Bit,
                        bitRisk (selectedShellMass Q a u hu hs δ C)
                            (fun y => decode (y ∘ missingBitUpperReadSite R))
                            (fun _ => C (siteM (missingBitUpperAnchor R))) ≤
                          D / (1 + (l : ℝ)) ^ k) :=
  by
  obtain ⟨D, hD, hRate⟩ := missingBitOppositePanels_polynomial u hu hs δ hδ₀ hδ₁ k
  refine ⟨D, hD, ?_⟩
  intro Z _ _ R l hl hR Q a hQ
  have hR₀ : 0 < R := by omega
  obtain ⟨⟨decodeL, hL⟩, ⟨decodeU, hU⟩⟩ := hRate hl hR Q a hQ
  refine ⟨⟨decodeL, ?_⟩, ⟨decodeU, ?_⟩⟩
  · intro C
    rw [missingBitRead_shell_risk Q a hQ (missingBitLowerReadSite R)
        (missingBitLowerReadSite_injective hR₀) decodeL u hu hs δ C]
    exact hL C
  · intro C
    rw [missingBitRead_shell_risk Q a hQ (missingBitUpperReadSite R)
        (missingBitUpperReadSite_injective hR₀) decodeU u hu hs δ C]
    exact hU C

end
end U1.Chi
