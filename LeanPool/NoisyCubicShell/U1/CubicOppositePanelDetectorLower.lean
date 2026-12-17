/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicOppositePanelRisk
public import LeanPool.NoisyCubicShell.U1.CubicOppositePanelLowDigitFlip
public import LeanPool.NoisyCubicShell.U1.CubicSelectedHaarDetectorLower

/-! # Cubic Opposite Panel Detector Lower -/

@[expose] public section

namespace U1.N5
open Finset U1.Chi U1.OpenFace

noncomputable section

private theorem oppositePanel_flipCard_le (R : ℕ) (ℓ : RF →ₗ[F₂] F₂) :
    (univ.filter fun w : ↥(oppositePanelNativeSites R) => ℓ (siteM w.val) ≠ 0).card ≤
      (univ.filter fun w => ℓ (siteM (oppositePanelNativeSite R w)) ≠ 0).card :=
  by
  classical
  let S := oppositePanelNativeSites R
  let f (x : Site) : Prop := ℓ (siteM x) ≠ 0
  have hsub : ((univ.filter fun w : ↥S => f w.val).image Subtype.val) = S.filter f :=
    by
    ext x
    constructor
    · rintro hx
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
      exact mem_filter.mpr ⟨w.property, (mem_filter.mp hw).2⟩
    · rintro hx
      obtain ⟨hS, hf⟩ := mem_filter.mp hx
      exact mem_image.mpr ⟨⟨x, hS⟩, mem_filter.mpr ⟨mem_univ _, hf⟩, rfl⟩
  have hpanel :
    ((univ.filter fun w => f (oppositePanelNativeSite R w)).image
        (oppositePanelNativeSite R)) =
      S.filter f :=
    by
    ext x
    constructor
    · rintro hx
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
      exact mem_filter.mpr ⟨mem_image.mpr ⟨w, mem_univ _, rfl⟩, (mem_filter.mp hw).2⟩
    · rintro hx
      obtain ⟨hS, hf⟩ := mem_filter.mp hx
      obtain ⟨w, _, rfl⟩ := mem_image.mp hS
      exact mem_image.mpr ⟨w, mem_filter.mpr ⟨mem_univ _, hf⟩, rfl⟩
  have heq :=
    card_image_of_injective (univ.filter fun w : ↥S => f w.val) Subtype.val_injective
  rw [hsub] at heq
  change
    (univ.filter fun w : ↥S => f w.val).card ≤
      (univ.filter fun w => f (oppositePanelNativeSite R w)).card
  rw [← heq, ← hpanel]
  exact card_image_le

private theorem finiteBitMinimum_eq_of_isLeast {A O : Type*} [Finite O] (i j : Fintype A)
    (μ : A → ℝ) (obs : A → O) (target : A → Bit) (r : ℝ)
    (h : IsLeast (Set.range fun d : O → Bit => @bitRisk A i μ (d ∘ obs) target) r) :
    r = finiteBitMinimum (fun d : O → Bit => @bitRisk A j μ (d ∘ obs) target) :=
  by
  have hfun :
    (fun d : O → Bit => @bitRisk A i μ (d ∘ obs) target) = fun d : O → Bit =>
      @bitRisk A j μ (d ∘ obs) target :=
    funext fun d => bitRisk_complete A i j μ (d ∘ obs) target
  rw [hfun] at h
  exact h.unique (finiteBitMinimum_isLeast _)

/-- For the actual two-panel observations, the lowest nonzero binary place
controls a lower bound on the clean Bayes risk and the excess physical risk. -/
theorem oppositePanelRisk_lowDigit_lower (R M : ℕ) (hM : 3 * M < R) (u : ℝ) (hu : 0 ≤ u)
    (hs : 629856 * u < 1) (δ : ℝ) (h₀ : 0 ≤ δ) (h₁ : δ ≤ 1) :
    let L := (1 - δ ^ 2) ^ ((2 * 2 ^ multiplicity 2 R + 1) ^ 2 : ℕ) / 4
    let m := selectedMagnetization u hu hs
    L ≤ oppositePanelCleanRisk R u hu hs δ ∧
      m * L - (629856 * u) ^ M / (1 - 629856 * u) ≤
        oppositePanelPhysicalRisk R u hu hs δ - (1 - m) / 2 :=
  by
  classical
  let S := oppositePanelNativeSites R
  let P := puncturePacket S
  obtain ⟨ℓ, hℓ, _, _, hcard⟩ := exists_oppositePanel_native_lowDigitFlip_of_pos R (by omega)
  have hcnt := (oppositePanel_flipCard_le R ℓ).trans hcard
  have hL :
    (1 - δ ^ 2) ^ ((2 * 2 ^ multiplicity 2 R + 1) ^ 2 : ℕ) / 4 ≤
      (1 - δ ^ 2) ^ (univ.filter fun w : ↥S => ℓ (siteM w.val) ≠ 0).card / 4 :=
    by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact pow_le_pow_of_le_one (by nlinarith) (by nlinarith) hcnt
  obtain ⟨rp, rc, hp, hc, hl, hb⟩ :=
    cubicSelectedHaarReadings_risk_min_lower u hu hs (Subtype.val : ↥P → Site)
      (punctureOrigin S) (inPuncturePacket (S := S)) rfl M (oppositePanel_center_far R M hM) δ
      h₀ h₁ P (fun w => (inPuncturePacket w).property) ℓ hℓ
  have ep : rp = oppositePanelPhysicalRisk R u hu hs δ :=
    finiteBitMinimum_eq_of_isLeast _ _ (punctureMass S u hu hs δ) punctureData
      (fun z => oppositePanelClean R z + z.1 (punctureOrigin S)) rp hp
  have ec : rc = oppositePanelCleanRisk R u hu hs δ :=
    finiteBitMinimum_eq_of_isLeast _ _ (punctureMass S u hu hs δ) punctureData
      (oppositePanelClean R) rc hc
  refine ⟨hL.trans (hl.trans_eq ec), ?_⟩
  rw [← ep]
  apply le_trans _ hb
  exact
    sub_le_sub_right (mul_le_mul_of_nonneg_left hL (selectedMagnetization_pos u hu hs).le) _

end
end U1.N5
