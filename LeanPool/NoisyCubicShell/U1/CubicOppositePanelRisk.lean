/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicOppositePanelNativeHaar
public import LeanPool.NoisyCubicShell.U1.CubicPunctureLaw
public import LeanPool.NoisyCubicShell.U1.CubicSelectedThermalRiskTransfer

/-! # Cubic Opposite Panel Risk -/

@[expose] public section

namespace U1.N5
open Finset U1.Chi U1.OpenFace Submodule
noncomputable section

private theorem complete_sum (A : Type*) (i j : Fintype A) (f : A → ℝ) :
    @Finset.sum A ℝ _ (@univ A i) f = @Finset.sum A ℝ _ (@univ A j) f :=
  by
  refine sum_congr ?_ (fun _ _ => rfl)
  ext a
  exact ⟨fun _ => @mem_univ A j a, fun _ => @mem_univ A i a⟩

theorem bitRisk_complete (A : Type*) (i j : Fintype A) (μ : A → ℝ) (d t : A → Bit) :
    @bitRisk A i μ d t = @bitRisk A j μ d t := by
  classical
  unfold bitRisk finiteEventMass
  exact complete_sum A i j _

/-- Minimum over the rules on one finite observation space. -/
def finiteBitMinimum {O : Type*} (f : (O → Bit) → ℝ) :=
  sInf (Set.range f)

theorem finiteBitMinimum_isLeast {O : Type*} [Finite O] (f : (O → Bit) → ℝ) :
    IsLeast (Set.range f) (finiteBitMinimum f) := by
  classical
  obtain ⟨d, _, hd⟩ :=
    Set.exists_min_image Set.univ f (Set.toFinite _) ⟨fun _ => 0, Set.mem_univ _⟩
  have h : IsLeast (Set.range f) (f d) :=
    ⟨⟨d, rfl⟩, fun _ ⟨e, he⟩ => he ▸ hd e (Set.mem_univ _)⟩
  simpa only [finiteBitMinimum, h.csInf_eq] using h

theorem finiteBitMinimum_abs_sub_le {O : Type*} [Finite O] (f g : (O → Bit) → ℝ) (e : ℝ)
    (h : ∀ d, |f d - g d| ≤ e) : |finiteBitMinimum f - finiteBitMinimum g| ≤ e :=
  by
  obtain ⟨⟨a, ha⟩, hfa⟩ := finiteBitMinimum_isLeast f
  obtain ⟨⟨b, hb⟩, hgb⟩ := finiteBitMinimum_isLeast g
  have h₁ := (abs_le.mp (h a)).1
  have h₂ := (abs_le.mp (h b)).2
  have h₃ := hfa ⟨b, rfl⟩
  have h₄ := hgb ⟨a, rfl⟩
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Adding the origin to the input packet leaves the native clean label span unchanged. -/
theorem oppositePanelPacket_span (R : ℕ) :
    GroundSpan (puncturePacket (oppositePanelNativeSites R)) = OppositePanelNativeSpan R :=
  by
  apply le_antisymm
  · apply span_le.mpr
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | ⟨p, rfl⟩
    · exact subset_span (Set.mem_insert _ _)
    · rcases mem_insert.mp p.property with h | h
      · change siteM p.val ∈ OppositePanelNativeSpan R
        rw [h, show siteM (0 : Site) = 1 by simp [siteM]]
        exact subset_span (Set.mem_insert _ _)
      · exact (labelV _ 1 (⟨p.val, h⟩ : ↥(oppositePanelNativeSites R))).property
  · exact groundSpan_mono (subset_insert 0 _)

/-- Identify the ground dual of the puncture packet with the dual of the normalized panel span. -/
def oppositePanelPacketDualEquiv (R : ℕ) :
    CubicGroundDual (puncturePacket (oppositePanelNativeSites R)) ≃ₗ[F₂]
      OppositePanelNativeDual R :=
  LinearEquiv.arrowCongr (LinearEquiv.ofEq _ _ (oppositePanelPacket_span R))
    (LinearEquiv.refl F₂ F₂)

theorem oppositePanelPacketDualEquiv_eval (R : ℕ)
    (l : CubicGroundDual (puncturePacket (oppositePanelNativeSites R))) (x : RF)
    (hx : x ∈ OppositePanelNativeSpan R) :
    oppositePanelPacketDualEquiv R l ⟨x, hx⟩ =
      cubicHaarExtend (puncturePacket (oppositePanelNativeSites R)) l x :=
  by
  have h : x ∈ GroundSpan (puncturePacket (oppositePanelNativeSites R)) :=
    by
    rw [oppositePanelPacket_span]
    exact hx
  rw [cubicHaarExtend_subtype _ l ⟨x, h⟩]
  rfl

theorem oppositePanelPacketHaar_uniform (R : ℕ)
    (l : CubicGroundDual (puncturePacket (oppositePanelNativeSites R))) :
    cubicHaarMass (puncturePacket (oppositePanelNativeSites R)) l =
      1 / (Nat.card (OppositePanelNativeDual R) : ℝ) :=
  by
  unfold cubicHaarMass
  rw [← Nat.card_eq_fintype_card, Nat.card_congr (oppositePanelPacketDualEquiv R).toEquiv]

/-- The clean prediction target is the native origin reading. -/
def oppositePanelClean (R : ℕ) (z : PunctureLatent (oppositePanelNativeSites R)) : Bit :=
  cubicHaarExtend (puncturePacket (oppositePanelNativeSites R)) z.2.1 1

/-- Physical risk uses only the actual two distinct panels, with center heat in the target. -/
def oppositePanelPhysicalRisk (R : ℕ) (u : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1) (δ : ℝ) :
    ℝ :=
  finiteBitMinimum fun d : (↥(oppositePanelNativeSites R) → Bit) → Bit =>
    bitRisk (punctureMass _ u hu hs δ) (d ∘ punctureData)
      (fun z => oppositePanelClean R z + z.1 (punctureOrigin _))

/-- Minimum error for predicting the clean center from the two physical panel readings. -/
def oppositePanelCleanRisk (R : ℕ) (u : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1) (δ : ℝ) : ℝ :=
  finiteBitMinimum fun d : (↥(oppositePanelNativeSites R) → Bit) → Bit =>
    bitRisk (punctureMass _ u hu hs δ) (d ∘ punctureData) (oppositePanelClean R)

theorem oppositePanel_center_far (R M : ℕ) (hM : 3 * M < R)
    (p : ↥(oppositePanelNativeSites R)) : ¬cubicShort (3 * M) (0 - p.val) := by
  classical
  obtain ⟨i, _, hi⟩ := mem_image.mp p.property
  rw [← hi]
  intro h
  have hz := h CubicPrime.z
  cases i <;>
      simp only [axisCoordinate, oppositePanelNativeSite, Sum.elim_inl, Sum.elim_inr,
        lowerPanelSite, upperPanelSite, zero_sub, Prod.snd_neg, Nat.cast_mul,
        Nat.cast_ofNat] at hz <;>
    omega

theorem oppositePanelPhysicalRisk_transfer (R M : ℕ) (hM : 3 * M < R) (u : ℝ) (hu : 0 ≤ u)
    (hs : 629856 * u < 1) (δ : ℝ) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) :
    |oppositePanelPhysicalRisk R u hu hs δ -
          ((1 - selectedMagnetization u hu hs) / 2 +
            selectedMagnetization u hu hs * oppositePanelCleanRisk R u hu hs δ)| ≤
      (629856 * u) ^ M / (1 - 629856 * u) :=
  by
  classical
  let S := oppositePanelNativeSites R
  let P := puncturePacket S
  let G := CubicGroundDual P × (↥S → Bool)
  let ν : G → ℝ := spinDataProduct (cubicHaarMass P) (physicalDetectorMass δ)
  let read (h : ↥S → Bit) (g : G) (i : ↥S) : Bit :=
    cubicHaarExtend P g.1 (siteM i.val) + h i + detectorBit (g.2 i)
  let clean (g : G) : Bit := cubicHaarExtend P g.1 1
  have hν : ∀ g, 0 ≤ ν g :=
    spinDataProduct_nonneg (cubicHaarMass P) (physicalDetectorMass (W := ↥S) δ)
      (cubicHaarMass_nonneg P) (physicalDetectorMass_nonneg δ hδ₀ hδ₁)
  have ht : ∑ g, ν g = 1 :=
    spinDataProduct_total (cubicHaarMass P) (physicalDetectorMass (W := ↥S) δ)
      (cubicHaarMass_total P) (physicalDetectorMass_total (W := ↥S) δ)
  obtain ⟨rp, rc, hp, hc, h⟩ :=
    selectedThermal_risk_transfer_min (Z := ↥P) (W := ↥S) (G := G) (O := ↥S → Bit) u hu hs
      (Subtype.val : ↥P → Site) (punctureOrigin S) (inPuncturePacket (S := S)) rfl M
      (oppositePanel_center_far R M hM) ν hν ht read clean
  have ep : rp = oppositePanelPhysicalRisk R u hu hs δ :=
    by
    apply hp.unique
    refine ⟨?_, ?_⟩
    · obtain ⟨d, hd⟩ :=
        (finiteBitMinimum_isLeast
            (fun d : (↥S → Bit) → Bit =>
              bitRisk (punctureMass S u hu hs δ) (d ∘ punctureData)
                (fun z => oppositePanelClean R z + z.1 (punctureOrigin S)))).1
      exact ⟨d, (bitRisk_complete _ _ _ _ _ _).trans hd⟩
    · rintro _ ⟨d, rfl⟩
      exact
        ((finiteBitMinimum_isLeast
                  (fun d : (↥S → Bit) → Bit =>
                    bitRisk (punctureMass S u hu hs δ) (d ∘ punctureData)
                      (fun z => oppositePanelClean R z + z.1 (punctureOrigin S)))).2
              ⟨d, rfl⟩).trans
          (bitRisk_complete _ _ _ _ _ _).le
  have ec : rc = oppositePanelCleanRisk R u hu hs δ :=
    by
    apply hc.unique
    refine ⟨?_, ?_⟩
    · obtain ⟨d, hd⟩ :=
        (finiteBitMinimum_isLeast
            (fun d : (↥S → Bit) → Bit =>
              bitRisk (punctureMass S u hu hs δ) (d ∘ punctureData) (oppositePanelClean R))).1
      exact ⟨d, (bitRisk_complete _ _ _ _ _ _).trans hd⟩
    · rintro _ ⟨d, rfl⟩
      exact
        ((finiteBitMinimum_isLeast
                  (fun d : (↥S → Bit) → Bit =>
                    bitRisk (punctureMass S u hu hs δ) (d ∘ punctureData)
                      (oppositePanelClean R))).2
              ⟨d, rfl⟩).trans
          (bitRisk_complete _ _ _ _ _ _).le
  rw [← ep, ← ec]
  exact h

end
end U1.N5
