/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicOppositePanelRisk
public import LeanPool.NoisyCubicShell.U1.CubicSelectedThermalBlocks

/-! # Cubic Opposite Panel Thermal -/

@[expose] public section

namespace U1.N5
open Finset U1.Chi U1.OpenFace
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Each physical observed site is indexed once at positive radius. -/
def oppositePanelSiteEquiv (R : ℕ) (hR : 0 < R) :
    OppositePanelIndex R ⊕ OppositePanelIndex R ≃ ↥(oppositePanelNativeSites R) :=
  Equiv.ofBijective
    (fun i => ⟨oppositePanelNativeSite R i, Finset.mem_image.mpr ⟨i, mem_univ _, rfl⟩⟩)
    ⟨fun _ _ h => oppositePanelSite_injective R hR (congrArg Subtype.val h), fun p =>
      by
      obtain ⟨i, _, hi⟩ := mem_image.mp p.property
      exact ⟨i, Subtype.ext hi⟩⟩

theorem oppositePanelSiteEquiv_val (R : ℕ) (hR : 0 < R)
    (i : OppositePanelIndex R ⊕ OppositePanelIndex R) :
    (oppositePanelSiteEquiv R hR i).val = oppositePanelNativeSite R i :=
  rfl

theorem oppositePanel_left_right_far (R M : ℕ) (hM : 3 * M < 2 * R)
    (i j : OppositePanelIndex R) :
    ¬cubicShort (3 * M) (lowerPanelSite R i.1 i.2 - upperPanelSite R j.1 j.2) :=
  by
  intro h
  have hz : -(↑(3 * M) : ℤ) ≤ -(R : ℤ) - (R : ℤ) := (h CubicPrime.z).1
  push_cast at hz
  omega



/-- The two panel heat words, the common ground character, and the detector flags on the panel
sites. -/
abbrev OppositePanelIndependentLatent (R : ℕ) :=
  ((OppositePanelIndex R → Bit) × (OppositePanelIndex R → Bit)) ×
    (CubicGroundDual (puncturePacket (oppositePanelNativeSites R)) ×
      (↥(oppositePanelNativeSites R) → Bool))

/-- Independent thermal panels, each with its selected joint marginal still intact. -/
def oppositePanelIndependentMass (R : ℕ) (u : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1) (δ : ℝ) :
    OppositePanelIndependentLatent R → ℝ :=
  spinDataProduct
    (spinDataProduct
      (selectedThermalAtom u hu hs (fun i : OppositePanelIndex R => lowerPanelSite R i.1 i.2))
      (selectedThermalAtom u hu hs
        (fun i : OppositePanelIndex R => upperPanelSite R i.1 i.2)))
    (spinDataProduct (cubicHaarMass _) (physicalDetectorMass δ))

/-- The ground bit plus the selected panel heat bit and detector bit at the observed site. -/
def oppositePanelIndependentRead (R : ℕ) (hR : 0 < R) (z : OppositePanelIndependentLatent R)
    (i : ↥(oppositePanelNativeSites R)) : Bit :=
  cubicHaarExtend _ z.2.1 (siteM i.val) +
      Sum.elim z.1.1 z.1.2 ((oppositePanelSiteEquiv R hR).symm i) +
    detectorBit (z.2.2 i)

/-- The clean center bit evaluated from the common ground character at the unit label. -/
def oppositePanelIndependentTarget (R : ℕ) (z : OppositePanelIndependentLatent R) : Bit :=
  cubicHaarExtend _ z.2.1 1

/-- Minimum clean-center prediction error from the panel readings with independent panel heat
words. -/
def oppositePanelIndependentRisk (R : ℕ) (hR : 0 < R) (u : ℝ) (hu : 0 ≤ u)
    (hs : 629856 * u < 1) (δ : ℝ) : ℝ :=
  finiteBitMinimum
    (fun d : (↥(oppositePanelNativeSites R) → Bit) → Bit =>
      bitRisk (oppositePanelIndependentMass R u hu hs δ)
        (d ∘ oppositePanelIndependentRead R hR) (oppositePanelIndependentTarget R))

private theorem bitRisk_average {H G : Type*} [Fintype H] [Fintype G] (μ : H → ℝ) (ν : G → ℝ)
    (d : H → G → Bit) (t : G → Bit) :
    bitRisk (spinDataProduct μ ν) (fun z => d z.1 z.2) (fun z => t z.2) =
      ∑ h, μ h * ∑ g, ν g * (if d h g ≠ t g then 1 else 0) :=
  by
  unfold bitRisk finiteEventMass spinDataProduct
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro h _
  rw [mul_sum]
  apply sum_congr rfl
  intro g _
  by_cases he : d h g ≠ t g <;> simp [he]

private theorem complete_sum (A : Type*) (i j : Fintype A) (f : A → ℝ) :
    @Finset.sum A ℝ _ (@univ A i) f = @Finset.sum A ℝ _ (@univ A j) f :=
  by
  refine sum_congr ?_ (fun _ _ => rfl)
  ext a
  exact ⟨fun _ => @mem_univ A j a, fun _ => @mem_univ A i a⟩

private theorem complete_sum2 (A B : Type*) (i i' : Fintype A) (j j' : Fintype B)
    (f : A → B → ℝ) :
    (∑ a ∈ @univ A i, ∑ b ∈ @univ B j, f a b) = ∑ a ∈ @univ A i', ∑ b ∈ @univ B j', f a b :=
  by
  rw [complete_sum A i i']
  exact sum_congr rfl fun a _ => complete_sum B j j' (f a)

/-- The thermal block estimate passes to the finite minimum without changing
any within-panel thermal correlation. -/
theorem oppositePanelCleanRisk_independent (R : ℕ) (hR : 0 < R) (M : ℕ) (hM : 3 * M < 2 * R)
    (u : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1) (δ : ℝ) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) :
    |oppositePanelCleanRisk R u hu hs δ - oppositePanelIndependentRisk R hR u hu hs δ| ≤
      (Fintype.card (OppositePanelIndex R) : ℝ) * ((629856 * u) ^ M / (1 - 629856 * u)) :=
  by
  unfold oppositePanelCleanRisk oppositePanelIndependentRisk
  apply finiteBitMinimum_abs_sub_le
  intro d
  let A := OppositePanelIndex R
  let S := oppositePanelNativeSites R
  let P := puncturePacket S
  let G := CubicGroundDual P × (↥S → Bool)
  let ν : G → ℝ := spinDataProduct (cubicHaarMass P) (physicalDetectorMass δ)
  let left (i : A) := lowerPanelSite R i.1 i.2
  let right (i : A) := upperPanelSite R i.1 i.2
  let Q : ↥P → Site := Subtype.val
  let j : A ⊕ A → ↥P := inPuncturePacket ∘ oppositePanelSiteEquiv R hR
  let read (h : A → Bit) (h' : A → Bit) (g : G) (i : ↥S) : Bit :=
    oppositePanelIndependentRead R hR ((h, h'), g) i
  let clean (g : G) : Bit :=
    oppositePanelIndependentTarget R (((fun _ => 0), (fun _ => 0)), g)
  let f (h h' : A → Bit) : ℝ := ∑ g, ν g * (if d (read h h' g) ≠ clean g then 1 else 0)
  have hν : ∀ g, 0 ≤ ν g :=
    spinDataProduct_nonneg (cubicHaarMass P) (physicalDetectorMass (W := ↥S) δ)
      (cubicHaarMass_nonneg P) (physicalDetectorMass_nonneg δ hδ₀ hδ₁)
  have ht : ∑ g, ν g = 1 :=
    spinDataProduct_total (cubicHaarMass P) (physicalDetectorMass (W := ↥S) δ)
      (cubicHaarMass_total P) (physicalDetectorMass_total (W := ↥S) δ)
  have hf (h h' : A → Bit) : 0 ≤ f h h' ∧ f h h' ≤ 1 :=
    by
    constructor
    · exact sum_nonneg fun g _ => mul_nonneg (hν g) (by split <;> norm_num)
    · rw [← ht]
      exact sum_le_sum fun g _ => by split <;> simp [hν g]
  have hj : Q ∘ j = Sum.elim left right := by
    funext i
    cases i <;> rfl
  have hread (h : ↥P → Bit) (g : G) :
    read ((h ∘ j) ∘ Sum.inl) ((h ∘ j) ∘ Sum.inr) g = punctureData (h, g) :=
    by
    funext i
    have he (a : A ⊕ A) : Sum.elim ((h ∘ j) ∘ Sum.inl) ((h ∘ j) ∘ Sum.inr) a = (h ∘ j) a := by
      cases a <;> rfl
    change
      cubicHaarExtend P g.1 (siteM i.val) +
            Sum.elim _ _ ((oppositePanelSiteEquiv R hR).symm i) +
          _ =
        _
    rw [he]
    simp [j, punctureData, P]
  have hblock :=
    selectedThermal_blocks_compare u hu hs left right M (oppositePanel_left_right_far R M hM)
      f hf
  have hpull :=
    selectedThermalAtom_pullback u hu hs Q j (fun h => f (h ∘ Sum.inl) (h ∘ Sum.inr))
  rw [hj] at hpull
  have h₁ :
    bitRisk (punctureMass S u hu hs δ) (d ∘ punctureData) (oppositePanelClean R) =
      ∑ h,
        selectedThermalAtom u hu hs (Sum.elim left right) h * f (h ∘ Sum.inl) (h ∘ Sum.inr) :=
    by
    refine Eq.trans ?_ (hpull.symm.trans (complete_sum _ _ _ _))
    unfold punctureMass
    change
      bitRisk (spinDataProduct (selectedThermalAtom u hu hs Q) ν)
          (fun z => d (punctureData z)) (fun z => clean z.2) =
        _
    refine
      Eq.trans
        (bitRisk_average (selectedThermalAtom u hu hs Q) ν
          (fun h g => d (punctureData (h, g))) clean)
        ?_
    have hfRead (h : ↥P → Bit) :
      (∑ g, ν g * (if d (punctureData (h, g)) ≠ clean g then 1 else 0)) =
        f ((h ∘ j) ∘ Sum.inl) ((h ∘ j) ∘ Sum.inr) :=
      by simp only [f, hread]
    simp_rw [hfRead]
    exact complete_sum _ _ _ _
  have h₂ :
    bitRisk (oppositePanelIndependentMass R u hu hs δ) (d ∘ oppositePanelIndependentRead R hR)
        (oppositePanelIndependentTarget R) =
      ∑ a,
        ∑ b,
          selectedThermalAtom u hu hs left a * selectedThermalAtom u hu hs right b * f a b :=
    by
    unfold oppositePanelIndependentMass
    change
      bitRisk
          (spinDataProduct
            (spinDataProduct (selectedThermalAtom u hu hs left)
              (selectedThermalAtom u hu hs right))
            ν)
          (fun z => d (read z.1.1 z.1.2 z.2)) (fun z => clean z.2) =
        _
    refine
      Eq.trans
        (bitRisk_average
          (spinDataProduct (selectedThermalAtom u hu hs left)
            (selectedThermalAtom u hu hs right))
          ν (fun h g => d (read h.1 h.2 g)) clean)
        ?_
    rw [Fintype.sum_prod_type]
    exact complete_sum2 _ _ _ _ _ _ _
  rw [h₁, h₂]
  convert hblock using 2
  apply congrArg₂ (· - ·)
  · exact complete_sum _ _ _ _
  · exact complete_sum2 _ _ _ _ _ _ _

end
end U1.N5
