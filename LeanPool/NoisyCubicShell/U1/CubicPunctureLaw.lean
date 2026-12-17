/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicFiniteLawRestriction

/-! # Cubic Puncture Law -/

@[expose] public section

namespace U1.N5

open Finset U1.Chi U1.OpenFace
noncomputable section
attribute [local instance] Classical.propDecidable

/-- The heat and ground packet contains the origin, even though the observed word does not. -/
def puncturePacket (S : Finset Site) : Finset Site :=
  insert 0 S

/-- View an observed site as a site of the packet containing the observations and the origin. -/
def inPuncturePacket {S : Finset Site} (i : ↥S) : ↥(puncturePacket S) :=
  packetInclusion (subset_insert 0 S) i

/-- The origin as a site of the puncture packet. -/
def punctureOrigin (S : Finset Site) : ↥(puncturePacket S) :=
  ⟨0, mem_insert_self _ _⟩

theorem puncturePacket_mono {S T : Finset Site} (h : S ⊆ T) :
    puncturePacket S ⊆ puncturePacket T :=
  insert_subset_insert 0 h

/-- Heat bits and a ground character on the packet, with detector bits on the observed sites. -/
abbrev PunctureLatent (S : Finset Site) :=
  (↥(puncturePacket S) → Bit) × (CubicGroundDual (puncturePacket S) × (↥S → Bool))

/-- Product mass of the packet heat law, uniform ground character and observed detector word. -/
def punctureMass (S : Finset Site) (u : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1) (δ : ℝ) :
    PunctureLatent S → ℝ :=
  spinDataProduct (selectedThermalAtom u hu hs Subtype.val)
    (spinDataProduct (cubicHaarMass _) (physicalDetectorMass δ))

theorem punctureMass_nonneg (S : Finset Site) (u : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1)
    (δ : ℝ) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (z : PunctureLatent S) :
    0 ≤ punctureMass S u hu hs δ z :=
  spinDataProduct_nonneg _ _ (selectedThermalAtom_nonneg u hu hs Subtype.val)
    (spinDataProduct_nonneg _ _ (cubicHaarMass_nonneg _)
      (physicalDetectorMass_nonneg δ hδ₀ hδ₁))
    _

/-- The finite thermal and packet enumerations have the same complete carrier.
Keep the enumerations abstract here, as in the C202 risk binding. -/
private theorem sum_with_complete_carriers (α : Type*) (i j : Fintype α) (f : α → ℝ) :
    @Finset.sum α ℝ _ (@univ α i) f = @Finset.sum α ℝ _ (@univ α j) f :=
  by
  refine sum_congr ?_ (fun _ _ => rfl)
  ext a
  exact ⟨fun _ => @mem_univ α j a, fun _ => @mem_univ α i a⟩

theorem punctureMass_total (S : Finset Site) (u : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1)
    (δ : ℝ) : ∑ z, punctureMass S u hu hs δ z = 1 :=
  by
  unfold punctureMass
  apply spinDataProduct_total
  · refine
      Eq.trans ?_ (selectedThermalAtom_total (W := ↥(puncturePacket S)) u hu hs Subtype.val)
    exact sum_with_complete_carriers _ _ _ _
  · exact
      spinDataProduct_total _ _ (cubicHaarMass_total _)
        (physicalDetectorMass_total (W := ↥S) δ)

/-- The finite latent projection restricts ground, joint heat, and detector coordinates. -/
def punctureLatentRestrict {S T : Finset Site} (h : S ⊆ T) (z : PunctureLatent T) :
    PunctureLatent S :=
  (z.1 ∘ packetInclusion (puncturePacket_mono h),
    cubicDualRestrict (puncturePacket_mono h) z.2.1, z.2.2 ∘ packetInclusion h)

private theorem spinDataProduct_pullback {A A' B B' : Type*} [Fintype A] [Fintype A']
    [Fintype B] [Fintype B'] (P : A → ℝ) (P' : A' → ℝ) (Q : B → ℝ) (Q' : B' → ℝ) (r : A' → A)
    (s : B' → B) (hP : ∀ f : A → ℝ, (∑ a, P a * f a) = ∑ a', P' a' * f (r a'))
    (hQ : ∀ f : B → ℝ, (∑ b, Q b * f b) = ∑ b', Q' b' * f (s b')) (f : A × B → ℝ) :
    (∑ z, spinDataProduct P Q z * f z) =
      ∑ z', spinDataProduct P' Q' z' * f (r z'.1, s z'.2) :=
  by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [spinDataProduct, mul_assoc, ← mul_sum]
  rw [hP]
  apply sum_congr rfl
  intro a _
  rw [hQ]

theorem punctureMass_pullback {S T : Finset Site} (h : S ⊆ T) (u : ℝ) (hu : 0 ≤ u)
    (hs : 629856 * u < 1) (δ : ℝ) (f : PunctureLatent S → ℝ) :
    (∑ z, punctureMass S u hu hs δ z * f z) =
      ∑ z', punctureMass T u hu hs δ z' * f (punctureLatentRestrict h z') :=
  by
  unfold punctureMass punctureLatentRestrict
  let i := packetInclusion (puncturePacket_mono h)
  refine
    spinDataProduct_pullback
      (selectedThermalAtom u hu hs (Subtype.val : ↥(puncturePacket S) → Site))
      (selectedThermalAtom u hu hs (Subtype.val : ↥(puncturePacket T) → Site))
      (spinDataProduct (cubicHaarMass (puncturePacket S)) (physicalDetectorMass (W := ↥S) δ))
      (spinDataProduct (cubicHaarMass (puncturePacket T)) (physicalDetectorMass (W := ↥T) δ))
      (fun a => a ∘ i)
      (fun z => (cubicDualRestrict (puncturePacket_mono h) z.1, z.2 ∘ packetInclusion h)) ?_
      ?_ f
  · intro F
    have hF := selectedThermalAtom_pullback u hu hs Subtype.val i F
    refine Eq.trans ?_ (hF.trans ?_)
    · exact sum_with_complete_carriers _ _ _ _
    · exact sum_with_complete_carriers _ _ _ _
  · intro F
    exact
      spinDataProduct_pullback _ _ _ _ (⇑(cubicDualRestrict (puncturePacket_mono h)))
        (fun e => e ∘ packetInclusion h) (cubicHaarMass_pullback (puncturePacket_mono h))
        (physicalDetectorMass_pullback h δ) F

/-- Actual noisy physical readings of the sites in the punctured window. -/
def punctureData {S : Finset Site} (z : PunctureLatent S) (i : ↥S) : Bit :=
  cubicHaarExtend (puncturePacket S) z.2.1 (siteM i.val) + z.1 (inPuncturePacket i) +
    detectorBit (z.2.2 i)

theorem punctureData_restrict {S T : Finset Site} (h : S ⊆ T) (z : PunctureLatent T) :
    punctureData (punctureLatentRestrict h z) = punctureData z ∘ packetInclusion h :=
  by
  funext i
  unfold punctureData punctureLatentRestrict
  dsimp only [Function.comp_apply, Prod.fst, Prod.snd]
  have hi : siteM i.val ∈ GroundSpan (puncturePacket S) :=
    siteM_mem_groundSpan (inPuncturePacket i).property
  have hh :
    packetInclusion (puncturePacket_mono h) (inPuncturePacket i) =
      inPuncturePacket (packetInclusion h i) :=
    Subtype.ext rfl
  rw [cubicHaarExtend_restrict _ _ hi, hh]
  rfl

/-- The two manuscript signed targets at a specified pair of finite RF labels. -/
def punctureTargetA {S : Finset Site} (x y : RF) (z : PunctureLatent S) : ℝ :=
  bitSign (cubicHaarExtend (puncturePacket S) z.2.1 (x + y))

/-- The sign of the extended ground reading at label `x`, with the origin heat bit added. -/
def punctureTargetB {S : Finset Site} (x : RF) (z : PunctureLatent S) : ℝ :=
  bitSign (cubicHaarExtend (puncturePacket S) z.2.1 x + z.1 (punctureOrigin S))

theorem punctureTargetA_restrict {S T : Finset Site} (h : S ⊆ T) {x y : RF}
    (hx : x ∈ GroundSpan (puncturePacket S)) (hy : y ∈ GroundSpan (puncturePacket S))
    (z : PunctureLatent T) :
    punctureTargetA x y (punctureLatentRestrict h z) = punctureTargetA x y z :=
  by
  unfold punctureTargetA punctureLatentRestrict
  dsimp only [Prod.snd, Prod.fst]
  rw [cubicHaarExtend_restrict _ _ ((GroundSpan _).add_mem hx hy)]

theorem punctureTargetB_restrict {S T : Finset Site} (h : S ⊆ T) {x : RF}
    (hx : x ∈ GroundSpan (puncturePacket S)) (z : PunctureLatent T) :
    punctureTargetB x (punctureLatentRestrict h z) = punctureTargetB x z :=
  by
  unfold punctureTargetB punctureLatentRestrict
  dsimp only [Prod.snd, Prod.fst, Function.comp_apply]
  have hh : packetInclusion (puncturePacket_mono h) (punctureOrigin S) = punctureOrigin T :=
    Subtype.ext rfl
  rw [cubicHaarExtend_restrict _ _ hx, hh]

end
end U1.N5
