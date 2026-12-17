/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicOppositeLowerKeyFiber
public import LeanPool.NoisyCubicShell.U1.CubicOppositeLowerQuadrantLaw
public import LeanPool.NoisyCubicShell.U1.CubicOppositePanelExperiment
public import LeanPool.NoisyCubicShell.U1.CubicPunctureBayes

/-! # Cubic Opposite Lower Bayes -/

@[expose] public section

namespace U1.N5
open Finset Submodule U1.Chi U1.OpenFace
noncomputable section
attribute [local instance] Classical.propDecidable

theorem oppositeLower_eq_corner_of_not_pos (R : ℕ) (i : OppositePanelIndex R)
    (hi : ¬0 < i.1.val + i.2.val) : i = (0, 0) :=
  by
  apply Prod.ext
  · apply Fin.ext
    change i.1.val = 0
    omega
  · apply Fin.ext
    change i.2.val = 0
    omega

theorem oppositeLower_punctured_ne_corner (R : ℕ) (i : PuncturedLowerPanelIndex R) :
    i.val ≠ (0, 0) := by
  intro he
  have hi := i.property
  rw [he] at hi
  simp at hi

/-- Splits a complete lower word into the literal punctured readings and the corner. -/
def oppositeLowerWordEquiv (R : ℕ) (A : Type*) :
    (OppositePanelIndex R → A) ≃ ((↥(quadrantSites (2 * R)) → A) × A)
    where
  toFun a := (a ∘ Subtype.val ∘ (oppositePuncturedLowerQuadrantEquiv R).symm, a (0, 0))
  invFun a
    i :=
    if hi : 0 < i.1.val + i.2.val then a.1 (oppositePuncturedLowerQuadrantEquiv R ⟨i, hi⟩)
    else a.2
  left_inv
    a := by
    funext i
    by_cases hi : 0 < i.1.val + i.2.val
    · simp [hi]
    · simp [oppositeLower_eq_corner_of_not_pos R i hi]
  right_inv
    a := by
    apply Prod.ext
    · funext i
      let j := (oppositePuncturedLowerQuadrantEquiv R).symm i
      change
        (if hi : 0 < j.val.1.val + j.val.2.val then
            a.1 (oppositePuncturedLowerQuadrantEquiv R ⟨j.val, hi⟩)
          else a.2) =
          a.1 i
      rw [dite_eq_left j.property]
      exact congrArg a.1 ((oppositePuncturedLowerQuadrantEquiv R).apply_symm_apply i)
    · rfl

/-- Identify a binary field element with the Boolean that tests whether it is nonzero. -/
def oppositeLowerBitBoolEquiv : Bit ≃ Bool
    where
  toFun b := decide (b ≠ 0)
  invFun := detectorBit
  left_inv b := by rcases bit_cases b with h | h <;> simp [h, detectorBit]
  right_inv b := by cases b <;> simp [detectorBit]

/-- Split the lower panel word into its punctured quadrant readings and a Boolean corner. -/
def oppositeLowerObservationEquiv (R : ℕ) :
    (OppositePanelIndex R → Bit) ≃ (↥(quadrantSites (2 * R)) → Bit) × Bool :=
  (oppositeLowerWordEquiv R Bit).trans ((Equiv.refl _).prodCongr oppositeLowerBitBoolEquiv)

/-- Punctured-quadrant latent data at side parameter `2 * R` paired with a Boolean corner. -/
abbrev OppositeLowerQuadrantLatent (R : ℕ) :=
  PunctureLatent (quadrantSites (2 * R)) × Bool

/-- Before reporting the oriented corner, keep its independent detector bit. -/
def oppositeLowerRawLatentEquiv (R : ℕ) : LowerPanelLatent R ≃ OppositeLowerQuadrantLatent R
    where
  toFun
    z :=
    ((z.2.1 ∘ (oppositeLowerQuadrantEquiv R).symm,
        (oppositeLowerQuadrantDualEquiv R).symm z.1, (oppositeLowerWordEquiv R Bool z.2.2).1),
      (oppositeLowerWordEquiv R Bool z.2.2).2)
  invFun
    z :=
    (oppositeLowerQuadrantDualEquiv R z.1.2.1, z.1.1 ∘ oppositeLowerQuadrantEquiv R,
      (oppositeLowerWordEquiv R Bool).symm (z.1.2.2, z.2))
  left_inv
    z :=
    by
    have h :
      z.2.1 ∘ (oppositeLowerQuadrantEquiv R).symm ∘ oppositeLowerQuadrantEquiv R = z.2.1 := by
      funext i; simp
    change
      (oppositeLowerQuadrantDualEquiv R ((oppositeLowerQuadrantDualEquiv R).symm z.1),
          (z.2.1 ∘ (oppositeLowerQuadrantEquiv R).symm) ∘ oppositeLowerQuadrantEquiv R,
          (oppositeLowerWordEquiv R Bool).symm (oppositeLowerWordEquiv R Bool z.2.2)) =
        z
    rw [Function.comp_assoc, h, Equiv.symm_apply_apply, LinearEquiv.apply_symm_apply]
  right_inv
    z :=
    by
    have h :
      (z.1.1 ∘ oppositeLowerQuadrantEquiv R) ∘ (oppositeLowerQuadrantEquiv R).symm = z.1.1 :=
      by funext i; simp
    let E := oppositeLowerWordEquiv R Bool
    have he := E.apply_symm_apply (z.1.2.2, z.2)
    change
      (((z.1.1 ∘ oppositeLowerQuadrantEquiv R) ∘ (oppositeLowerQuadrantEquiv R).symm,
            (oppositeLowerQuadrantDualEquiv R).symm
              (oppositeLowerQuadrantDualEquiv R z.1.2.1),
            (E (E.symm (z.1.2.2, z.2))).1),
          (E (E.symm (z.1.2.2, z.2))).2) =
        z
    rw [h, he, LinearEquiv.symm_apply_apply]

theorem oppositeLowerCornerNoise_involutive {S : Finset Site} (y : RF)
    (z : PunctureLatent S) : Function.Involutive (punctureCornerNoise y z) :=
  by
  intro b
  unfold punctureCornerNoise
  cases decide (punctureCorner y z ≠ 0) <;> cases b <;> rfl

/-- Report the noisy corner instead of its latent detector bit. The map is its own inverse. -/
def oppositeLowerCornerReportEquiv (R : ℕ) (y : RF) :
    OppositeLowerQuadrantLatent R ≃ OppositeLowerQuadrantLatent R
    where
  toFun z := (z.1, punctureCornerNoise y z.1 z.2)
  invFun z := (z.1, punctureCornerNoise y z.1 z.2)
  left_inv z := Prod.ext rfl (oppositeLowerCornerNoise_involutive y z.1 z.2)
  right_inv z := Prod.ext rfl (oppositeLowerCornerNoise_involutive y z.1 z.2)

/-- Reindex lower panel data as punctured-quadrant latent data and the noisy oriented corner. -/
def oppositeLowerCornerLatentEquiv (R : ℕ) :
    LowerPanelLatent R ≃ OppositeLowerQuadrantLatent R :=
  (oppositeLowerRawLatentEquiv R).trans
    (oppositeLowerCornerReportEquiv R (oppositePanelRatio ^ (2 * R) + 1))

theorem oppositeLowerCornerLatentEquiv_mass (R : ℕ) (u : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1)
    (δ : ℝ) (z : LowerPanelLatent R) :
    lowerPanelMass R u hu hs δ z =
      punctureCornerLaw (quadrantSites (2 * R)) u hu hs δ (oppositePanelRatio ^ (2 * R) + 1)
        (oppositeLowerCornerLatentEquiv R z) :=
  by
  let y := oppositePanelRatio ^ (2 * R) + 1
  let a := oppositeLowerRawLatentEquiv R z
  have hcorner : punctureCornerNoise y a.1 (punctureCornerNoise y a.1 a.2) = a.2 :=
    oppositeLowerCornerNoise_involutive y a.1 a.2
  have ht := oppositeLowerQuadrantThermal R u hu hs a.1.1
  have hheat : a.1.1 ∘ oppositeLowerQuadrantEquiv R = z.2.1 :=
    by
    funext i
    change z.2.1 ((oppositeLowerQuadrantEquiv R).symm (oppositeLowerQuadrantEquiv R i)) = _
    rw [Equiv.symm_apply_apply]
  rw [hheat] at ht
  have hd := oppositeLowerQuadrantDetector R δ z.2.2
  change physicalDetectorMass δ z.2.2 = physicalDetectorMass δ a.1.2.2 * bsc δ a.2 at hd
  unfold lowerPanelMass
  change _ = punctureCornerLaw _ u hu hs δ y (a.1, punctureCornerNoise y a.1 a.2)
  unfold punctureCornerLaw punctureMass
  simp only [spinDataProduct, hcorner]
  rw [ht, hd]
  have hg : cubicHaarMass _ a.1.2.1 = 1 / (Nat.card (LowerPanelDual R) : ℝ) :=
    oppositeLowerQuadrantHaarMass R z.1
  rw [hg]
  ring

theorem oppositeLowerCornerLatentEquiv_observation (R : ℕ) (z : LowerPanelLatent R) :
    oppositeLowerObservationEquiv R (lowerPanelOrientedRead R z) =
      punctureCornerObservation (oppositeLowerCornerLatentEquiv R z) :=
  by
  let a := oppositeLowerRawLatentEquiv R z
  let y := oppositePanelRatio ^ (2 * R) + 1
  apply Prod.ext
  · funext p
    let i := (oppositePuncturedLowerQuadrantEquiv R).symm p
    change lowerPanelOrientedRead R z i.val = punctureData a.1 p
    unfold lowerPanelOrientedRead orientLowerPanelRead
    rw [ite_eq_right (oppositeLower_punctured_ne_corner R i), add_zero]
    have hsite : siteM p.val = (lowerPanelLabel R i.val).val :=
      by
      change siteM p.val = oppositePanelNormalizedLabel R (lowerPanelSite R i.val.1 i.val.2)
      rw [oppositeLowerRelativeSite_normalized, ← oppositePuncturedLowerQuadrantEquiv_val R i,
        Equiv.apply_symm_apply]
    have hheat : a.1.1 (inPuncturePacket p) = z.2.1 i.val :=
      by
      change z.2.1 ((oppositeLowerQuadrantEquiv R).symm (inPuncturePacket p)) = _
      rw [←
        show oppositeLowerQuadrantEquiv R i.val = inPuncturePacket p by
          rw [oppositeLowerQuadrantEquiv_inPuncturePacket, Equiv.apply_symm_apply]]
      rw [Equiv.symm_apply_apply]
    have hdet : a.1.2.2 p = z.2.2 i.val := rfl
    unfold lowerPanelRead punctureData
    rw [hsite, hheat, hdet]
    exact
      congrArg (fun b => b + z.2.1 i.val + detectorBit (z.2.2 i.val))
        (oppositeLowerQuadrantDualEquiv_symm_read R z.1 _
            (lowerPanelLabel R i.val).property).symm
  · change
      oppositeLowerBitBoolEquiv (lowerPanelOrientedRead R z (0, 0)) =
        punctureCornerNoise y a.1 a.2
    apply oppositeLowerBitBoolEquiv.symm.injective
    rw [Equiv.symm_apply_apply]
    change lowerPanelOrientedRead R z (0, 0) = detectorBit (punctureCornerNoise y a.1 a.2)
    rw [punctureCornerNoise_read]
    have hheat : a.1.1 (punctureOrigin (quadrantSites (2 * R))) = z.2.1 (0, 0) :=
      by
      change z.2.1 ((oppositeLowerQuadrantEquiv R).symm (punctureOrigin _)) = _
      rw [← oppositeLowerQuadrantEquiv_corner, Equiv.symm_apply_apply]
    have hlabel : (lowerPanelLabel R (0, 0)).val = 1 := oppositeLower_cornerLabel R
    have hy : (lowerPanelLabel R (0, 0) + lowerPanelKey R).val = y :=
      by
      change (lowerPanelLabel R (0, 0)).val + oppositePanelRatio ^ (2 * R) = y
      rw [hlabel, add_comm]
    have hc :=
      oppositeLowerQuadrantDualEquiv_symm_read R z.1 _
        (lowerPanelLabel R (0, 0) + lowerPanelKey R).property
    change
      cubicHaarExtend _ a.1.2.1 (lowerPanelLabel R (0, 0) + lowerPanelKey R).val =
        z.1 (lowerPanelLabel R (0, 0) + lowerPanelKey R) at hc
    rw [hy] at hc
    unfold lowerPanelOrientedRead orientLowerPanelRead lowerPanelRead punctureCorner
    rw [ite_eq_left rfl, hheat, hc]
    simp only [map_add]
    change _ + detectorBit (z.2.2 (0, 0)) + _ = _ + detectorBit (z.2.2 (0, 0))
    ac_rfl

theorem oppositeLowerCornerLatentEquiv_target (R : ℕ) (z : LowerPanelLatent R) :
    lowerPanelOrientedTarget R z =
      punctureCornerTarget (oppositePanelRatio ^ R + 1) (oppositePanelRatio ^ (2 * R) + 1)
        (oppositeLowerCornerLatentEquiv R z) :=
  by
  let a := oppositeLowerRawLatentEquiv R z
  change
    z.1 (lowerPanelCenter R + lowerPanelKey R) =
      cubicHaarExtend _ a.1.2.1
        ((oppositePanelRatio ^ R + 1) + (oppositePanelRatio ^ (2 * R) + 1))
  have ht :
    (lowerPanelCenter R + lowerPanelKey R).val =
      (oppositePanelRatio ^ R + 1) + (oppositePanelRatio ^ (2 * R) + 1) :=
    by
    change oppositePanelNormalizedLabel R 0 + oppositePanelRatio ^ (2 * R) = _
    rw [centerPanelNormalizedLabel]
    have h11 : (1 : RF) + 1 = 0 :=
      by
      rw [← Nat.cast_one, ← Nat.cast_add]
      exact CharP.cast_eq_zero RF 2
    rw [add_add_add_comm, h11, add_zero]
  rw [← ht]
  exact (oppositeLowerQuadrantDualEquiv_symm_read R z.1 _ _).symm

/-- The actual oriented lower risk equals the native finite decision profile. -/
theorem lowerPanelOrientedRisk_eq (R : ℕ) (u : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1) (δ : ℝ)
    (hδ : 0 ≤ δ) :
    lowerPanelOrientedRisk R u hu hs δ =
      (1 -
          punctureDecision (quadrantSites (2 * R)) u hu hs δ (oppositePanelRatio ^ R + 1)
            (oppositePanelRatio ^ (2 * R) + 1)) /
        2 :=
  by
  unfold lowerPanelOrientedRisk
  exact
    (finiteBitMinimum_reindex (oppositeLowerCornerLatentEquiv R)
          (oppositeLowerObservationEquiv R) _ _
          (oppositeLowerCornerLatentEquiv_mass R u hu hs δ) _ _
          (oppositeLowerCornerLatentEquiv_observation R) _ _
          (oppositeLowerCornerLatentEquiv_target R)).trans
      (punctureCornerRisk_eq _ _ _ _ _ hδ _ _)

end
end U1.N5
