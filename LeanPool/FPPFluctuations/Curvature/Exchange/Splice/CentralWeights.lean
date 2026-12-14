/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
public import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Translation
import LeanPool.FPPFluctuations.Curvature.Exchange.Splice.AlignedWeights
import LeanPool.FPPFluctuations.Curvature.Exchange.Upper.Anchors
import LeanPool.FPPFluctuations.Curvature.Exchange.Upper.Midpoints

/-! Common fields on whole layers of the central annulus (pl:4885–4894). -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice Set CurvatureVariance.Infra.FPP

/-- An eligible edge between the inner row faces and outside the window cuts has both weights
from the aligned original field if its transverse midpoint lies inside the swap box. -/
theorem splice_central_layers_weights (t r W h D : ℝ) (L d : ℕ) {n s : ℕ}
    (hL : 1 ≤ L) (hrs : r = 2 * n * L) (hhs : h * r = s * (L : ℝ))
    (o ō : Site) (e f : Bool) (z z' ζ : PairSample) (box : Fin 4 → Set (Vertex 1))
    (hchange : ∀ c, c ∉ pairRegion (changeRegion t r W D (siteVertex L d o))
      (siteShift L d o ō) → z' c = z c) :
    let a := siteShift L d o ō
    let C := scaledBox t r W 1 D (siteVertex L d o)
    let H := scaledBox t r W h D (siteVertex L d o)
    let ω := assignment C a e f (completion H a z' ζ)
    let oe := pairSite o ō e
    let of := pairSite o ō f
    (∀ i : Fin 4, ∀ x ∈ edgesWithin L (box i),
      x ∈ layerBand L (rowCut L r oe i) (rowCut L r oe i + rowLayers L r i)) →
    (∀ x : Edge 1, (∀ i, x ∉ edgesWithin L (box i)) →
      primaryField ω x = primaryField (assignment C a e f (completion H a z ζ)) x) →
    ∀ x : Edge 1, ¬ IsJoiningVertical L x →
      scaledCut L r oe (-1 / 2) ≤ layerOf L x →
      layerOf L x < scaledCut L r oe (1 / 2) →
      (layerOf L x < (oe.1 : ℤ) - s ∨ (oe.1 : ℤ) + s ≤ layerOf L x) →
      |relHeight t (siteVertex L d oe) (edgeMidpoint x)| ≤ D * W →
      primaryField ω x = translate (siteShift L d oe of) (primaryField (sampleOf f z)) x ∧
        secondaryField ω x = translate (siteShift L d oe of) (secondaryField (sampleOf f z)) x := by
  dsimp only
  intro hbox hprimary x hx hlo hhi hside hheight
  let oe := pairSite o ō e
  let j := layerOf L x
  have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
  obtain ⟨hl, hh⟩ := upper_layer_midpoint_strict hL j x ⟨hx, rfl⟩
  have ha : scaledCut L r oe (-1 / 2) = (oe.1 : ℤ) - n := by
    rw [sub_eq_add_neg]
    apply upper_scaledCut_eq _ _ _ _ hL'.ne'
    rw [hrs]
    push_cast
    ring
  have hb : scaledCut L r oe (1 / 2) = (oe.1 : ℤ) + n := by
    apply upper_scaledCut_eq _ _ _ _ hL'.ne'
    rw [hrs]
    push_cast
    ring
  have htime : |(edgeMidpoint x).1 - ((siteVertex L d oe).1 : ℝ)| ≤ r := by
    change scaledCut L r oe (-1 / 2) ≤ j at hlo
    change j < scaledCut L r oe (1 / 2) at hhi
    rw [ha] at hlo
    rw [hb] at hhi
    have hl' : (((oe.1 : ℤ) - n) * L : ℤ) ≤ j * L :=
      mul_le_mul_of_nonneg_right hlo (Int.natCast_nonneg L)
    have hh' : ((j + 1) * L : ℤ) ≤ ((oe.1 : ℤ) + n) * L :=
      mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg L)
    have hlR := (Int.cast_le (R := ℝ)).mpr hl'
    have hhR := (Int.cast_le (R := ℝ)).mpr hh'
    have hn : (0 : ℝ) ≤ (n : ℝ) * L := by positivity
    simp only [siteVertex, cutSite, vtx, abs_le, Int.cast_mul, Int.cast_natCast, hrs]
    push_cast at hlR hhR hl hh
    exact ⟨by linarith only [hlR, hl, hn], by linarith only [hhR, hh, hn]⟩
  have hhole : h * r < |(edgeMidpoint x).1 - ((siteVertex L d oe).1 : ℝ)| := by
    rw [hhs, lt_abs]
    rcases hside with hs | hs
    · right
      have hh' : ((j + 1) * L : ℤ) ≤ ((oe.1 : ℤ) - s) * L :=
        mul_le_mul_of_nonneg_right (by dsimp only [j, oe] at *; omega) (Int.natCast_nonneg L)
      have hhR := (Int.cast_le (R := ℝ)).mpr hh'
      simp only [siteVertex, cutSite, vtx, Int.cast_mul, Int.cast_natCast]
      push_cast at hhR hh
      linarith only [hhR, hh]
    · left
      have hl' : (((oe.1 : ℤ) + s) * L : ℤ) ≤ j * L :=
        mul_le_mul_of_nonneg_right hs (Int.natCast_nonneg L)
      have hlR := (Int.cast_le (R := ℝ)).mpr hl'
      simp only [siteVertex, cutSite, vtx, Int.cast_mul, Int.cast_natCast]
      push_cast at hlR hl
      linarith only [hlR, hl]
  exact splice_aligned_annulus_weights t r W h D L d hL'.ne' hrs o ō e f z z' ζ box hchange
    hbox hprimary x htime hhole hheight hlo hhi

end FPPCurvature
