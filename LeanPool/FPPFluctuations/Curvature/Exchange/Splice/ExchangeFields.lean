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
public import LeanPool.FPPFluctuations.Curvature.Exchange.Upper.Transport
import LeanPool.FPPFluctuations.Curvature.Exchange.Splice.AlignedWeights
import LeanPool.FPPFluctuations.Curvature.Exchange.Splice.BandEdges
import LeanPool.FPPFluctuations.Curvature.Exchange.Splice.CentralWeights
import LeanPool.FPPFluctuations.Curvature.Exchange.Splice.PreservedEdges
import LeanPool.FPPFluctuations.Curvature.Exchange.Splice.Transport
import LeanPool.FPPFluctuations.Curvature.Exchange.Splice.WindowRegion
import LeanPool.FPPFluctuations.Curvature.Exchange.Upper.Anchors

/-! The two cost fields on the pieces interchanged in the window splice. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph Set CurvatureVariance.Infra.FPP

/-- On the eligible layers, the transverse estimates for the two full walks put
the edges of either walk inside the box where the fields agree. -/
theorem splice_fields_of_inner_range (μ : PtNorm 1) (t r h D D₁ : ℝ)
    {L d n s : ℕ} (hL : 1 ≤ L) (hr : 0 < r) (hrs : r = 2 * n * (L : ℝ))
    (hhs : h * r = s * (L : ℝ)) (hW : 0 < scaleW μ r t)
    (hD : 0 ≤ D) (hD₁ : D₁ ≤ D)
    (o ō : Site) (e f : Bool) (z z' ζ : PairSample) (box : Fin 4 → Set (Vertex 1))
    (hchange : ∀ c, c ∉ pairRegion (changeRegion t r (scaleW μ r t) D (siteVertex L d o))
      (siteShift L d o ō) → z' c = z c) :
    let a := siteShift L d o ō
    let C := scaledBox t r (scaleW μ r t) 1 D (siteVertex L d o)
    let H := scaledBox t r (scaleW μ r t) h D (siteVertex L d o)
    let ω := assignment C a e f (completion H a z' ζ)
    let oe := pairSite o ō e
    let of := pairSite o ō f
    let k : ℤ := (oe.1 : ℤ) - of.1
    let v : ℤ := (oe.2 - of.2) * d
    (∀ i : Fin 4, ∀ x ∈ edgesWithin L (box i),
      x ∈ layerBand L (rowCut L r oe i) (rowCut L r oe i + rowLayers L r i)) →
    (∀ x : Edge 1, (∀ i, x ∉ edgesWithin L (box i)) →
      primaryField ω x = primaryField (assignment C a e f (completion H a z ζ)) x) →
    ∀ {me mf : ℕ} (Ve : FullWalk L me) (Vf : FullWalk L mf),
    (∀ x ∈ walkEdgeSet Ve.walk, (oe.1 : ℤ) - n ≤ layerOf L x →
      layerOf L x < (oe.1 : ℤ) + n →
      |relHeight t (siteVertex L d oe) (edgeMidpoint x)| < D / 2 * scaleW μ r t) →
    (∀ w ∈ Vf.walk.support, |scaledU (siteVertex L d of) r w| ≤ 8 →
      |scaledY μ t (siteVertex L d of) r w| ≤ D₁) →
    ∀ x : Edge 1, (x ∈ walkEdgeSet Ve.walk ∨ x ∈ walkEdgeSet (upperShiftWalk k v Vf.walk)) →
      (oe.1 : ℤ) - n ≤ layerOf L x → layerOf L x < (oe.1 : ℤ) + n →
      (layerOf L x < (oe.1 : ℤ) - s ∨ (oe.1 : ℤ) + s ≤ layerOf L x) →
      primaryField ω x = translate (-(vtx (k * L) v)) (primaryField (sampleOf f z)) x ∧
        secondaryField ω x = translate (-(vtx (k * L) v)) (secondaryField (sampleOf f z)) x := by
  dsimp only
  intro hbox hprimary me mf Ve Vf hVe hVf x hx hlo hhi hside
  let oe := pairSite o ō e
  let of := pairSite o ō f
  let k : ℤ := (oe.1 : ℤ) - of.1
  let v : ℤ := (oe.2 - of.2) * d
  let shift := vtx (k * L) v
  have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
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
  have hshift : siteShift L d of oe = shift := rfl
  have hneg : siteShift L d oe of = -shift := by rw [← hshift, splice_siteShift_neg]
  rw [← hneg]
  refine splice_central_layers_weights t r (scaleW μ r t) h D L d hL hrs hhs o ō e f z z' ζ
    box hchange hbox hprimary x ?_ (ha.symm ▸ hlo) (hb.symm ▸ hhi) hside ?_
  · rcases hx with hx | hx
    · exact (splice_edge_layer_bounds Ve.walk Ve.layered hx).1
    · exact (splice_edge_layer_bounds _ ((upper_shiftWalk_layered hL k v _).mpr Vf.layered) hx).1
  rcases hx with hx | hx
  · exact (hVe x hx hlo hhi).le.trans
      (mul_le_mul_of_nonneg_right (by linarith only [hD]) hW.le)
  · obtain ⟨y, rfl⟩ := (edgeShift shift).surjective x
    have hy := (splice_edge_mem_upperShift k v Vf.walk y).mp hx
    have hLayer := splice_edge_layer_bounds Vf.walk Vf.layered hy
    have hly := (splice_layerOf_shift hL k v y).1
    change layerOf L (edgeShift shift y) = layerOf L y + k at hly
    rw [hly] at hlo hhi
    change (oe.1 : ℤ) - n ≤ layerOf L y + k at hlo
    change layerOf L y + k < (oe.1 : ℤ) + n at hhi
    have hl : (of.1 : ℤ) - n ≤ layerOf L y := by dsimp only [k] at hlo; omega
    have hu : layerOf L y + 1 ≤ (of.1 : ℤ) + n := by dsimp only [k] at hhi; omega
    have hl' := Int.cast_le (R := ℝ).mpr (mul_le_mul_of_nonneg_right hl (Int.natCast_nonneg L))
    have hu' := Int.cast_le (R := ℝ).mpr (mul_le_mul_of_nonneg_right hu (Int.natCast_nonneg L))
    have hnr : (0 : ℝ) ≤ (n : ℝ) * L := by positivity
    have hpos : (of.1 : ℤ) * L = (siteVertex L d of).1 := rfl
    have hyHeight := splice_midpoint_height_of_range μ t r 8 D₁ hL hr hW
      (siteVertex L d of) Vf.walk hVf hy (j := layerOf L y) ⟨hLayer.1, rfl⟩
      (by rw [← hpos]; push_cast at hl' ⊢; nlinarith only [hl', hrs, hnr])
      (by rw [← hpos]; push_cast at hu' ⊢; nlinarith only [hu', hrs, hnr])
    rw [← hshift, (splice_relative_midpoint_shift L d of oe t y).2]
    exact hyHeight.trans (mul_le_mul_of_nonneg_right hD₁ hW.le)

end FPPCurvature
