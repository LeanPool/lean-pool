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
import LeanPool.FPPFluctuations.Curvature.Exchange.Splice.Annulus
import LeanPool.FPPFluctuations.Curvature.Exchange.Upper.Midpoints

/-! Common primary and secondary weights in the assignment's coordinates. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice Set CurvatureVariance.Infra.FPP

/-- Translating an edge by a vector and its opposite returns the original edge. -/
theorem splice_edgeShift_neg_cancel (a : Vertex 1) (x : Edge 1) :
    edgeShift (-a) (edgeShift a x) = x := by
  apply Subtype.ext
  change Sym2.map (fun v : Vertex 1 => v + -a) (Sym2.map (fun v : Vertex 1 => v + a) x.val) = x.val
  rw [Sym2.map_map]
  have hi : (fun v : Vertex 1 => v + a + -a) = id := by
    funext v
    exact add_neg_cancel_right v a
  change Sym2.map (fun v => v + a + -a) x.val = x.val
  rw [hi]
  simpa only [id] using (congrFun Sym2.map_id' x.val)

/-- The alignment maps the original site's center to the assignment's center. -/
theorem splice_siteShift_neg (L d : ℕ) (o o' : Site) :
    siteShift L d o' o = -siteShift L d o o' := by
  ext j <;> simp only [siteShift, vtx, Prod.fst_neg, Prod.snd_neg, Pi.neg_apply] <;> ring

/-- Translating an edge between the two site coordinate frames leaves its relative midpoint
coordinates unchanged. -/
theorem splice_relative_midpoint_shift (L d : ℕ) (o o' : Site) (t : ℝ) (x : Edge 1) :
    let y := edgeShift (siteShift L d o o') x
    (edgeMidpoint y).1 - ((siteVertex L d o').1 : ℝ) =
      (edgeMidpoint x).1 - ((siteVertex L d o).1 : ℝ) ∧
    relHeight t (siteVertex L d o') (edgeMidpoint y) = relHeight t (siteVertex L d o) (edgeMidpoint
    x) := by
  dsimp only
  rw [upper_shift_midpoint]
  constructor <;> simp only [relHeight, siteShift, siteVertex, cutSite, vtx, Int.cast_mul,
  Int.cast_sub,
    Int.cast_natCast] <;> ring

/-- The original field can be read in assignment coordinates anywhere in the swap box outside
the hole and between the inner row faces. -/
theorem splice_aligned_annulus_weights (t r W h D : ℝ) (L d : ℕ) {s : ℕ}
    (hL : (L : ℝ) ≠ 0) (hrs : r = 2 * s * L)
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
    ∀ x : Edge 1,
      |(edgeMidpoint x).1 - ((siteVertex L d oe).1 : ℝ)| ≤ r →
      h * r < |(edgeMidpoint x).1 - ((siteVertex L d oe).1 : ℝ)| →
      |relHeight t (siteVertex L d oe) (edgeMidpoint x)| ≤ D * W →
      scaledCut L r oe (-1 / 2) ≤ layerOf L x →
      layerOf L x < scaledCut L r oe (1 / 2) →
      primaryField ω x = translate (siteShift L d oe of) (primaryField (sampleOf f z)) x ∧
        secondaryField ω x = translate (siteShift L d oe of) (secondaryField (sampleOf f z)) x := by
  dsimp only
  intro hbox hprimary x htime hhole hheight hlo hhi
  let oe := pairSite o ō e
  let of := pairSite o ō f
  let y := edgeShift (siteShift L d oe of) x
  obtain ⟨hU, hY⟩ := splice_relative_midpoint_shift L d oe of t x
  have he : edgeShift (siteShift L d of oe) y = x := by
    rw [splice_siteShift_neg]
    exact splice_edgeShift_neg_cancel _ _
  have hC : (f, (WeightKind.primary, y)) ∈
      pairRegion (scaledBox t r W 1 D (siteVertex L d o)) (siteShift L d o ō) := by
    rw [upper_pairRegion_scaledBox_iff]
    refine ⟨?_, ?_⟩
    · change |(edgeMidpoint y).1 - ((siteVertex L d of).1 : ℝ)| ≤ 1 * r
      rwa [hU, one_mul]
    · change |relHeight t (siteVertex L d of) (edgeMidpoint y)| ≤ D * W
      rwa [hY]
  have hH : (f, (WeightKind.primary, y)) ∉
      pairRegion (scaledBox t r W h D (siteVertex L d o)) (siteShift L d o ō) := by
    rw [upper_pairRegion_scaledBox_iff]
    intro hHy
    have := hHy.1
    change |(edgeMidpoint y).1 - ((siteVertex L d of).1 : ℝ)| ≤ h * r at this
    rw [hU] at this
    exact (not_le_of_gt hhole) this
  have hread := splice_annulus_weights t r W h D L d hL hrs o ō e f z z' ζ box hchange
    hbox hprimary y hC hH
  dsimp only at hread
  rw [show edgeShift (siteShift L d (pairSite o ō f) (pairSite o ō e)) y = x from he] at hread
  exact hread hlo hhi

end FPPCurvature
