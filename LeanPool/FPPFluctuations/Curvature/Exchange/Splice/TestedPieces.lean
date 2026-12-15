/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
public import LeanPool.FPPFluctuations.Curvature.Exchange.Upper.Transport
public import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Translation
import LeanPool.FPPFluctuations.Curvature.Exchange.Splice.ExchangeFields
import LeanPool.FPPFluctuations.Curvature.Exchange.Splice.PreservedEdges
import LeanPool.FPPFluctuations.Curvature.Exchange.Splice.WindowBand

/-! The shared edge and equality of the fields for each pair of tested full walks. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph Set CurvatureVariance.Infra.FPP

private theorem splice_append_subedges {u v w : Vertex 1}
    (p : (latticeGraph 1).Walk u v) (q : (latticeGraph 1).Walk v w)
    (x : Edge 1) (hx : x ∈ walkEdgeSet p ∨ x ∈ walkEdgeSet q) :
    x ∈ walkEdgeSet (p.append q) := by
  change x.val ∈ (p.append q).edges
  rw [Walk.edges_append]
  exact List.mem_append.mpr hx

/-- Apply the radius-sharing test to the restored walk and the original optimizer. On the
layers from the resulting band edge to the window, the two full walks have common fields. -/
theorem splice_tested_pieces (μ : PtNorm 1) (t r h D D₁ ξ D₀ : ℝ)
    {L d n s ρ : ℕ} (hL : 1 ≤ L) (hr : 0 < r)
    (hrρ : r = (ρ : ℝ) * L) (hrs : r = 8 * n * (L : ℝ))
    (hhs : h * r = s * (L : ℝ)) (hs : s ≤ 2 * n)
    (hW : 0 < scaleW μ r t) (hD : 0 ≤ D) (hD₁ : D₁ ≤ D)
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
    ∀ (pe pf : LayerProblem) (right : Bool) (J : Fin 2),
    RadiusSharesEdges μ t L 0 pf.m (problemInitPrice μ t pf) (problemFinalPrice μ t pf)
      ξ D₀ (1 / 16) 4 ρ (siteVertex L d of) (primaryField (sampleOf f z)) →
    ∀ (R Vf : FullWalk L pf.m),
    IsPassTestWalk μ t L 0 pf.m (problemInitPrice μ t pf J) (problemFinalPrice μ t pf J)
      ξ D₀ 4 ρ (siteVertex L d of) (primaryField (sampleOf f z)) R.walk →
    IsPassTestWalk μ t L 0 pf.m (problemInitPrice μ t pf J) (problemFinalPrice μ t pf J)
      ξ D₀ 4 ρ (siteVertex L d of) (primaryField (sampleOf f z)) Vf.walk →
    ∀ (Ve : FullWalk L pe.m) {κ : OptionKind} (U : OptionWalk L d pe.m oe.1 κ),
    Ve.walk.darts = (U.pre.darts ++ U.mid.darts) ++ U.post.darts →
    (∀ x : Edge 1, InBands L r oe x →
      (x ∈ walkEdgeSet U.pre ∨ x ∈ walkEdgeSet U.post ↔
        edgeShift (siteShift L d oe of) x ∈ walkEdgeSet R.walk)) →
    ∀ {ce cf y w : ℤ},
    ce = (if right then (oe.1 : ℤ) + s else (oe.1 : ℤ) - s) →
    cf = (if right then (of.1 : ℤ) + s else (of.1 : ℤ) - s) →
    ∀ (p : (latticeGraph 1).Walk (cutSite L 0 Ve.y₀) (cutSite L ce y))
      (q : (latticeGraph 1).Walk (cutSite L ce y) (cutSite L pe.m Ve.y₁))
      (p' : (latticeGraph 1).Walk (cutSite L 0 Vf.y₀) (cutSite L cf w))
      (q' : (latticeGraph 1).Walk (cutSite L cf w) (cutSite L pf.m Vf.y₁)),
    IsLayeredWalk L 0 ce p → IsLayeredWalk L ce pe.m q →
    IsLayeredWalk L 0 cf p' → IsLayeredWalk L cf pf.m q' →
    Ve.walk = p.append q → Vf.walk = p'.append q' →
    (∀ x ∈ walkEdgeSet Ve.walk, (oe.1 : ℤ) - (4 * n : ℕ) ≤ layerOf L x →
      layerOf L x < (oe.1 : ℤ) + (4 * n : ℕ) →
      |relHeight t (siteVertex L d oe) (edgeMidpoint x)| < D / 2 * scaleW μ r t) →
    (∀ w ∈ Vf.walk.support, |scaledU (siteVertex L d of) r w| ≤ 8 →
      |scaledY μ t (siteVertex L d of) r w| ≤ D₁) →
    ∃ x : Edge 1, (if right then x ∈ walkEdgeSet q ∧ x ∈ walkEdgeSet (upperShiftWalk k v q')
      else x ∈ walkEdgeSet p ∧ x ∈ walkEdgeSet (upperShiftWalk k v p')) ∧
      ∀ y : Edge 1,
        (if right then y ∈ walkEdgeSet q ∨ y ∈ walkEdgeSet (upperShiftWalk k v q')
          else y ∈ walkEdgeSet p ∨ y ∈ walkEdgeSet (upperShiftWalk k v p')) →
        (if right then ce ≤ layerOf L y ∧ layerOf L y ≤ layerOf L x
          else layerOf L x ≤ layerOf L y ∧ layerOf L y < ce) →
        primaryField ω y = translate (-(vtx (k * L) v)) (primaryField (sampleOf f z)) y ∧
          secondaryField ω y = translate (-(vtx (k * L) v)) (secondaryField (sampleOf f z)) y := by
  dsimp only
  intro hbox hprimary pe pf right J htest R Vf hR hVf Ve κ U hU hband ce cf y w
    hce hcf p q p' q' hp hq hp' hq' hVe hVf' hYe hYf
  let oe := pairSite o ō e
  let of := pairSite o ō f
  let k : ℤ := (oe.1 : ℤ) - of.1
  let v : ℤ := (oe.2 - of.2) * d
  obtain ⟨x, hx, hxl⟩ := splice_shared_window_pieces μ t hL pe pf oe of
    (primaryField (sampleOf f z)) ξ D₀ (hrρ.symm.trans hrs) hs right htest J R Vf hR hVf
    Ve U hU (hrρ ▸ hband) hce hcf p q p' q' hp hq hp' hq' hVe hVf'
  dsimp only [oe] at hxl
  refine ⟨x, hx, ?_⟩
  intro edge he hel
  have hrs' : r = 2 * ((4 * n : ℕ) : ℝ) * L := by push_cast; rw [hrs]; ring
  have half := splice_fields_of_inner_range μ t r h D D₁ hL hr hrs' hhs hW hD hD₁
    o ō e f z z' ζ box hchange hbox hprimary Ve Vf hYe hYf edge
  apply half
  · rcases right with _ | _
    · change edge ∈ walkEdgeSet p ∨ edge ∈ walkEdgeSet (upperShiftWalk k v p') at he
      rcases he with he | he
      · exact Or.inl (hVe ▸ splice_append_subedges p q edge (Or.inl he))
      · right
        obtain ⟨j, rfl⟩ := (edgeShift (vtx (k * L) v)).surjective edge
        apply (splice_edge_mem_upperShift k v Vf.walk j).mpr
        exact hVf' ▸ splice_append_subedges p' q' j
          (Or.inl ((splice_edge_mem_upperShift k v p' j).mp he))
    · change edge ∈ walkEdgeSet q ∨ edge ∈ walkEdgeSet (upperShiftWalk k v q') at he
      rcases he with he | he
      · exact Or.inl (hVe ▸ splice_append_subedges p q edge (Or.inr he))
      · right
        obtain ⟨j, rfl⟩ := (edgeShift (vtx (k * L) v)).surjective edge
        apply (splice_edge_mem_upperShift k v Vf.walk j).mpr
        exact hVf' ▸ splice_append_subedges p' q' j
          (Or.inr ((splice_edge_mem_upperShift k v q' j).mp he))
  · cases right <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hce hxl hel
    · omega
    · omega
  · cases right <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hce hxl hel
    · omega
    · omega
  · cases right <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hce hel
    · exact Or.inl (hce ▸ hel.2)
    · exact Or.inr (hce ▸ hel.1)

end FPPCurvature
