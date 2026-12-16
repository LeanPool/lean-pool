/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
import LeanPool.FPPFluctuations.Curvature.Exchange.Splice.Confinement
import LeanPool.FPPFluctuations.Curvature.Exchange.Splice.Rows
import LeanPool.FPPFluctuations.Curvature.Exchange.Splice.WindowRegion
import LeanPool.FPPFluctuations.Curvature.Exchange.Outside.Field
import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal

/-! Edges between the inner row faces inherit the confinement of the central pieces. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph Set

/-- Apply the bounds from y:hit from the end of row 1 to the start of row 2. -/
theorem splice_assignment_inner_height (μ : PtNorm 1) (t r C D : ℝ)
    {L d m n : ℕ} (hL : 1 ≤ L) (hrs : r = 2 * n * (L : ℝ))
    (hW : 0 < scaleW μ r t) (hC : C < D / 2)
    (o : Site) (hn : n ≤ o.1)
    (V : FullWalk L m) {κ : OptionKind} (W : OptionWalk L d m o.1 κ)
    (hV : V.walk.darts = (W.pre.darts ++ W.mid.darts) ++ W.post.darts)
    {a₁ b₁ a₂ b₂ : ℕ}
    (hab₁ : a₁ < b₁) (hb₁ : b₁ ≤ W.pre.length)
    (hab₂ : a₂ < b₂) (hb₂ : b₂ ≤ W.post.length)
    (hrow₁ : IsLayeredWalk L (rowCut L r o 1) (rowCut L r o 1 + rowLayers L r 1)
      ((W.pre.drop a₁).take (b₁ - a₁)))
    (hrow₂ : IsLayeredWalk L (rowCut L r o 2) (rowCut L r o 2 + rowLayers L r 2)
      ((W.post.drop a₂).take (b₂ - a₂)))
    (hpre : ∀ j : ℕ, b₁ ≤ j → j ≤ W.pre.length →
      |scaledY μ t (siteVertex L d o) r (W.pre.getVert j)| ≤ C)
    (hmid : ∀ v ∈ W.mid.support, |scaledY μ t (siteVertex L d o) r v| ≤ C)
    (hpost : ∀ j : ℕ, j ≤ a₂ → |scaledY μ t (siteVertex L d o) r (W.post.getVert j)| ≤ C)
    {x : Edge 1} (hx : x ∈ walkEdgeSet V.walk)
    (hlo : (o.1 : ℤ) - n ≤ layerOf L x) (hhi : layerOf L x < (o.1 : ℤ) + n) :
    |relHeight t (siteVertex L d o) (edgeMidpoint x)| < D / 2 * scaleW μ r t := by
  have hb₁' : b₁ ≤ W.pre.darts.length := by simpa only [Walk.length_darts] using hb₁
  have hb₂' : b₂ ≤ W.post.darts.length := by simpa only [Walk.length_darts] using hb₂
  have hlast := (splice_segment_boundary_layers W.pre hab₁ hb₁' hrow₁).2
  have hfirst := (splice_segment_boundary_layers W.post hab₂ hb₂' hrow₂).1
  have hr₁ := outside_row_geometry (show 0 < L from hL) o n 1
  have hr₂ := outside_row_geometry (show 0 < L from hL) o n 2
  have hcut₁ : rowCut L r o 1 + (rowLayers L r 1 : ℤ) = (o.1 : ℤ) - n := by
    rw [hrs, hr₁.1, hr₁.2]
    norm_num
    omega
  have hcut₂ : rowCut L r o 2 = (o.1 : ℤ) + n := by
    rw [hrs, hr₂.1]
    norm_num
  have hl : ((o.1 - n : ℕ) : ℤ) = (o.1 : ℤ) - n := Int.ofNat_sub hn
  have hu : ((o.1 + n : ℕ) : ℤ) = (o.1 : ℤ) + n := Nat.cast_add _ _
  rw [hcut₁, ← hl] at hlast
  rw [hcut₂, ← hu] at hfirst
  have hmiddle := splice_inRegion_of_height_bounds μ t r C D (siteVertex L d o) hW hC W
    (by omega : 0 < b₁) hb₁' (hab₂.trans_le hb₂') hlast hfirst hpre hmid hpost
  exact splice_full_edge_region V W hV hmiddle hx (hl.symm ▸ hlo) (hu.symm ▸ hhi)

end FPPCurvature
