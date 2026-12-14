/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
public import LeanPool.FPPFluctuations.Curvature.Exchange.Upper.Transport
import LeanPool.FPPFluctuations.Curvature.Exchange.Splice.AlignedWeights
import LeanPool.FPPFluctuations.Curvature.Exchange.Splice.BandEdges
import LeanPool.FPPFluctuations.Curvature.Exchange.Splice.Transport
import LeanPool.FPPFluctuations.Curvature.Exchange.Upper.Windows
import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal

/-! Edges found by the shared-edge test are also present in the assignment's optimizer. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

/-- Edge membership under the cut-index form of walk translation. -/
theorem splice_edge_mem_upperShift {L : ℕ} {a b y z : ℤ} (k v : ℤ)
    (p : (latticeGraph 1).Walk (cutSite L a y) (cutSite L b z)) (x : Edge 1) :
    edgeShift (vtx (k * L) v) x ∈ walkEdgeSet (upperShiftWalk k v p) ↔ x ∈ walkEdgeSet p := by
  have he := splice_edge_mem_shift (vtx (k * L) v) p x
  change _ ∈ (upperShiftWalk k v p).edges ↔ x.val ∈ p.edges
  rw [upperShiftWalk, Walk.edges_copy]
  exact he

/-- A restored band edge, aligned back to the assignment, belongs to the underlying ordinary
full walk of the option. Its layer translates by the sites' difference in cut indices. -/
theorem splice_restored_edge_in_full {L d me mf i : ℕ} (hL : 0 < L)
    (oe of : Site) (r : ℝ) {κ : OptionKind}
    (R : FullWalk L mf) (V : FullWalk L me) (W : OptionWalk L d me i κ)
    (hV : V.walk.darts = (W.pre.darts ++ W.mid.darts) ++ W.post.darts)
    (hR : ∀ x : Edge 1, InBands L r oe x →
      (x ∈ walkEdgeSet W.pre ∨ x ∈ walkEdgeSet W.post ↔
        edgeShift (siteShift L d oe of) x ∈ walkEdgeSet R.walk))
    {x : Edge 1} (hx : x ∈ walkEdgeSet R.walk) (hn : ¬ IsJoiningVertical L x)
    (hband : (scaledCut L r of (-3 / 8) ≤ layerOf L x ∧ layerOf L x < scaledCut L r of (-1 / 4)) ∨
      (scaledCut L r of (1 / 4) ≤ layerOf L x ∧ layerOf L x < scaledCut L r of (3 / 8))) :
    let y := edgeShift (siteShift L d of oe) x
    y ∈ walkEdgeSet V.walk ∧
      layerOf L y = layerOf L x + ((oe.1 : ℤ) - of.1) := by
  dsimp only
  let y := edgeShift (siteShift L d of oe) x
  have hL' := splice_layerOf_shift hL ((oe.1 : ℤ) - of.1) ((oe.2 - of.2) * d) x
  change layerOf L y = _ ∧ (IsJoiningVertical L y ↔ IsJoiningVertical L x) at hL'
  have ht (u : ℝ) : scaledCut L r of u + ((oe.1 : ℤ) - of.1) = scaledCut L r oe u :=
    upper_scaledCut_translate L r of oe u
  have hband' : InBands L r oe y := by
    refine ⟨fun hy => hn (hL'.2.mp hy), ?_⟩
    rw [hL'.1, ← ht (-3 / 8), ← ht (-1 / 4), ← ht (1 / 4), ← ht (3 / 8)]
    simpa only [add_le_add_iff_right, add_lt_add_iff_right] using hband
  have he : edgeShift (siteShift L d oe of) y = x := by
    rw [splice_siteShift_neg L d of oe]
    exact splice_edgeShift_neg_cancel _ _
  refine ⟨splice_edge_in_combined V W hV ((hR y hband').mpr ?_), hL'.1⟩
  rwa [he]

end FPPCurvature
