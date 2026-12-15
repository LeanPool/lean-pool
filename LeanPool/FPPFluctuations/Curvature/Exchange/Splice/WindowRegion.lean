/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Basic
import LeanPool.FPPFluctuations.Curvature.Exchange.Upper.Midpoints
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks

/-! The transverse bound on the pieces interchanged in the window splice. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph Set

/-- On the segment between two cuts, the full walk of an ordinary option inherits its edge
confinement. The dart list is the concatenation of the three pieces. -/
theorem splice_full_edge_region {L d m i : ℕ} {κ : OptionKind}
    (V : FullWalk L m) (U : OptionWalk L d m i κ) {c₁ c₂ : ℕ} {E : Set (Edge 1)}
    (hU : V.walk.darts = (U.pre.darts ++ U.mid.darts) ++ U.post.darts)
    (hE : U.InRegion c₁ c₂ E)
    {x : Edge 1} (hx : x ∈ walkEdgeSet V.walk)
    (hlo : (c₁ : ℤ) ≤ layerOf L x) (hhi : layerOf L x < c₂) : x ∈ E := by
  change x.val ∈ V.walk.edges at hx
  rw [Walk.edges_eq_map_darts, hU, List.mem_map] at hx
  obtain ⟨d, hd, he⟩ := hx
  have he' : (⟨d.edge, d.edge_mem⟩ : Edge 1) = x := Subtype.ext he
  rw [← he'] at hlo hhi ⊢
  rcases List.mem_append.mp hd with hd | hd
  · rcases List.mem_append.mp hd with hd | hd
    · exact hE.1 d hd hlo
    · exact hE.2.1 d hd
  · exact hE.2.2 d hd hhi

/-- In a layer whose two faces lie in the tested time range, each visited edge inherits the
walk's transverse bound at its midpoint. -/
theorem splice_midpoint_height_of_range (μ : PtNorm 1) (t r B D : ℝ) {L : ℕ}
    (hL : 1 ≤ L) (hr : 0 < r) (hW : 0 < scaleW μ r t) (o : Vertex 1)
    {u v : Vertex 1} (p : (latticeGraph 1).Walk u v)
    (hHeight : ∀ v ∈ p.support, |scaledU o r v| ≤ B → |scaledY μ t o r v| ≤ D)
    {x : Edge 1} (hx : x ∈ walkEdgeSet p) {j : ℤ} (hj : InLayer L j x)
    (ha : (o.1 : ℝ) - B * r ≤ ((j * L : ℤ) : ℝ))
    (hb : (((j + 1) * L : ℤ) : ℝ) ≤ (o.1 : ℝ) + B * r) :
    |relHeight t o (edgeMidpoint x)| ≤ D * scaleW μ r t := by
  apply upper_midpoint_height_bound
  intro w hw
  have hcols := ((inLayer_iff_mem_stripEdgeSet hL j x).mp hj).1 w hw
  have hlo : ((j * L : ℤ) : ℝ) ≤ (w.1 : ℝ) := by exact_mod_cast hcols.1
  have hhi : (w.1 : ℝ) ≤ (((j + 1) * L : ℤ) : ℝ) := by exact_mod_cast hcols.2
  have hs : w ∈ p.support := Walk.mem_support_of_mem_edges (p := p) (e := x.val) hx hw
  have hU : |scaledU o r w| ≤ B := by
    rw [scaledU, abs_div, abs_of_pos hr, div_le_iff₀ hr, Int.cast_sub, abs_le]
    exact ⟨by linarith only [ha, hlo], by linarith only [hb, hhi]⟩
  have hY := hHeight w hs hU
  rwa [scaledY, abs_div, abs_of_pos hW, div_le_iff₀ hW] at hY

end FPPCurvature
