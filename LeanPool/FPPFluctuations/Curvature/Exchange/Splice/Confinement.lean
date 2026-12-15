/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
import LeanPool.FPPFluctuations.Curvature.Exchange.Upper.Midpoints
import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal

/-! Midpoint confinement between window cuts from the vertex bounds of y:hit (pl:4869). -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph Set

private theorem splice_layer_monotone {u v : Vertex 1}
    (p : (latticeGraph 1).Walk u v) {L : ℕ} {a b : ℤ} (hp : IsLayeredWalk L a b p)
    {i j : ℕ} (hi : i < p.darts.length) (hj : j < p.darts.length) (hij : i ≤ j) :
    layerOf L ⟨(getElem p.darts i hi).edge, (getElem p.darts i hi).edge_mem⟩ ≤
      layerOf L ⟨(getElem p.darts j hj).edge, (getElem p.darts j hj).edge_mem⟩ := by
  rcases hij.eq_or_lt with rfl | h
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp (List.pairwise_map.mp hp.2) _ _ hi hj h

private theorem splice_dart_height_bound {u v : Vertex 1} (p : (latticeGraph 1).Walk u v)
    (μ : PtNorm 1) (t r C : ℝ) (o : Vertex 1) (hW : 0 < scaleW μ r t)
    {i : ℕ} (hi : i < p.darts.length)
    (h₁ : |scaledY μ t o r (p.getVert i)| ≤ C)
    (h₂ : |scaledY μ t o r (p.getVert (i + 1))| ≤ C) :
    |relHeight t o (edgeMidpoint ⟨(getElem p.darts i hi).edge,
      (getElem p.darts i hi).edge_mem⟩)| ≤ C * scaleW μ r t := by
  apply upper_midpoint_height_bound
  intro x hx
  rw [Walk.darts_getElem_eq_getVert i hi] at hx
  have he : x = p.getVert i ∨ x = p.getVert (i + 1) := Sym2.mem_iff.mp hx
  rcases he with rfl | rfl
  · rwa [scaledY, abs_div, abs_of_pos hW, div_le_iff₀ hW] at h₁
  · rwa [scaledY, abs_div, abs_of_pos hW, div_le_iff₀ hW] at h₂

/-- After a dart strictly before the first window, and before a dart at or beyond the final
window, the vertex estimates of y:hit imply the required midpoint estimate. -/
theorem splice_inRegion_of_height_bounds (μ : PtNorm 1) (t r C D : ℝ) {L d m i : ℕ}
    (o : Vertex 1) (hW : 0 < scaleW μ r t) (hC : C < D / 2)
    {κ : OptionKind} (W : OptionWalk L d m i κ) {c₁ c₂ a b : ℕ}
    (hb : 0 < b) (hb' : b ≤ W.pre.darts.length) (ha : a < W.post.darts.length)
    (hlo : let x := getElem W.pre.darts (b - 1) (by omega)
      layerOf L ⟨x.edge, x.edge_mem⟩ < (c₁ : ℤ))
    (hhi : let x := getElem W.post.darts a ha
      (c₂ : ℤ) ≤ layerOf L ⟨x.edge, x.edge_mem⟩)
    (hpre : ∀ j : ℕ, b ≤ j → j ≤ W.pre.length → |scaledY μ t o r (W.pre.getVert j)| ≤ C)
    (hmid : ∀ v ∈ W.mid.support, |scaledY μ t o r v| ≤ C)
    (hpost : ∀ j : ℕ, j ≤ a → |scaledY μ t o r (W.post.getVert j)| ≤ C) :
    W.InRegion c₁ c₂ {x | |relHeight t o (edgeMidpoint x)| < D / 2 * scaleW μ r t} := by
  have hC' := mul_lt_mul_of_pos_right hC hW
  refine ⟨?_, ?_, ?_⟩
  · intro x hx hxlo
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    have hjb : b ≤ j := by
      by_contra hb
      have h := splice_layer_monotone W.pre W.pre_layered hj (show b - 1 < W.pre.darts.length by
      omega)
        (show j ≤ b - 1 by omega)
      exact (not_lt_of_ge hxlo) (h.trans_lt hlo)
    have hj' : j < W.pre.length := by simpa only [Walk.length_darts] using hj
    exact (splice_dart_height_bound W.pre μ t r C o hW hj (hpre _ hjb hj'.le)
      (hpre _ (by omega) (by omega))).trans_lt hC'
  · intro x hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    exact (splice_dart_height_bound W.mid μ t r C o hW hj
      (hmid _ (Walk.getVert_mem_support _ _)) (hmid _ (Walk.getVert_mem_support _ _))).trans_lt hC'
  · intro x hx hxhi
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    have hja : j + 1 ≤ a := by
      by_contra hj'
      have h := splice_layer_monotone W.post W.post_layered ha hj (show a ≤ j by omega)
      exact (not_le_of_gt hxhi) (hhi.trans h)
    exact (splice_dart_height_bound W.post μ t r C o hW hj
      (hpost _ (by omega)) (hpost _ hja)).trans_lt hC'

end FPPCurvature
