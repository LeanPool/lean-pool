/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Basic
public import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Translation
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.Geodesics.Basic
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps

/-! Transport of layered pieces across aligned lattice coordinates (pl:4885–4894). -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph CurvatureVariance.Infra.Percolation
  CurvatureVariance.Infra.FPP

/-- Translation by a whole number of layers transports the layer and joining-edge tests. -/
theorem splice_layerOf_shift {L : ℕ} (hL : 0 < L) (k v : ℤ) (x : Edge 1) :
    let a := vtx (k * L) v
    layerOf L (edgeShift a x) = layerOf L x + k ∧
      (IsJoiningVertical L (edgeShift a x) ↔ IsJoiningVertical L x) := by
  have hn : (L : ℤ) ≠ 0 := by omega
  obtain ⟨e, he⟩ := x
  induction e using Sym2.ind with
  | mk u w =>
    have hm : min (u.1 + k * L) (w.1 + k * L) = min u.1 w.1 + k * L := by omega
    change min (u.1 + k * L) (w.1 + k * L) / (L : ℤ) =
      min u.1 w.1 / (L : ℤ) + k ∧
      ((u.1 + k * L = w.1 + k * L ∧ (L : ℤ) ∣ min (u.1 + k * L) (w.1 + k * L)) ↔
        (u.1 = w.1 ∧ (L : ℤ) ∣ min u.1 w.1))
    constructor
    · rw [hm, Int.add_mul_ediv_right _ _ hn]
    · rw [hm, dvd_add_left (dvd_mul_left _ _), add_right_cancel_iff]

/-- A translated walk is layered on the translated interval, including when a cut is negative. -/
theorem splice_shift_layered {L : ℕ} (hL : 0 < L) (k v : ℤ) {a b : ℤ} {u w : Vertex 1}
    (p : (latticeGraph 1).Walk u w) :
    IsLayeredWalk L (a + k) (b + k) (p.map (latticeShift (vtx (k * L) v)).toHom) ↔
      IsLayeredWalk L a b p := by
  let φ := (latticeShift (vtx (k * L) v)).toHom
  have hd (x : (latticeGraph 1).Dart) :
      (⟨(φ.mapDart x).edge, (φ.mapDart x).edge_mem⟩ : Edge 1) = edgeShift (vtx (k * L) v)
        ⟨x.edge, x.edge_mem⟩ := rfl
  change IsLayeredWalk L (a + k) (b + k) (p.map φ) ↔ _
  simp only [IsLayeredWalk, Walk.darts_map, List.forall_mem_map, List.pairwise_map, hd,
    (splice_layerOf_shift hL k v _).1, (splice_layerOf_shift hL k v _).2,
    add_le_add_iff_right, add_lt_add_iff_right]

/-- Translated edge membership is equivalent to membership in the original walk. -/
theorem splice_edge_mem_shift {u w : Vertex 1} (a : Vertex 1)
    (p : (latticeGraph 1).Walk u w) (x : Edge 1) :
    edgeShift a x ∈ walkEdgeSet (p.map (latticeShift a).toHom) ↔ x ∈ walkEdgeSet p := by
  change (edgeShift a x).val ∈ (p.map (latticeShift a).toHom).edges ↔ x.val ∈ p.edges
  rw [Walk.edges_map]
  constructor
  · intro hm
    obtain ⟨y, hy, he⟩ := List.mem_map.mp hm
    have hj : y ∈ (latticeGraph 1).edgeSet := p.edges_subset_edgeSet hy
    have ht : edgeShift a ⟨y, hj⟩ = edgeShift a x := Subtype.ext he
    exact (congrArg Subtype.val ((edgeShift a).injective ht)) ▸ hy
  · intro hx
    exact List.mem_map_of_mem hx

/-- Mapping an arbitrary walk along the site alignment preserves the kernel correction. -/
theorem splice_kernelCost_map_shift (μ : PtNorm 1) (t : ℝ) (a : Vertex 1) (ω : Config 1)
    {u v : Vertex 1} (p : (latticeGraph 1).Walk u v) :
    kernelCost μ t ω (p.map (latticeShift a).toHom) =
      kernelCost μ t (translate a ω) p := by
  have he : (latticeShift a).toHom v - (latticeShift a).toHom u = v - u := add_sub_add_right_eq_sub
    v u a
  unfold kernelCost
  rw [walkCost_map_latticeShift, he]

/-- Pullbacks by the forward and backward site alignments cancel. -/
theorem splice_translate_symm_comp (a : Vertex 1) (ω : Config 1) :
    translate a (translate (-a) ω) = ω := by
  rw [translate_translate, add_neg_cancel, translate_zero]

end FPPCurvature
