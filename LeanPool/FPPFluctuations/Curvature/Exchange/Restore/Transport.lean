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
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Translating the two retained portions from the assignment to the original sample (pl:4850). -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph CurvatureVariance.Infra.FPP
open CurvatureVariance.Infra.Percolation (latticeShift)

/-- Translation shifts the cut index and the height of a cut site. -/
theorem restore_shift_cutSite (L : ℕ) (i k y v : ℤ) :
    latticeShift (vtx (k * L) v) (cutSite L i y) = cutSite L (i + k) (y + v) := by
  apply Prod.ext
  · change i * (L : ℤ) + k * L = (i + k) * L
    rw [add_mul]
  · rfl

/-- Translate a walk by an integral number of layers and an integral height. -/
@[expose] def restoreShiftWalk {L : ℕ} {a b y w : ℤ} (k v : ℤ)
    (p : (latticeGraph 1).Walk (cutSite L a y) (cutSite L b w)) :
    (latticeGraph 1).Walk (cutSite L (a + k) (y + v)) (cutSite L (b + k) (w + v)) :=
  (p.map (latticeShift (vtx (k * L) v)).toHom).copy
    (restore_shift_cutSite L a k y v) (restore_shift_cutSite L b k w v)

private theorem restore_shift_dart_layer {L : ℕ} (hL : 1 ≤ L) (k v : ℤ)
    (d : (latticeGraph 1).Dart) :
    let d' := (latticeShift (vtx (k * L) v)).toHom.mapDart d
    layerOf L ⟨d'.edge, d'.edge_mem⟩ = layerOf L ⟨d.edge, d.edge_mem⟩ + k ∧
      (IsJoiningVertical L ⟨d'.edge, d'.edge_mem⟩ ↔ IsJoiningVertical L ⟨d.edge, d.edge_mem⟩) := by
  have hn : (L : ℤ) ≠ 0 := by omega
  have hm : min (d.fst.1 + k * L) (d.snd.1 + k * L) = min d.fst.1 d.snd.1 + k * L := by
    omega
  change min (d.fst.1 + k * L) (d.snd.1 + k * L) / (L : ℤ) =
      min d.fst.1 d.snd.1 / (L : ℤ) + k ∧
    ((d.fst.1 + k * L = d.snd.1 + k * L ∧ (L : ℤ) ∣ min (d.fst.1 + k * L) (d.snd.1 + k * L)) ↔
      (d.fst.1 = d.snd.1 ∧ (L : ℤ) ∣ min d.fst.1 d.snd.1))
  have hdvd : (L : ℤ) ∣ k * L := dvd_mul_left _ _
  constructor
  · rw [hm, Int.add_mul_ediv_right _ _ hn]
  · rw [hm, dvd_add_left hdvd, add_right_cancel_iff]

/-- The translational identification carries every layer with it. -/
theorem restore_shiftWalk_layered {L : ℕ} (hL : 1 ≤ L) {a b y w : ℤ} (k v : ℤ)
    (p : (latticeGraph 1).Walk (cutSite L a y) (cutSite L b w)) :
    IsLayeredWalk L (a + k) (b + k) (restoreShiftWalk k v p) ↔ IsLayeredWalk L a b p := by
  simp only [restoreShiftWalk, IsLayeredWalk, Walk.darts_copy, Walk.darts_map, List.forall_mem_map,
    List.pairwise_map, (restore_shift_dart_layer hL k v _).1, (restore_shift_dart_layer hL k v _).2,
    add_le_add_iff_right, add_lt_add_iff_right]

/-- Every edge of the translated walk is exactly the image of an edge of the source walk. -/
theorem restore_mem_shiftWalk {L : ℕ} {a b y w : ℤ} (k v : ℤ)
    (p : (latticeGraph 1).Walk (cutSite L a y) (cutSite L b w)) (x : Edge 1) :
    edgeShift (vtx (k * L) v) x ∈ walkEdgeSet (restoreShiftWalk k v p) ↔ x ∈ walkEdgeSet p := by
  change (edgeShift (vtx (k * L) v) x).val ∈ (restoreShiftWalk k v p).edges ↔ x.val ∈ p.edges
  simp only [restoreShiftWalk, Walk.edges_copy, Walk.edges_map, List.mem_map]
  constructor
  · rintro ⟨z, hz, he⟩
    have hz' : z ∈ (latticeGraph 1).edgeSet := Walk.edges_subset_edgeSet p hz
    have he' : edgeShift (vtx (k * L) v) (⟨z, hz'⟩ : Edge 1) =
        edgeShift (vtx (k * L) v) x := Subtype.ext he
    exact (congrArg Subtype.val ((edgeShift (vtx (k * L) v)).injective he')) ▸ hz
  · exact fun h => ⟨x.val, h, rfl⟩

/-- The edge membership test for the bands depends only on the relative layer. -/
theorem restore_inBands_shift {L d : ℕ} (hL : 1 ≤ L) (r : ℝ) (o o' : Site) (x : Edge 1) :
    InBands L r o' (edgeShift (siteShift L d o o') x) ↔ InBands L r o x := by
  obtain ⟨x, hx⟩ := x
  induction x using Sym2.ind with
  | mk u v =>
    let dart : (latticeGraph 1).Dart := ⟨(u, v), by simpa only [SimpleGraph.mem_edgeSet] using hx⟩
    let k : ℤ := (o'.1 : ℤ) - o.1
    let w : ℤ := (o'.2 - o.2) * d
    have h := restore_shift_dart_layer hL k w dart
    change layerOf L (edgeShift (siteShift L d o o') ⟨s(u, v), hx⟩) =
        layerOf L ⟨s(u, v), hx⟩ + k ∧
      (IsJoiningVertical L (edgeShift (siteShift L d o o') ⟨s(u, v), hx⟩) ↔
        IsJoiningVertical L ⟨s(u, v), hx⟩) at h
    have hcut (q : ℝ) : scaledCut L r o' q = scaledCut L r o q + k := by
      unfold scaledCut k
      omega
    simp only [InBands, h.1, h.2, hcut, add_le_add_iff_right, add_lt_add_iff_right]

/-- Both scaled coordinates are invariant under the translational identification. -/
theorem restore_scaled_coords_shift (μ : PtNorm 1) (t r : ℝ) (L d : ℕ) (o o' : Site)
    (x : Vertex 1) :
    scaledU (siteVertex L d o') r (x + siteShift L d o o') = scaledU (siteVertex L d o) r x ∧
    scaledY μ t (siteVertex L d o') r (x + siteShift L d o o') =
      scaledY μ t (siteVertex L d o) r x := by
  have h : x + siteShift L d o o' - siteVertex L d o' = x - siteVertex L d o := by
    apply Prod.ext
    · simp only [Prod.fst_add, Prod.fst_sub, siteShift, siteVertex, cutSite, vtx, sub_mul]
      ring
    · funext i
      have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
      subst i
      simp only [Prod.snd_add, Prod.snd_sub, Pi.add_apply, Pi.sub_apply, siteShift, siteVertex,
        cutSite, vtx, sub_mul]
      ring
  exact ⟨congrArg (fun v : Vertex 1 => (v.1 : ℝ) / r) h,
    congrArg (fun v : Vertex 1 => lineOffset t 0 v / scaleW μ r t) h⟩

/-- The cost of the translated walk uses exactly the pullback of its new edge weights. -/
theorem restore_kernelCost_shiftWalk {μ : PtNorm 1} {t : ℝ} {L : ℕ} {a b y w : ℤ} (k v : ℤ)
    (ω : Config 1) (p : (latticeGraph 1).Walk (cutSite L a y) (cutSite L b w)) :
    kernelCost μ t ω (restoreShiftWalk k v p) = kernelCost μ t (translate (vtx (k * L) v) ω) p := by
  have hdisp : cutSite L (b + k) (w + v) - cutSite L (a + k) (y + v) =
      cutSite L b w - cutSite L a y := by
    apply Prod.ext
    · simp only [cutSite, vtx, Prod.fst_sub, ← sub_mul, add_sub_add_right_eq_sub]
    · funext j
      simp only [cutSite, vtx, Prod.snd_sub, Pi.sub_apply, add_sub_add_right_eq_sub]
  unfold kernelCost
  rw [hdisp]
  congr 2
  rw [← walkCost_map_latticeShift]
  simp only [restoreShiftWalk, walkCost, Walk.darts_copy]

end FPPCurvature
