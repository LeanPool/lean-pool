/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Sites
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Fields
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.Geodesics.Basic

/-! Integer translations of interior walks preserve layer order and translate the cut heights. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph CurvatureVariance.Infra.FPP
open CurvatureVariance.Infra.Percolation (latticeShift)

theorem equal_shift_cutSite (L : ℕ) (k s i y : ℤ) :
    latticeShift (vtx (k * L) s) (cutSite L i y) = cutSite L (i + k) (y + s) := by
  apply Prod.ext
  · change i * (L : ℤ) + k * L = (i + k) * L
    rw [add_mul]
  · rfl

/-- Translation with both endpoints written in the shifted cut coordinates. -/
@[expose] def equalTranslateWalk (L : ℕ) (k s i j y w : ℤ)
    (p : (latticeGraph 1).Walk (cutSite L i y) (cutSite L j w)) :
    (latticeGraph 1).Walk (cutSite L (i + k) (y + s)) (cutSite L (j + k) (w + s)) :=
  (p.map (latticeShift (vtx (k * L) s)).toHom).copy
    (equal_shift_cutSite L k s i y) (equal_shift_cutSite L k s j w)

private theorem equal_layer_shift {L : ℕ} (hL : 1 ≤ L) (k s : ℤ) (d : (latticeGraph 1).Dart) :
    let d' := (latticeShift (vtx (k * L) s)).toHom.mapDart d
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

theorem equal_translateWalk_layered {L : ℕ} (hL : 1 ≤ L) (k s : ℤ) {i j y w : ℤ}
    (p : (latticeGraph 1).Walk (cutSite L i y) (cutSite L j w)) :
    IsLayeredWalk L (i + k) (j + k) (equalTranslateWalk L k s i j y w p) ↔
      IsLayeredWalk L i j p := by
  simp only [equalTranslateWalk, IsLayeredWalk, Walk.darts_copy, Walk.darts_map,
    List.forall_mem_map,
    List.pairwise_map, (equal_layer_shift hL k s _).1, (equal_layer_shift hL k s _).2,
    add_le_add_iff_right, add_lt_add_iff_right]

theorem equal_translateWalk_cutHeight {L : ℕ} (hL : 1 ≤ L) (k s c : ℤ) {i j y w : ℤ}
    (p : (latticeGraph 1).Walk (cutSite L i y) (cutSite L j w)) :
    walkCutHeight L (c + k) (equalTranslateWalk L k s i j y w p) = walkCutHeight L c p + s := by
  let f (d : (latticeGraph 1).Dart) := decide ((c + k) ≤ layerOf L ⟨d.edge, d.edge_mem⟩)
  let g (d : (latticeGraph 1).Dart) := decide (c ≤ layerOf L ⟨d.edge, d.edge_mem⟩)
  let hom := (latticeShift (vtx (k * L) s)).toHom
  have hh (D : List (latticeGraph 1).Dart) : (D.map hom.mapDart).findIdx f = D.findIdx g := by
    induction D with
    | nil => rfl
    | cons d D ih =>
      have he : f (hom.mapDart d) = g d := by
        dsimp only [f, g, hom]
        simp only [(equal_layer_shift hL k s d).1, add_le_add_iff_right]
      simp only [List.map_cons, List.findIdx_cons, he, ih]
  change ((equalTranslateWalk L k s i j y w p).getVert
    ((equalTranslateWalk L k s i j y w p).darts.findIdx f)).2 0 =
      (p.getVert (p.darts.findIdx g)).2 0 + s
  rw [equalTranslateWalk, Walk.darts_copy, Walk.darts_map, hh, Walk.getVert_copy, Walk.getVert_map]
  rfl

theorem equal_translateWalk_walkCost (L : ℕ) (k s : ℤ) {i j y w : ℤ}
    (p : (latticeGraph 1).Walk (cutSite L i y) (cutSite L j w)) {ω ω' : Config 1}
    (h : ∀ e : Edge 1, e.val ∈ p.edges → ω' (edgeShift (vtx (k * L) s) e) = ω e) :
    walkCost ω' (equalTranslateWalk L k s i j y w p) = walkCost ω p := by
  rw [equalTranslateWalk, CurvatureVariance.Infra.Geodesics.walkCost_copy,
    walkCost_map_latticeShift]
  exact walkCost_congr _ p h

theorem equal_translateWalk_kernelCost (μ : PtNorm 1) (t : ℝ) (L : ℕ) (k s : ℤ) {i j y w : ℤ}
    (p : (latticeGraph 1).Walk (cutSite L i y) (cutSite L j w)) {ω ω' : Config 1}
    (h : ∀ e : Edge 1, e.val ∈ p.edges → ω' (edgeShift (vtx (k * L) s) e) = ω e) :
    kernelCost μ t ω' (equalTranslateWalk L k s i j y w p) = kernelCost μ t ω p := by
  rw [kernelCost, kernelCost, equal_translateWalk_walkCost L k s p h,
    ← equal_shift_cutSite, ← equal_shift_cutSite]
  change _ - kernelPrice μ t ((cutSite L j w + _) - (cutSite L i y + _)) = _
  rw [add_sub_add_right_eq_sub]

theorem equal_edgeShift_inverse (a : Vertex 1) (e : Edge 1) :
    edgeShift (-a) (edgeShift a e) = e := by
  apply Subtype.ext
  change Sym2.map (· + -a) (Sym2.map (· + a) e.val) = e.val
  simp only [Sym2.map_map, Function.comp_def, add_assoc, add_neg_cancel, add_zero, Sym2.map_id',
    id_eq]

end FPPCurvature
