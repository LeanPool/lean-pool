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
import Mathlib.Tactic.Linarith

/-! Translating cut-to-cut connectors and reading the corresponding coordinates of an assignment. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph CurvatureVariance.Infra.FPP
open CurvatureVariance.Infra.Percolation (latticeShift)

/-- Translating a cut site shifts its cut and its height independently. -/
theorem upper_shift_cutSite (L : ℕ) (i k y v : ℤ) :
    latticeShift (vtx (k * L) v) (cutSite L i y) = cutSite L (i + k) (y + v) := by
  apply Prod.ext
  · change i * (L : ℤ) + k * L = (i + k) * L
    rw [add_mul]
  · rfl

/-- Translate a walk by an integer number of layers and an integer height. -/
@[expose] def upperShiftWalk {L : ℕ} {a b y w : ℤ} (k v : ℤ)
    (p : (latticeGraph 1).Walk (cutSite L a y) (cutSite L b w)) :
    (latticeGraph 1).Walk (cutSite L (a + k) (y + v)) (cutSite L (b + k) (w + v)) :=
  (p.map (latticeShift (vtx (k * L) v)).toHom).copy
    (upper_shift_cutSite L a k y v) (upper_shift_cutSite L b k w v)

private theorem upper_shift_dart_layer {L : ℕ} (hL : 1 ≤ L) (k v : ℤ)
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

/-- Layer bands translate with the walk. -/
theorem upper_shiftWalk_layered {L : ℕ} (hL : 1 ≤ L) {a b y w : ℤ} (k v : ℤ)
    (p : (latticeGraph 1).Walk (cutSite L a y) (cutSite L b w)) :
    IsLayeredWalk L (a + k) (b + k) (upperShiftWalk k v p) ↔ IsLayeredWalk L a b p := by
  simp only [upperShiftWalk, IsLayeredWalk, Walk.darts_copy, Walk.darts_map, List.forall_mem_map,
    List.pairwise_map, (upper_shift_dart_layer hL k v _).1, (upper_shift_dart_layer hL k v _).2,
    add_le_add_iff_right, add_lt_add_iff_right]

/-- Changing fields preserves the connector cost if the fields agree on its darts. -/
theorem upper_kernelCost_congr {μ : PtNorm 1} {t : ℝ} {ω ω' : Config 1}
    {x y : Vertex 1} (p : (latticeGraph 1).Walk x y)
    (heq : ∀ d ∈ p.darts, ω ⟨d.edge, d.edge_mem⟩ = ω' ⟨d.edge, d.edge_mem⟩) :
    kernelCost μ t ω p = kernelCost μ t ω' p := by
  unfold kernelCost
  congr 2
  apply walkCost_congr
  intro e he
  rw [Walk.edges_eq_map_darts] at he
  obtain ⟨d, hd, he⟩ := List.mem_map.mp he
  have h : (⟨d.edge, d.edge_mem⟩ : Edge 1) = e := Subtype.ext he
  exact h ▸ heq d hd

/-- Decreasing the weights on the traversed darts can only decrease the kernel cost. -/
theorem upper_kernelCost_le_on_darts {μ : PtNorm 1} {t : ℝ} {ω ω' : Config 1}
    {x y : Vertex 1} (p : (latticeGraph 1).Walk x y)
    (hle : ∀ d ∈ p.darts, ω ⟨d.edge, d.edge_mem⟩ ≤ ω' ⟨d.edge, d.edge_mem⟩) :
    kernelCost μ t ω p ≤ kernelCost μ t ω' p := by
  unfold kernelCost
  apply sub_le_sub_right
  exact_mod_cast List.sum_le_sum (l := p.darts) hle

/-- The kernel price depends on the displacement, which is invariant under translation. -/
theorem upper_kernelCost_shiftWalk {μ : PtNorm 1} {t : ℝ} {L : ℕ} {a b y w : ℤ} (k v : ℤ)
    (ω : Config 1) (p : (latticeGraph 1).Walk (cutSite L a y) (cutSite L b w)) :
    kernelCost μ t ω (upperShiftWalk k v p) = kernelCost μ t (translate (vtx (k * L) v) ω) p := by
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
  simp only [upperShiftWalk, walkCost, Walk.darts_copy]

end FPPCurvature
