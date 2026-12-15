/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks
import Mathlib.Tactic.Linarith

/-! A layered walk can backtrack within one layer, so chronological order controls time up to
one layer width. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

/-- Two ordered vertex positions cannot backtrack by more than one layer. This separates
central marks from the first and fourth row endpoints once their crossing is forced. -/
theorem hit_layered_time_backtrack {L : ℕ} (hL : 1 ≤ L) {i j : ℤ} {u v : Vertex 1}
    (p : (latticeGraph 1).Walk u v) (hp : IsLayeredWalk L i j p)
    (hpos : 0 < p.length) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ p.length)
    (O : Vertex 1) {r : ℝ} (hr : 0 < r) :
    scaledU O r (p.getVert a) ≤ scaledU O r (p.getVert b) + (L : ℝ) / r := by
  let k := min a (p.length - 1)
  let l := min b (p.length - 1)
  have hk : k < p.darts.length := by
    rw [Walk.length_darts]
    exact (min_le_right ..).trans_lt (by omega)
  have hl : l < p.darts.length := by
    rw [Walk.length_darts]
    exact (min_le_right ..).trans_lt (by omega)
  let ek : Edge 1 := ⟨(getElem p.darts k hk).edge, (getElem p.darts k hk).edge_mem⟩
  let el : Edge 1 := ⟨(getElem p.darts l hl).edge, (getElem p.darts l hl).edge_mem⟩
  have haK : a = k ∨ a = k + 1 := by dsimp [k]; omega
  have hbL : b = l ∨ b = l + 1 := by dsimp [l]; omega
  have hak : p.getVert a ∈ (ek : Sym2 (Vertex 1)) := by
    change p.getVert a ∈ (getElem p.darts k hk).edge
    rw [Walk.darts_getElem_eq_getVert]
    exact Sym2.mem_iff.mpr (haK.elim (fun h => Or.inl (congrArg p.getVert h))
      (fun h => Or.inr (congrArg p.getVert h)))
  have hbl : p.getVert b ∈ (el : Sym2 (Vertex 1)) := by
    change p.getVert b ∈ (getElem p.darts l hl).edge
    rw [Walk.darts_getElem_eq_getVert]
    exact Sym2.mem_iff.mpr (hbL.elim (fun h => Or.inl (congrArg p.getVert h))
      (fun h => Or.inr (congrArg p.getVert h)))
  have hkl : k ≤ l := min_le_min_right _ hab
  have hlayer : layerOf L ek ≤ layerOf L el := by
    rcases hkl.eq_or_lt with he | he
    · simp only [ek, el, he]
      exact le_rfl
    · exact List.pairwise_iff_getElem.mp (List.pairwise_map.mp hp.2) _ _ hk hl he
  have hek : InLayer L (layerOf L ek) ek := ⟨(hp.1 _ (List.getElem_mem hk)).1, rfl⟩
  have hel : InLayer L (layerOf L el) el := ⟨(hp.1 _ (List.getElem_mem hl)).1, rfl⟩
  have hUpper := ((inLayer_iff_mem_stripEdgeSet hL _ ek).mp hek).1 _ hak |>.2
  have hLower := ((inLayer_iff_mem_stripEdgeSet hL _ el).mp hel).1 _ hbl |>.1
  have hc : (p.getVert a).1 ≤ (p.getVert b).1 + L := by
    have hmul := mul_le_mul_of_nonneg_right hlayer (Int.natCast_nonneg L)
    rw [add_mul, one_mul] at hUpper
    omega
  have hc' : ((p.getVert a).1 : ℝ) ≤ ((p.getVert b).1 : ℝ) + L := by exact_mod_cast hc
  simp only [scaledU, Int.cast_sub, ← add_div]
  exact (div_le_div_iff_of_pos_right hr).mpr (by linarith only [hc'])

end FPPCurvature
