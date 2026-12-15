/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks

/-! A marked vertex has a layer copy compatible with each retained side of the walk. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

/-- At a marked position, use the layer of the following dart or the last dart at the endpoint.
Taking or dropping at the mark then respects that same layer copy. -/
theorem hit_layer_at_walk_index {L : ℕ} (hL : 1 ≤ L) {i j : ℤ} {u v : Vertex 1}
    (p : (latticeGraph 1).Walk u v) (hp : IsLayeredWalk L i j p)
    (hpos : 0 < p.length) (n : ℕ) (hn : n ≤ p.length) :
    ∃ c : ℤ, i ≤ c ∧ c + 1 ≤ j ∧
      c * L ≤ (p.getVert n).1 ∧ (p.getVert n).1 ≤ (c + 1) * L ∧
      IsLayeredWalk L i (c + 1) (p.take n) ∧ IsLayeredWalk L c j (p.drop n) := by
  let k := min n (p.length - 1)
  have hk : k < p.darts.length := by
    rw [Walk.length_darts]
    exact (min_le_right ..).trans_lt (by omega)
  let d := getElem p.darts k hk
  let e : Edge 1 := ⟨d.edge, d.edge_mem⟩
  let c := layerOf L e
  have hd : d ∈ p.darts := List.getElem_mem hk
  obtain ⟨hjoin, hci, hcj⟩ := hp.1 d hd
  have hci' : i ≤ c := hci
  have hcj' : c < j := hcj
  have hx : p.getVert n ∈ (e : Sym2 (Vertex 1)) := by
    change p.getVert n ∈ (getElem p.darts k hk).edge
    rw [Walk.darts_getElem_eq_getVert]
    apply Sym2.mem_iff.mpr
    have hnK : n = k ∨ n = k + 1 := by dsimp only [k]; omega
    exact hnK.elim (fun h => Or.inl (congrArg p.getVert h)) (fun h => Or.inr (congrArg p.getVert h))
  have hxcol := ((inLayer_iff_mem_stripEdgeSet hL c e).mp ⟨hjoin, rfl⟩).1 _ hx
  have horder := List.pairwise_iff_getElem.mp (List.pairwise_map.mp hp.2)
  have hbound {a b : ℕ} (ha : a < p.darts.length) (hb : b < p.darts.length) (hab : a ≤ b) :
      layerOf L ⟨(getElem p.darts a ha).edge, (getElem p.darts a ha).edge_mem⟩ ≤
      layerOf L ⟨(getElem p.darts b hb).edge, (getElem p.darts b hb).edge_mem⟩ := by
    rcases hab.eq_or_lt with rfl | h
    · exact le_rfl
    · exact horder _ _ ha hb h
  have htake : (p.take n).darts.Sublist p.darts := by
    rw [Walk.darts_take]
    exact List.take_sublist _ _
  have hdrop : (p.drop n).darts.Sublist p.darts := by
    rw [Walk.darts_drop]
    exact List.drop_sublist _ _
  refine ⟨c, hci', by omega, hxcol.1, hxcol.2, ⟨?_, hp.2.sublist (htake.map _)⟩,
    ⟨?_, hp.2.sublist (hdrop.map _)⟩⟩
  · intro dart hadd
    have hbase := hp.1 dart (htake.subset hadd)
    refine ⟨hbase.1, hbase.2.1, ?_⟩
    rw [Walk.darts_take] at hadd
    obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hadd
    have ha' := ha
    simp only [List.length_take] at ha'
    have hidx : a < p.darts.length := by omega
    have hak : a ≤ k := by dsimp [k]; rw [Walk.length_darts] at ha'; omega
    simp only [List.getElem_take]
    exact Int.lt_add_one_iff.mpr (hbound hidx hk hak)
  · intro dart hadd
    have hbase := hp.1 dart (hdrop.subset hadd)
    refine ⟨hbase.1, ?_, hbase.2.2⟩
    rw [Walk.darts_drop] at hadd
    obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hadd
    have ha' := ha
    simp only [List.length_drop] at ha'
    have hidx : n + a < p.darts.length := by omega
    have hka : k ≤ n + a := (min_le_left ..).trans (Nat.le_add_right ..)
    simp only [List.getElem_drop]
    exact hbound hk hidx hka

end FPPCurvature
