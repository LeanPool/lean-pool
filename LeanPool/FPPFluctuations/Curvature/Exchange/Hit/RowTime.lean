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

/-! The row time bounds also hold at the two outer endpoints of the incident visiting darts. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

/-- All vertices of a nonempty layered walk lie between its two layer faces. -/
theorem hit_layered_col_bounds {L : ℕ} (hL : 1 ≤ L) {i j : ℤ} {u v : Vertex 1}
    (p : (latticeGraph 1).Walk u v) (hp : IsLayeredWalk L i j p) (hpos : 0 < p.length)
    {x : Vertex 1} (hx : x ∈ p.support) :
    i * L ≤ x.1 ∧ x.1 ≤ j * L := by
  obtain ⟨n, rfl, hn⟩ := Walk.mem_support_iff_exists_getVert.mp hx
  have hedge (k : ℕ) (hk : k < p.length) (x : Vertex 1)
      (hx : x = p.getVert k ∨ x = p.getVert (k + 1)) : i * L ≤ x.1 ∧ x.1 ≤ j * L := by
    have hk' : k < p.darts.length := by simpa only [Walk.length_darts] using hk
    let dart := getElem p.darts k hk'
    let e : Edge 1 := ⟨dart.edge, dart.edge_mem⟩
    obtain ⟨hel, hlo, hhi⟩ := hp.1 dart (List.getElem_mem hk')
    change i ≤ layerOf L e at hlo
    change layerOf L e < j at hhi
    have he : x ∈ (e : Sym2 (Vertex 1)) := by
      change x ∈ dart.edge
      change x ∈ (getElem p.darts k hk').edge
      rw [Walk.darts_getElem_eq_getVert]
      exact Sym2.mem_iff.mpr hx
    obtain ⟨hleft, hright⟩ :=
      ((inLayer_iff_mem_stripEdgeSet hL (layerOf L e) e).mp ⟨hel, rfl⟩).1 x he
    exact ⟨(mul_le_mul_of_nonneg_right hlo (Int.natCast_nonneg L)).trans hleft,
      hright.trans (mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg L))⟩
  by_cases hn' : n < p.length
  · exact hedge n hn' _ (Or.inl rfl)
  · have heq : n - 1 + 1 = n := by omega
    exact hedge (n - 1) (by omega) _ (Or.inr (congrArg p.getVert heq.symm))

/-- The layer faces of a row segment give its local time interval at every indexed vertex,
including both end steps. -/
theorem hit_row_time_interval (μ : PtNorm 1) (t r α : ℝ) (hr : 0 < r)
    {L : ℕ} (hL : 1 ≤ L) {i y : ℤ} {ℓ : ℕ} (hspan : (ℓ : ℝ) * L = α * r)
    {S H ε : ℝ} {f : ℝ → ℝ} {b : ℝ} {box : Set (Vertex 1)} {ω : Config 1}
    {u v : Vertex 1} {p : (latticeGraph 1).Walk u v} {a z : ℕ}
    (hseg : RowSegment μ t r α L i ℓ y S H ε f b box ω p a z)
    (n : ℕ) (han : a ≤ n) (hnz : n ≤ z) :
    0 ≤ channelTime L r i (p.getVert n) ∧ channelTime L r i (p.getVert n) ≤ α := by
  obtain ⟨haz, hz, hlay, _⟩ := hseg
  let q := (p.drop a).take (z - a)
  have hpos : 0 < q.length := by
    rw [← Walk.length_darts]
    simp only [q, Walk.darts_take, Walk.darts_drop, List.length_take, List.length_drop,
      Walk.length_darts]
    omega
  have hx : p.getVert n ∈ q.support := by
    have hm := q.getVert_mem_support (n - a)
    simpa only [q, Walk.take_getVert, Walk.drop_getVert,
      min_eq_right (Nat.sub_le_sub_right hnz a), Nat.add_sub_of_le han] using hm
  obtain ⟨hlo, hhi⟩ := hit_layered_col_bounds hL q hlay hpos hx
  have hlo' : (i : ℝ) * L ≤ ((p.getVert n).1 : ℝ) := by exact_mod_cast hlo
  have hhi' : ((p.getVert n).1 : ℝ) ≤ ((i : ℝ) + ℓ) * L := by exact_mod_cast hhi
  simp only [channelTime, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
  exact ⟨div_nonneg (sub_nonneg.mpr hlo') hr.le,
    (div_le_iff₀ hr).mpr (by linarith only [hhi', hspan])⟩

end FPPCurvature
