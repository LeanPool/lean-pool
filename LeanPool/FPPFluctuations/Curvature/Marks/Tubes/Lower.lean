/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Marks.Tubes.Setup
public import LeanPool.FPPFluctuations.Curvature.Marks.Tubes.Walks
import LeanPool.FPPFluctuations.Curvature.Marks.Tubes.Connections
import LeanPool.FPPFluctuations.Curvature.Marks.Tubes.Geometry
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Lower bounds for the unchanged portions and the first-to-last visit in the current box. -/

public section

namespace FPPCurvature.TubeSetup

open CurvatureVariance FPPLattice SimpleGraph

variable {T : TubeSetup}

theorem tubes_old_segment_lower (h : T.Fits)
    (hold : ChannelOldTests T.μ T.t T.L T.i₀ T.ℓ T.y₀ T.K T.D T.c₁ T.PK T.w T.R T.Qs T.Qm T.W T.ω)
    (h₁ : 0 ≤ T.c₁) (hPK : 0 ≤ T.PK)
    (hQm : ∀ m : ℕ, 1 ≤ m → m ≤ T.K → 0 ≤ T.Qm m ∧ T.Qm m ≤ Real.sqrt m * T.Qs)
    {s : ℕ → Fin 2} {n a b : ℕ} (hab : a ≤ b) (hb : b ≤ T.K)
    {u v : Vertex 1} (π : (latticeGraph 1).Walk u v)
    (hπ : IsLayeredWalk T.L (T.cut a) (T.cut b) π)
    (hu : T.cut 0 * T.L ≤ u.1 ∧ u.1 ≤ T.cut T.K * T.L) (hut : T.inTube u)
    (hold' : ∀ d ∈ π.darts, ∀ k < n, tubesDartEdge d ∉ T.boxEdges k) :
    -(Real.sqrt (b - a : ℕ) * (T.PK * T.Qs)) ≤ T.cost (T.field s n) π := by
  have he := tubes_cost_eq_of_darts T.μ T.t π (fun d hd => tubes_field_off_boxes s (hold' d hd))
  change T.cost (T.field s n) π = T.cost T.ω π at he
  rw [he]
  by_cases hab' : a = b
  · subst b
    rw [tubes_empty_band_cost T _ hπ, Nat.sub_self, Nat.cast_zero, Real.sqrt_zero, zero_mul,
      neg_zero]
  let m := b - a
  have hm : 1 ≤ m := by omega
  have hsum : a + m = b := by omega
  have hπ' : IsLayeredWalk T.L (T.cut a) (T.cut (a + m)) π := hsum.symm ▸ hπ
  have hu' := tubes_tube_offset_bound h.δ_le h.width_pos (h.curve_bound _ (tubes_globalTime_mem h
    hu.1 hu.2)) hut
  have hcost := hold.2 m a hm (hsum.symm ▸ hb) u v π hπ' (Or.inl hu')
  obtain ⟨hq, hq'⟩ := hQm m hm (by omega)
  have hc : 0 ≤ T.c₁ * |lineOffset T.t 0 (v - u)| / T.Qm m :=
    div_nonneg (mul_nonneg h₁ (abs_nonneg _)) hq
  have hcmp := mul_le_mul_of_nonneg_left hq' hPK
  change _ ≤ T.cost T.ω π at hcost
  change -(Real.sqrt (m : ℝ) * (T.PK * T.Qs)) ≤ _
  nlinarith only [hcost, hc, hcmp]

private theorem tubes_board_bounds (h : T.Fits) {a b : ℕ} (hb : b ≤ T.K)
    {u v : Vertex 1} (hu : T.cut a * T.L ≤ u.1 ∧ u.1 ≤ T.cut b * T.L)
    {π : (latticeGraph 1).Walk u v} (hπ : IsLayeredWalk T.L (T.cut a) (T.cut b) π)
    {z : Vertex 1} (hz : z ∈ π.support) :
    T.cut 0 * T.L ≤ z.1 ∧ z.1 ≤ T.cut T.K * T.L := by
  have hL : 0 ≤ (T.L : ℤ) := Int.natCast_nonneg _
  obtain ⟨hl, hh⟩ := tubes_walk_support_cols h.layer_pos hu hπ hz
  exact ⟨(mul_le_mul_of_nonneg_right (T.tubes_cut_mono (Nat.zero_le a)) hL).trans hl,
    hh.trans (mul_le_mul_of_nonneg_right (T.tubes_cut_mono hb) hL)⟩

private theorem tubes_only_own_box (h : T.Fits) {j k : ℕ} (hkj : k ≠ j) {e : Edge 1}
    (he : T.cut j ≤ layerOf T.L e ∧ layerOf T.L e < T.cut (j + 1)) :
    e ∉ T.boxEdges k := by
  intro hk
  have hl := tubes_box_layer h hk
  rcases lt_or_gt_of_ne hkj with hlt | hgt
  · exact (not_lt_of_ge ((T.tubes_cut_mono hlt).trans he.1)) hl.2
  · exact (not_lt_of_ge ((T.tubes_cut_mono hgt).trans hl.1)) he.2

theorem tubes_current_lower (h : T.Fits) {j : ℕ} (hj : j < T.K) (s : ℕ → Fin 2)
    (hs : ChannelSuccess T.μ T.t T.L T.i₀ T.ℓ T.y₀ T.K T.D T.c₁ T.PK T.w T.R
      T.Qs T.W T.H₁ T.B₁ T.B₂ T.Qm T.ω T.fresh)
    (h₁ : 0 ≤ T.c₁) (hPK : 0 ≤ T.PK) (hQs : 0 ≤ T.Qs) (hB : 0 ≤ T.charge (s j))
    (hQm : ∀ m : ℕ, 1 ≤ m → m ≤ T.K → 0 ≤ T.Qm m ∧ T.Qm m ≤ Real.sqrt m * T.Qs)
    {u v : Vertex 1} (π : (latticeGraph 1).Walk u v)
    (hπ : IsLayeredWalk T.L (T.cut j) (T.cut (j + 1)) π)
    (hu : T.cut j * T.L ≤ u.1 ∧ u.1 ≤ T.cut (j + 1) * T.L)
    (ht : ∀ z ∈ π.support, T.inTube z) :
    -T.charge (s j) * T.Qs - 2 * (T.PK * T.Qs) ≤ T.cost (T.field s (j + 1)) π := by
  have hb : j + 1 ≤ T.K := hj
  have hk : ∀ z ∈ π.support, T.cut 0 * T.L ≤ z.1 ∧ z.1 ≤ T.cut T.K * T.L :=
    fun z hz => tubes_board_bounds h hb hu hπ hz
  have hlow {u' v' : Vertex 1} (p : (latticeGraph 1).Walk u' v') (hp : p.darts.Sublist π.darts)
      (hsup : u' ∈ π.support) (hnot : ∀ d ∈ p.darts, tubesDartEdge d ∉ T.boxEdges j) :
      -(T.PK * T.Qs) ≤ T.cost (T.field s (j + 1)) p := by
    have hpp := tubes_layered_sublist hπ hp
    have hc := tubes_old_segment_lower h hs.1 h₁ hPK hQm (Nat.le_succ j) hb p hpp (hk _ hsup)
      (ht _ hsup) (s := s) (n := j + 1) (fun d hd k _ =>
        if hek : k = j then hek ▸ hnot d hd else tubes_only_own_box h hek (hpp.1 d hd).2)
    simpa only [show j + 1 - j = 1 by omega, Nat.cast_one, Real.sqrt_one, one_mul] using hc
  by_cases hbox : ∃ d ∈ π.darts, tubesDartEdge d ∈ T.boxEdges j
  · obtain ⟨x, y, hxy, a, q, heq, hd, ha⟩ := tubes_split_first π
      (fun d => tubesDartEdge d ∈ T.boxEdges j) hbox
    let tail := q.cons hxy
    have htail : ∃ d ∈ tail.darts, tubesDartEdge d ∈ T.boxEdges j :=
      ⟨⟨(x, y), hxy⟩, List.mem_cons_self, hd⟩
    obtain ⟨z, w, hzw, mid, b, heq', hd', hb'⟩ := tubes_split_last tail
      (fun d => tubesDartEdge d ∈ T.boxEdges j) htail
    let mid' := mid.append ((Walk.nil : (latticeGraph 1).Walk w w).cons hzw)
    have hfull : π = (a.append mid').append b := by
      rw [heq, show q.cons hxy = tail from rfl, heq']
      change a.append (mid.append (b.cons hzw)) = (a.append (mid.append (Walk.nil.cons
        hzw))).append b
      simp only [← Walk.append_assoc, Walk.cons_nil_append]
    have hsubA : a.darts.Sublist π.darts := by
      rw [heq, Walk.darts_append]
      exact List.sublist_append_left _ _
    have hsubM : mid'.darts.Sublist π.darts := by
      have heqD := Walk.darts_append a mid'
      rw [hfull, Walk.darts_append (a.append mid') b, heqD]
      exact (List.sublist_append_right a.darts mid'.darts).trans (List.sublist_append_left _ _)
    have hsubB : b.darts.Sublist π.darts := by
      rw [hfull, Walk.darts_append]
      exact List.sublist_append_right _ _
    have hw : w ∈ π.support := by
      rw [hfull]
      exact Walk.support_subset_support_append_right _ _ (Walk.start_mem_support _)
    have hca := hlow a hsubA (Walk.start_mem_support _) ha
    have hcb := hlow b hsubB hw hb'
    have hxm : x ∈ T.sites j := hd.2 x (Sym2.mem_mk_left _ _)
    have hwm : w ∈ T.sites j := hd'.2 w (Sym2.mem_mk_right _ _)
    have hm := tubes_layered_sublist hπ hsubM
    have hce := tubes_cost_eq_of_darts T.μ T.t mid' (fun d hd =>
      tubes_field_agrees_single h s (Nat.lt_succ_self j) hs hj (hm.1 d hd).2)
    change T.cost (T.field s (j + 1)) mid' = T.cost (T.fresh (j, T.grid j, s j)) mid' at hce
    have hcm : -T.charge (s j) * T.Qs ≤ T.cost (T.fresh (j, T.grid j, s j)) mid' := by
      rw [neg_mul]
      exact (hs.2 _ (tubes_grid_is_candidate h hj (s j))).2.2.2 x hxm w hwm mid' hm
    rw [hfull, tubes_cost_append, tubes_cost_append, hce]
    linarith only [hca, hcb, hcm]
  · have hc := hlow π (List.Sublist.refl _) (Walk.start_mem_support _) (fun d hd hd' => hbox ⟨d,
    hd, hd'⟩)
    linarith only [hc, mul_nonneg hB hQs, mul_nonneg hPK hQs]

end FPPCurvature.TubeSetup
