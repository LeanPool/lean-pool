/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Marks.Tubes.Setup
import LeanPool.FPPFluctuations.Curvature.Marks.Tubes.Geometry
import LeanPool.FPPFluctuations.Curvature.Marks.Tubes.Walks
import LeanPool.FPPFluctuations.Curvature.Approach.Effect.Cost
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The two original connections, and the step upper bound of v:increment (pl:4512). -/

public section

namespace FPPCurvature.TubeSetup

open CurvatureVariance FPPLattice SimpleGraph

variable {T : TubeSetup}

theorem tubes_cost_nil (T : TubeSetup) (ω : Config 1) (u : Vertex 1) :
    T.cost ω (Walk.nil : (latticeGraph 1).Walk u u) = 0 := by
  simp only [cost, reducedCost, walkCost, Walk.darts_nil, List.map_nil, List.sum_nil,
    NNReal.coe_zero, sub_self, tangentLine, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply,
    Int.cast_zero, mul_zero, add_zero]

theorem tubes_empty_band_cost (T : TubeSetup) (ω : Config 1)
    {u v : Vertex 1} {π : (latticeGraph 1).Walk u v} {i : ℤ}
    (hπ : IsLayeredWalk T.L i i π) : T.cost ω π = 0 := by
  cases π with
  | nil => exact T.tubes_cost_nil ω _
  | cons h q =>
    have hh := hπ.1 ⟨_, h⟩ List.mem_cons_self
    exact (not_lt_of_ge hh.2.1 hh.2.2).elim

theorem tubes_value_le (T : TubeSetup) (s : ℕ → Fin 2) {n : ℕ}
    (π : (latticeGraph 1).Walk (T.anchor 0) (T.anchor n))
    (hπ : IsLayeredWalk T.L (T.cut 0) (T.cut n) π) (ht : ∀ v ∈ π.support, T.inTube v) :
    T.value s n ≤ ((T.cost (T.field s n) π : ℝ) : EReal) := by
  rw [tubes_value_eq]
  exact iInf₂_le π ⟨hπ, ht⟩

theorem tubes_value_zero (h : T.Fits) (s : ℕ → Fin 2) : T.value s 0 = 0 := by
  apply le_antisymm
  · have hin : T.inTube (T.anchor 0) := by
      have ht : channelTime T.L T.r T.i₀ (T.anchor 0) = T.divTime 0 :=
        tubes_anchor_time_eq h.K_pos h.r_pos h.length_eq T.f 0
      have ha := tubes_anchor_offset (μ := T.μ) (t := T.t) (r := T.r) (L := T.L)
        (i₀ := T.i₀) (y₀ := T.y₀) (T.divTime 0) T.f
      change |chanOffset T.t T.L T.i₀ T.y₀ (T.anchor 0) / T.W -
        T.f (channelTime T.L T.r T.i₀ (T.anchor 0))| ≤ _
      rw [ht, div_sub' h.width_pos.ne', mul_comm T.W, abs_div, abs_of_pos h.width_pos,
        div_le_iff₀ h.width_pos]
      have hpr : 0 ≤ (T.D + 1 / 2) * T.w := by
        exact mul_nonneg (by linarith only [h.D_nonneg]) (by linarith only [h.w_ge])
      change |chanOffset T.t T.L T.i₀ T.y₀ (T.anchor 0) - T.f (T.divTime 0) * T.W| ≤ 1 / 2 at ha
      linarith only [ha, h.box_width, h.radius_ge, hpr]
    have hnil := T.tubes_value_le s Walk.nil (by simp [IsLayeredWalk]) (by simpa using hin)
    rw [tubes_cost_nil, EReal.coe_zero] at hnil
    exact hnil
  · rw [tubes_value_eq]
    refine le_iInf₂ fun π hπ => ?_
    rw [tubes_empty_band_cost T _ hπ.1, EReal.coe_zero]

private theorem tubes_connector_in_tube (h : T.Fits) {j : ℕ} (hj : j < T.K) {u v : Vertex 1}
    (hu : T.cut j * T.L ≤ u.1 ∧ u.1 ≤ T.cut (j + 1) * T.L)
    {p : (latticeGraph 1).Walk u v} (hp : IsLayeredWalk T.L (T.cut j) (T.cut (j + 1)) p)
    (ht : ∀ z ∈ p.support, |chanOffset T.t T.L T.i₀ T.y₀ z - (T.grid j : ℝ) * ⌊T.w⌋| ≤ T.PK * T.w) :
    ∀ z ∈ p.support, T.inTube z := by
  intro z hz
  obtain ⟨hl, hh⟩ := tubes_walk_support_cols h.layer_pos hu hp hz
  exact tubes_near_grid_in_tube hj h.α_pos h.D_nonneg h.w_ge h.width_pos h.interval_width
    h.connector_width h.curve_lip
    (tubes_channelTime_mem h.r_pos h.K_pos h.length_eq hl hh) (ht z hz)

theorem tubes_connectors (h : T.Fits) {j : ℕ} (hj : j < T.K)
    (hold : ChannelOldTests T.μ T.t T.L T.i₀ T.ℓ T.y₀ T.K T.D T.c₁ T.PK T.w T.R T.Qs T.Qm T.W T.ω)
    {z : Vertex 1} (hz : z ∈ T.sites j) :
    (∃ p : (latticeGraph 1).Walk (T.anchor j) z, IsLayeredWalk T.L (T.cut j) (T.cut (j + 1)) p ∧
      (∀ v ∈ p.support, T.inTube v) ∧ T.cost T.ω p ≤ T.PK * T.Qs) ∧
    (∃ p : (latticeGraph 1).Walk z (T.anchor (j + 1)), IsLayeredWalk T.L (T.cut j) (T.cut (j + 1))
      p ∧
      (∀ v ∈ p.support, T.inTube v) ∧ T.cost T.ω p ≤ T.PK * T.Qs) := by
  have hg := (Finset.mem_product.mp (Finset.mem_product.mp
    (tubes_grid_is_candidate h hj (0 : Fin 2))).2).1
  obtain ⟨hleft, hright⟩ := hold.1 j hj (T.grid j) hg z hz
  have hab (i : ℕ) (hi : T.divTime i ∈ Set.Icc (T.divTime j) (T.divTime (j + 1))) :
      |chanOffset T.t T.L T.i₀ T.y₀ (T.anchor i) - (T.grid j : ℝ) * ⌊T.w⌋| ≤ (2 * T.D + 3) * T.w :=
    tubes_anchor_close_to_grid hj h.α_pos h.D_nonneg h.w_ge h.interval_width h.curve_lip hi
  have hdiv : T.divTime j ≤ T.divTime (j + 1) := by
    obtain ⟨ha, hb, _⟩ := tubes_midpoint_bounds (α := T.α) hj h.α_pos
    exact ha.trans hb
  have h₁ := hab j ⟨le_rfl, hdiv⟩
  have h₂ := hab (j + 1) ⟨hdiv, le_rfl⟩
  have hA := tubes_anchor_as_cutSite h j
  have hB := tubes_anchor_as_cutSite h (j + 1)
  obtain ⟨p, hp, hpt, hpc⟩ := hleft ((T.anchor j).2 0) (by
    change |chanOffset T.t T.L T.i₀ T.y₀ (cutSite T.L (T.cut j) ((T.anchor j).2 0)) - _| ≤ _
    rw [← hA]
    exact h₁)
  obtain ⟨q, hq, hqt, hqc⟩ := hright ((T.anchor (j + 1)).2 0) (by
    change |chanOffset T.t T.L T.i₀ T.y₀ (cutSite T.L (T.cut (j + 1)) ((T.anchor (j + 1)).2 0)) -
      _| ≤ _
    rw [← hB]
    exact h₂)
  have hc : T.cut j * T.L ≤ T.cut (j + 1) * T.L :=
    mul_le_mul_of_nonneg_right (T.tubes_cut_mono (Nat.le_succ j)) (Int.natCast_nonneg _)
  have hpcols : T.cut j * T.L ≤ (cutSite T.L (T.cut j) ((T.anchor j).2 0)).1 ∧
      (cutSite T.L (T.cut j) ((T.anchor j).2 0)).1 ≤ T.cut (j + 1) * T.L := ⟨le_rfl, hc⟩
  change T.anchor j = vtx (shortCut T.i₀ T.ℓ T.K j * T.L) ((T.anchor j).2 0) at hA
  change T.anchor (j + 1) = vtx (shortCut T.i₀ T.ℓ T.K (j + 1) * T.L) ((T.anchor (j + 1)).2 0) at hB
  refine ⟨⟨p.copy hA.symm rfl, ?_, ?_, ?_⟩, ⟨q.copy rfl hB.symm, ?_, ?_, ?_⟩⟩
  · unfold IsLayeredWalk
    rw [Walk.darts_copy]
    exact hp
  · rw [Walk.support_copy]
    exact tubes_connector_in_tube h hj hpcols hp hpt
  · unfold cost reducedCost walkCost
    rw [Walk.darts_copy]
    conv_lhs => rhs; rw [hA]
    exact hpc
  · unfold IsLayeredWalk
    rw [Walk.darts_copy]
    exact hq
  · rw [Walk.support_copy]
    exact tubes_connector_in_tube h hj (tubes_box_cols hz) hq hqt
  · unfold cost reducedCost walkCost
    rw [Walk.darts_copy]
    conv_lhs => rhs; rw [hB]
    exact hqc

theorem tubes_short_crossing (h : T.Fits) {j : ℕ} (hj : j < T.K) (s : ℕ → Fin 2)
    (hs : ChannelSuccess T.μ T.t T.L T.i₀ T.ℓ T.y₀ T.K T.D T.c₁ T.PK T.w T.R
      T.Qs T.W T.H₁ T.B₁ T.B₂ T.Qm T.ω T.fresh) :
    ∃ π : (latticeGraph 1).Walk (T.anchor j) (T.anchor (j + 1)),
      IsLayeredWalk T.L (T.cut j) (T.cut (j + 1)) π ∧ (∀ v ∈ π.support, T.inTube v) ∧
      T.cost (T.field s (j + 1)) π ≤ -(T.benefit (s j) - 2 * T.PK) * T.Qs := by
  let c := (j, T.grid j, s j)
  obtain ⟨p, hp, hpbox, hpc⟩ := (hs.2 c (tubes_grid_is_candidate h hj (s j))).2.2.1
  obtain ⟨hz, hz'⟩ := tubes_center_mem h j
  obtain ⟨a, ha, hat, hac⟩ := (tubes_connectors h hj hs.1 hz).1
  obtain ⟨b, hb, hbt, hbc⟩ := (tubes_connectors h hj hs.1 hz').2
  have sameBand {u v w : Vertex 1} {π : (latticeGraph 1).Walk u v} {q : (latticeGraph 1).Walk v w}
      (hπ : IsLayeredWalk T.L (T.cut j) (T.cut (j + 1)) π)
      (hq : IsLayeredWalk T.L (T.cut j) (T.cut (j + 1)) q)
      (hh : ∀ d ∈ π.darts, ∀ e ∈ q.darts, layerOf T.L (tubesDartEdge d) ≤
        layerOf T.L (tubesDartEdge e)) :
      IsLayeredWalk T.L (T.cut j) (T.cut (j + 1)) (π.append q) := by
    refine ⟨fun d hd => ?_, ?_⟩
    · rw [Walk.darts_append, List.mem_append] at hd
      exact hd.elim (hπ.1 d) (hq.1 d)
    · rw [Walk.darts_append, List.map_append, List.pairwise_append]
      exact ⟨hπ.2, hq.2, fun _ hd _ he => by
        obtain ⟨d, hd', rfl⟩ := List.mem_map.mp hd
        obtain ⟨e, he', rfl⟩ := List.mem_map.mp he
        exact hh d hd' e he'⟩
  have hlayers {u v : Vertex 1} {π : (latticeGraph 1).Walk u v}
      (hπ : IsLayeredWalk T.L (T.cut j) (T.cut (j + 1)) π) {d : (latticeGraph 1).Dart}
      (hd : d ∈ π.darts) :
      tubesDartEdge d ∈ FPPLattice.stripEdgeSet
        (layerOf T.L (tubesDartEdge d) * T.L) ((layerOf T.L (tubesDartEdge d) + 1) * T.L) :=
    by
    unfold tubesDartEdge
    exact (inLayer_iff_mem_stripEdgeSet h.layer_pos _ _).mp ⟨(hπ.1 d hd).1, rfl⟩
  have hL : 0 ≤ (T.L : ℤ) := Int.natCast_nonneg _
  have hap : IsLayeredWalk T.L (T.cut j) (T.cut (j + 1)) (a.append p) := by
    apply sameBand ha hp
    intro d hd e he
    have han : ¬ a.Nil := Walk.darts_eq_nil.not.mp (List.ne_nil_of_mem hd)
    let d' := a.lastDart han
    have hdd' : layerOf T.L (tubesDartEdge d) ≤ layerOf T.L (tubesDartEdge d') := by
      have hh := ha.2.rel_getLast (List.mem_map_of_mem hd)
      simpa only [List.getLast_map, Walk.getLast_darts_eq_lastDart, tubesDartEdge, d'] using hh
    refine hdd'.trans (le_of_not_gt fun hlt => ?_)
    have hd' := hlayers ha (a.lastDart_mem_darts han)
    have he' := hlayers hp he
    let lo := boxLo T.L T.i₀ T.ℓ T.K j
    have hm : gridSite T.t T.L T.i₀ T.y₀ (T.grid j) T.w lo ∈ (a.lastDart han).edge := by
      rw [Walk.edge_lastDart]
      exact Sym2.mem_mk_right _ _
    have hlow : layerOf T.L (tubesDartEdge d') * T.L ≤ lo :=
      (hd'.1 _ hm).1
    have hineq := mul_le_mul_of_nonneg_right (show layerOf T.L (tubesDartEdge e) + 1 ≤
      layerOf T.L (tubesDartEdge d') by omega) hL
    apply he'.2
    refine ⟨(layerOf T.L (tubesDartEdge e) + 1) * T.L, Or.inr rfl, fun x hx => ?_⟩
    have hxl : lo ≤ x.1 := ((hpbox e he).2 x hx).1
    exact le_antisymm (he'.1 x hx).2 ((hineq.trans hlow).trans hxl)
  have hpb : ∀ d ∈ p.darts, ∀ e ∈ b.darts,
      layerOf T.L (tubesDartEdge d) ≤ layerOf T.L (tubesDartEdge e) := by
    intro d hd e he
    have hbn : ¬ b.Nil := Walk.darts_eq_nil.not.mp (List.ne_nil_of_mem he)
    let e' := b.firstDart hbn
    have he'e : layerOf T.L (tubesDartEdge e') ≤ layerOf T.L (tubesDartEdge e) := by
      have hh := hb.2.rel_head (List.mem_map_of_mem he)
      simpa only [List.head_map, Walk.head_darts_eq_firstDart, tubesDartEdge, e'] using hh
    refine (le_of_not_gt fun hlt => ?_).trans he'e
    have hd' := hlayers hp hd
    have he' := hlayers hb (b.firstDart_mem_darts hbn)
    let hi := boxHi T.L T.i₀ T.ℓ T.K j
    have hm : gridSite T.t T.L T.i₀ T.y₀ (T.grid j) T.w hi ∈ (b.firstDart hbn).edge := by
      rw [Walk.edge_firstDart]
      exact Sym2.mem_mk_left _ _
    have hhigh : hi ≤ (layerOf T.L (tubesDartEdge e') + 1) * T.L :=
      (he'.1 _ hm).2
    have hineq := mul_le_mul_of_nonneg_right (show layerOf T.L (tubesDartEdge e') + 1 ≤
      layerOf T.L (tubesDartEdge d) by omega) hL
    apply hd'.2
    refine ⟨layerOf T.L (tubesDartEdge d) * T.L, Or.inl rfl, fun x hx => ?_⟩
    have hxh : x.1 ≤ hi := ((hpbox d hd).2 x hx).2.1
    exact le_antisymm (hxh.trans (hhigh.trans hineq)) (hd'.1 x hx).1
  have hcross : ∃ d ∈ p.darts, True := by
    by_contra! hnone
    have hn : p.darts = [] := List.eq_nil_iff_forall_not_mem.mpr hnone
    have heq := (Walk.darts_eq_nil.mp hn).eq
    have hcol := congrArg Prod.fst heq
    change boxLo T.L T.i₀ T.ℓ T.K j = boxHi T.L T.i₀ T.ℓ T.K j at hcol
    have hlen := h.length_ge
    unfold boxLo boxHi at hcol
    omega
  have hall := sameBand hap hb (by
    intro d hd e he
    rw [Walk.darts_append, List.mem_append] at hd
    rcases hd with hd | hd
    · obtain ⟨d', hd', _⟩ := hcross
      have hord := hap.2
      rw [Walk.darts_append, List.map_append, List.pairwise_append] at hord
      have hdd' := hord.2.2 _ (List.mem_map_of_mem hd) _ (List.mem_map_of_mem hd')
      exact (show layerOf T.L (tubesDartEdge d) ≤ layerOf T.L (tubesDartEdge d') from hdd').trans
        (hpb d' hd' e he)
    · exact hpb d hd e he)
  refine ⟨(a.append p).append b, hall, ?_, ?_⟩
  · intro v hv
    have hu : ∀ z ∈ p.support, T.inTube z := by
      intro z hz
      rcases Walk.mem_support_iff_exists_mem_edges.mp hz with rfl | ⟨e, he, hv⟩
      · exact tubes_box_in_tube h hj hz'
      · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp he
        exact tubes_box_in_tube h hj ((hpbox d hd).2 z hv)
    simp only [Walk.support_append, List.mem_append] at hv
    rcases hv with (ha' | hp') | hb'
    · exact hat v ha'
    · exact hu v (List.mem_of_mem_tail hp')
    · exact hbt v (List.mem_of_mem_tail hb')
  · have hnew := tubes_field_below h s (Nat.succ_le_of_lt hj) hs
    have ha' : T.cost (T.field s (j + 1)) a ≤ T.PK * T.Qs := (approach_reducedCost_mono T.μ T.t _
      hnew a).trans hac
    have hb' : T.cost (T.field s (j + 1)) b ≤ T.PK * T.Qs := (approach_reducedCost_mono T.μ T.t _
      hnew b).trans hbc
    have heq : T.cost (T.field s (j + 1)) p = T.cost (T.fresh c) p :=
      tubes_cost_eq_of_darts T.μ T.t p (fun d hd => tubes_field_on_box h s (Nat.lt_succ_self j)
        (hpbox d hd))
    rw [tubes_cost_append, tubes_cost_append, heq]
    change T.cost (T.fresh c) p ≤ -(T.benefit (s j) * T.Qs) at hpc
    nlinarith only [ha', hb', hpc]

end FPPCurvature.TubeSetup
