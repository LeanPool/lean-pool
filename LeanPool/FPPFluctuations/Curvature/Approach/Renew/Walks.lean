/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Approach.ODefs.Defs
import LeanPool.FPPFluctuations.Curvature.Approach.Effect.Splice
import LeanPool.FPPFluctuations.Curvature.Approach.Effect.Walks
import LeanPool.FPPFluctuations.Curvature.Approach.ODefs.API
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Cut
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks
import LeanPool.FPPFluctuations.Curvature.Approach.Effect.Cost

/-! Exterior cost preservation and splitting around the resampled edges. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph Set

theorem renew_cost_eq_of_avoids (μ : PtNorm 1) (t : ℝ) {S : Set (Edge 1)} (ω ξ : Config 1)
    {u v : Vertex 1} (p : (latticeGraph 1).Walk u v)
    (hp : ∀ d ∈ p.darts, (⟨d.edge, d.edge_mem⟩ : Edge 1) ∉ S) :
    reducedCost μ t (deriv (slopeCost μ) t) (refill S ω ξ) p =
      reducedCost μ t (deriv (slopeCost μ) t) ω p := by
  apply approach_reducedCost_eq
  intro e he
  obtain ⟨d, hd, hde⟩ := List.mem_map.mp (show e.val ∈ p.darts.map Dart.edge from he)
  have heq : (⟨d.edge, d.edge_mem⟩ : Edge 1) = e := Subtype.ext hde
  rw [← heq]
  exact refill_apply_of_notMem _ _ (hp d hd)

theorem renew_avoids_of_unique_site {L : ℕ} {a b : ℤ} {R : Set (Vertex 1)}
    {u v w : Vertex 1} (p : (latticeGraph 1).Walk u v)
    (hp : ∀ z ∈ p.support, z ∈ R → z = w) :
    ∀ d ∈ p.darts, (⟨d.edge, d.edge_mem⟩ : Edge 1) ∉ regionEdges L a b R := by
  intro d hd h
  have h₁ := Sym2.mem_mk_left d.fst d.snd
  have h₂ := Sym2.mem_mk_right d.fst d.snd
  exact d.adj.ne ((hp _ (approach_dart_endpoints_in_support hd h₁) (h.2.2.2 _ h₁)).trans
    (hp _ (approach_dart_endpoints_in_support hd h₂) (h.2.2.2 _ h₂)).symm)

theorem renew_split_regionEdges {L : ℕ} {a b : ℤ} {R : Set (Vertex 1)}
    {u v : Vertex 1} (p : (latticeGraph 1).Walk u v)
    (h : ∃ d ∈ p.darts, (⟨d.edge, d.edge_mem⟩ : Edge 1) ∈ regionEdges L a b R) :
    ∃ (x y : Vertex 1) (pre : (latticeGraph 1).Walk u x)
      (mid : (latticeGraph 1).Walk x y) (post : (latticeGraph 1).Walk y v) (hm : ¬ mid.Nil),
      p = pre.append (mid.append post) ∧
      (∀ d ∈ pre.darts, (⟨d.edge, d.edge_mem⟩ : Edge 1) ∉ regionEdges L a b R) ∧
      (∀ d ∈ post.darts, (⟨d.edge, d.edge_mem⟩ : Edge 1) ∉ regionEdges L a b R) ∧
      (⟨(mid.firstDart hm).edge, (mid.firstDart hm).edge_mem⟩ : Edge 1) ∈ regionEdges L a b R ∧
      (⟨(mid.lastDart hm).edge, (mid.lastDart hm).edge_mem⟩ : Edge 1) ∈ regionEdges L a b R := by
  let P (d : (latticeGraph 1).Dart) :=
    (⟨d.edge, d.edge_mem⟩ : Edge 1) ∈ regionEdges L a b R
  obtain ⟨x, z, e, pre, tail, hp, he, hpre⟩ := approach_split_first_dart p P h
  by_cases ht : ∃ d ∈ tail.darts, P d
  · obtain ⟨w, y, f, mid, post, htail, hf, hpost⟩ := approach_split_last_dart tail P ht
    let m := (mid.append (Walk.nil.cons f)).cons e
    have hm : ¬ m.Nil := Walk.not_nil_cons
    refine ⟨x, y, pre, m, post, hm, ?_, hpre, hpost, ?_, ?_⟩
    · rw [hp, htail]
      change pre.append ((mid.append (Walk.cons f post)).cons e) =
        pre.append (((mid.append (Walk.cons f Walk.nil)).append post).cons e)
      rw [← Walk.append_assoc]
      rfl
    · simpa only [Walk.firstDart_eq_head_darts, m, Walk.darts_cons, List.head_cons] using he
    · simpa only [Walk.lastDart_eq_getLast_darts, m, Walk.darts_cons, Walk.darts_append,
        Walk.darts_nil, ← List.cons_append, List.getLast_append_singleton] using hf
  · let m := Walk.nil.cons e
    have hm : ¬ m.Nil := Walk.not_nil_cons
    exact ⟨x, z, pre, m, tail, hm, hp, hpre, fun d hd hD => ht ⟨d, hd, hD⟩, he, he⟩

theorem renew_support_columns {L : ℕ} (hL : 1 ≤ L) {i j : ℤ} {u v : Vertex 1}
    (p : (latticeGraph 1).Walk u v) (hp : IsLayeredWalk L i j p)
    (hu : i * L ≤ u.1 ∧ u.1 ≤ j * L) :
    ∀ z ∈ p.support, i * L ≤ z.1 ∧ z.1 ≤ j * L := by
  apply approach_support_of_darts p (R := {z | i * L ≤ z.1 ∧ z.1 ≤ j * L}) hu
  intro d hd z hz
  obtain ⟨hl, hh⟩ := approach_dart_endpoints hL d (hp.1 d hd).1 hz
  exact ⟨(mul_le_mul_of_nonneg_right (hp.1 d hd).2.1 (Int.natCast_nonneg L)).trans hl,
    hh.trans (mul_le_mul_of_nonneg_right (Int.add_one_le_iff.mpr (hp.1 d hd).2.2)
      (Int.natCast_nonneg L))⟩

theorem renew_cut_order {L ρ T₀ : ℕ} (hL : 1 ≤ L) (hρ : 1 ≤ ρ)
    (i₀ i₁ i : ℤ) (M : ℝ)
    (hM : (3 * (T₀ : ℝ) + 6) * ((ρ * L : ℕ) : ℝ) ≤ M)
    (h₀ : 2 * M ≤ (((i - i₀) * L : ℤ) : ℝ))
    (h₁ : 2 * M ≤ (((i₁ - i) * L : ℤ) : ℝ)) :
    let κ := gridCut ρ i
    let m : ℤ := (T₀ + 2 : ℕ) * ρ
    i₀ < κ - 2 * m ∧ κ - 2 * m ≤ i ∧ i ≤ κ + 2 * m ∧ κ + 2 * m < i₁ := by
  let κ := gridCut ρ i
  let m : ℤ := (T₀ + 2 : ℕ) * ρ
  have hm : (m : ℝ) = ((T₀ : ℝ) + 2) * ρ := by
    dsimp only [m]
    push_cast
    ring
  have hL' : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hρ' : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hmρ : (ρ : ℝ) ≤ m := by
    rw [hm]
    have hT : (1 : ℝ) ≤ (T₀ : ℝ) + 2 := by
      have h := Nat.cast_nonneg (α := ℝ) T₀
      linarith only [h]
    exact le_mul_of_one_le_left (by positivity) hT
  have hmpos : (0 : ℝ) < m := by linarith only [hmρ, hρ']
  have hgrid := abs_le.mp (abs_gridCut_sub_le ρ hρ i)
  change -(ρ / 2 : ℝ) ≤ ((κ - i : ℤ) : ℝ) ∧ ((κ - i : ℤ) : ℝ) ≤ ρ / 2 at hgrid
  simp only [Int.cast_sub] at hgrid
  simp only [Nat.cast_mul] at hM
  have hMf : 3 * (m : ℝ) * L ≤ M := by rw [hm]; nlinarith only [hM]
  simp only [Int.cast_mul, Int.cast_sub, Int.cast_natCast] at h₀ h₁
  have hden₀ : (5 * (m : ℝ)) ≤ (i : ℝ) - i₀ := by
    apply le_of_mul_le_mul_right _ hL'
    have hpos := mul_nonneg hmpos.le hL'.le
    linarith only [hMf, h₀, hpos]
  have hden₁ : (5 * (m : ℝ)) ≤ (i₁ : ℝ) - i := by
    apply le_of_mul_le_mul_right _ hL'
    have hpos := mul_nonneg hmpos.le hL'.le
    linarith only [hMf, h₁, hpos]
  change i₀ < κ - 2 * m ∧ κ - 2 * m ≤ i ∧ i ≤ κ + 2 * m ∧ κ + 2 * m < i₁
  have hc₀ : (i₀ : ℝ) < κ - 2 * (m : ℝ) := by
    linarith only [hgrid.1, hmρ, hmpos, hden₀]
  have hc₁ : (κ : ℝ) - 2 * m ≤ i := by linarith only [hgrid.2, hmρ, hmpos]
  have hc₂ : (i : ℝ) ≤ κ + 2 * m := by linarith only [hgrid.1, hmρ, hmpos]
  have hc₃ : (κ : ℝ) + 2 * m < i₁ := by linarith only [hgrid.2, hmρ, hmpos, hden₁]
  exact ⟨by exact_mod_cast hc₀, by exact_mod_cast hc₁, by exact_mod_cast hc₂, by exact_mod_cast hc₃⟩

theorem renew_split_layer_bounds {L : ℕ} (hL : 1 ≤ L) {i j a b : ℤ}
    (R : Set (Vertex 1)) {u v w z : Vertex 1}
    (p : (latticeGraph 1).Walk u v) (q : (latticeGraph 1).Walk v w)
    (r : (latticeGraph 1).Walk w z) (h : IsLayeredWalk L i j (p.append (q.append r)))
    (hq : ¬q.Nil)
    (hfirst : (⟨(q.firstDart hq).edge, (q.firstDart hq).edge_mem⟩ : Edge 1) ∈ regionEdges L a b R)
    (hlast : (⟨(q.lastDart hq).edge, (q.lastDart hq).edge_mem⟩ : Edge 1) ∈ regionEdges L a b R) :
    ∃ l k : ℤ, a ≤ l ∧ l ≤ k ∧ k < b ∧ v ∈ R ∧ w ∈ R ∧
      l * L ≤ v.1 ∧ v.1 ≤ (l + 1) * L ∧ k * L ≤ w.1 ∧ w.1 ≤ (k + 1) * L ∧
      IsLayeredWalk L i (l + 1) p ∧ IsLayeredWalk L a b q ∧ IsLayeredWalk L k j r := by
  let d := q.firstDart hq
  let e := q.lastDart hq
  let l := layerOf L ⟨d.edge, d.edge_mem⟩
  let k := layerOf L ⟨e.edge, e.edge_mem⟩
  have hd := q.firstDart_mem_darts hq
  have he := q.lastDart_mem_darts hq
  have hsub : q.darts.Sublist (p.append (q.append r)).darts := by
    simp only [Walk.darts_append]
    exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)
  have hlq := approach_layered_sublist h hsub
  have hordered := hlq.2
  rw [List.pairwise_map] at hordered
  have hfirst' (f : (latticeGraph 1).Dart) (hf : f ∈ q.darts) :
      l ≤ layerOf L ⟨f.edge, f.edge_mem⟩ := by
    dsimp only [l]
    rw [show d = q.darts.head (Walk.darts_eq_nil.not.mpr hq) from q.firstDart_eq_head_darts hq]
    exact hordered.rel_head_of_rel_head_head hf le_rfl
  have hlast' (f : (latticeGraph 1).Dart) (hf : f ∈ q.darts) :
      layerOf L ⟨f.edge, f.edge_mem⟩ ≤ k := by
    dsimp only [k]
    rw [show e = q.darts.getLast (Walk.darts_eq_nil.not.mpr hq) from q.lastDart_eq_getLast_darts hq]
    exact hordered.rel_getLast_of_rel_getLast_getLast hf le_rfl
  have hv : v ∈ d.edge := by
    rw [q.edge_firstDart hq]
    exact Sym2.mem_mk_left _ _
  have hw : w ∈ e.edge := by
    rw [q.edge_lastDart hq]
    exact Sym2.mem_mk_right _ _
  obtain ⟨hv₀, hv₁⟩ := approach_dart_endpoints hL d (hlq.1 d hd).1 hv
  obtain ⟨hw₀, hw₁⟩ := approach_dart_endpoints hL e (hlq.1 e he).1 hw
  refine ⟨l, k, hfirst.2.1, hfirst' e he, hlast.2.2.1, hfirst.2.2.2 _ hv,
    hlast.2.2.2 _ hw, hv₀, hv₁, hw₀, hw₁, ⟨?_, ?_⟩, ⟨?_, hlq.2⟩, ⟨?_, ?_⟩⟩
  · intro f hf
    have hf' := h.1 f (by rw [Walk.darts_append]; exact List.mem_append_left _ hf)
    refine ⟨hf'.1, hf'.2.1, Int.lt_add_one_iff.mpr (approach_dart_layers_ordered h hf ?_)⟩
    rw [Walk.darts_append]
    exact List.mem_append_left _ hd
  · exact (approach_layered_sublist h (by
      rw [Walk.darts_append]; exact List.sublist_append_left _ _)).2
  · intro f hf
    exact ⟨(hlq.1 f hf).1, hfirst.2.1.trans (hfirst' f hf), (hlast' f hf).trans_lt hlast.2.2.1⟩
  · intro f hf
    have hf' := h.1 f (by
      rw [Walk.darts_append, Walk.darts_append]
      exact List.mem_append_right _ (List.mem_append_right _ hf))
    rw [Walk.append_assoc] at h
    exact ⟨hf'.1, approach_dart_layers_ordered h
      (by rw [Walk.darts_append]; exact List.mem_append_right _ he) hf, hf'.2.2⟩
  · exact (approach_layered_sublist h (by
      rw [Walk.darts_append, Walk.darts_append]
      exact (List.sublist_append_right _ _).trans (List.sublist_append_right _ _))).2

end FPPCurvature
