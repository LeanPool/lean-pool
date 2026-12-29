/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Approach
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Lattice
import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal

/-! Walk splices at vertices in a layer and the geometry of the band. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph Set CurvatureVariance.Infra.FPP

theorem approach_walkEdgeSet_append {u v w : Vertex 1}
    (p : (latticeGraph 1).Walk u v) (q : (latticeGraph 1).Walk v w) :
    walkEdgeSet (p.append q) = walkEdgeSet p ∪ walkEdgeSet q := by
  ext e
  simp only [walkEdgeSet, Walk.edges_append, Set.mem_ofPred_eq, List.mem_append, Set.mem_union]

theorem approach_layered_sublist {L : ℕ} {i j : ℤ} {u v x y : Vertex 1}
    {p : (latticeGraph 1).Walk u v} {q : (latticeGraph 1).Walk x y}
    (hp : IsLayeredWalk L i j p) (hq : q.darts.Sublist p.darts) :
    IsLayeredWalk L i j q :=
  ⟨fun d hd => hp.1 d (hq.subset hd), hp.2.sublist (hq.map _)⟩

theorem approach_layered_append {L : ℕ} {i j : ℤ} {u v w : Vertex 1}
    {p : (latticeGraph 1).Walk u v} {q : (latticeGraph 1).Walk v w}
    (hp : IsLayeredWalk L i j p) (hq : IsLayeredWalk L i j q)
    (h : ∀ d ∈ p.darts, ∀ e ∈ q.darts,
      layerOf L ⟨d.edge, d.edge_mem⟩ ≤ layerOf L ⟨e.edge, e.edge_mem⟩) :
    IsLayeredWalk L i j (p.append q) := by
  rw [IsLayeredWalk, Walk.darts_append, List.map_append, List.pairwise_append]
  refine ⟨fun d hd => (List.mem_append.mp hd).elim (hp.1 d) (hq.1 d), hp.2, hq.2, ?_⟩
  rintro _ hd _ he
  obtain ⟨d, hdp, rfl⟩ := List.mem_map.mp hd
  obtain ⟨e, heq, rfl⟩ := List.mem_map.mp he
  exact h d hdp e heq

theorem approach_dart_layers_ordered {L : ℕ} {i j : ℤ} {u v w : Vertex 1}
    {p : (latticeGraph 1).Walk u v} {q : (latticeGraph 1).Walk v w}
    (hpq : IsLayeredWalk L i j (p.append q)) {d e : (latticeGraph 1).Dart}
    (hd : d ∈ p.darts) (he : e ∈ q.darts) :
    layerOf L ⟨d.edge, d.edge_mem⟩ ≤ layerOf L ⟨e.edge, e.edge_mem⟩ := by
  have h := hpq.2
  rw [Walk.darts_append, List.map_append, List.pairwise_append] at h
  exact h.2.2 _ (List.mem_map_of_mem hd) _ (List.mem_map_of_mem he)

theorem approach_dart_endpoints {L : ℕ} (hL : 1 ≤ L) (d : (latticeGraph 1).Dart)
    (hn : ¬IsJoiningVertical L ⟨d.edge, d.edge_mem⟩) {z : Vertex 1} (hz : z ∈ d.edge) :
    layerOf L ⟨d.edge, d.edge_mem⟩ * L ≤ z.1 ∧
      z.1 ≤ (layerOf L ⟨d.edge, d.edge_mem⟩ + 1) * L :=
  ((inLayer_iff_mem_stripEdgeSet hL _ _).mp ⟨hn, rfl⟩).1 z hz

theorem approach_dart_column_ge {L : ℕ} (hL : 1 ≤ L) (d : (latticeGraph 1).Dart) :
    layerOf L ⟨d.edge, d.edge_mem⟩ * L ≤ edgeColumn ⟨d.edge, d.edge_mem⟩ := by
  unfold layerOf
  have hpos : 0 < (L : ℤ) := by omega
  exact ((Int.ediv_eq_iff_of_pos hpos).mp rfl).1

theorem approach_dart_endpoints_in_support {u v : Vertex 1}
    {p : (latticeGraph 1).Walk u v} {d : (latticeGraph 1).Dart}
    (hd : d ∈ p.darts) {z : Vertex 1} (hz : z ∈ d.edge) :
    z ∈ p.support :=
  p.mem_support_of_mem_edges (List.mem_map_of_mem hd) hz

theorem approach_support_of_darts {u v : Vertex 1} (p : (latticeGraph 1).Walk u v)
    {R : Set (Vertex 1)} (hu : u ∈ R)
    (h : ∀ d ∈ p.darts, ∀ z ∈ d.edge, z ∈ R) :
    ∀ z ∈ p.support, z ∈ R := by
  induction p with
  | nil => simpa only [Walk.support_nil, List.mem_singleton, forall_eq]
  | @cons u w v e p ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hu
    · refine ih (h ⟨(u, w), e⟩ List.mem_cons_self w (Sym2.mem_mk_right _ _)) ?_ z hz
      exact fun d hd => h d (List.mem_cons_of_mem _ hd)

theorem approach_walkEdgeSet_subset_regionEdges {L : ℕ} {i j : ℤ} {u v : Vertex 1}
    {p : (latticeGraph 1).Walk u v} {R : Set (Vertex 1)}
    (hp : IsSegmentIn L i j R p) :
    walkEdgeSet p ⊆ regionEdges L i j R := by
  intro e he
  obtain ⟨d, hd, hde⟩ := List.mem_map.mp (show e.val ∈ p.darts.map Dart.edge from he)
  have heq : (⟨d.edge, d.edge_mem⟩ : Edge 1) = e := Subtype.ext hde
  rw [← heq]
  exact ⟨(hp.1.1 d hd).1, (hp.1.1 d hd).2.1, (hp.1.1 d hd).2.2,
    fun z hz => hp.2 z (approach_dart_endpoints_in_support hd hz)⟩

theorem approach_band_subset {μ : PtNorm 1} {t : ℝ} {L ρ b : ℕ} {κ y : ℤ} {c c' : ℝ}
    (hc : c ≤ c') (hW : 0 ≤ scaleW μ (ρ * L) t) :
    bandRegion μ t L ρ b κ y c ⊆ bandRegion μ t L ρ b κ y c' :=
  fun _ ⟨hu, hv, hw⟩ => ⟨hu, hv, hw.trans (mul_le_mul_of_nonneg_right hc hW)⟩

theorem approach_band_subset_box {μ : PtNorm 1} {t : ℝ} {L ρ b : ℕ} {κ y : ℤ} {c : ℝ}
    (hb : b ≤ ρ) (hc : c ≤ 4) (hW : 0 ≤ scaleW μ (ρ * L) t) :
    bandRegion μ t L ρ b κ y c ⊆ approachBox μ t L ρ κ y :=
  fun _ ⟨hu, hv, hw⟩ => ⟨hu, hv.trans (mul_le_mul_of_nonneg_right
    (add_le_add_right (Int.ofNat_le.mpr hb) κ)
    (Int.natCast_nonneg L)), hw.trans (mul_le_mul_of_nonneg_right hc hW)⟩

theorem approach_bandEdges_subset_boxEdges {μ : PtNorm 1} {t : ℝ} {L ρ b : ℕ} {κ y : ℤ} {c : ℝ}
    (hb : b ≤ ρ) (hc : c ≤ 4) (hW : 0 ≤ scaleW μ (ρ * L) t) :
    bandEdges μ t L ρ b κ y c ⊆ approachBoxEdges μ t L ρ κ y :=
  fun _ ⟨hn, hl, hr, hR⟩ => ⟨hn, hl, hr.trans_le (add_le_add_right (Int.ofNat_le.mpr hb) κ),
    fun z hz => approach_band_subset_box hb hc hW (hR z hz)⟩

theorem approach_abs_offset_sub_le {t : ℝ} (ht : |t| ≤ 5 / 4) (o : Vertex 1) {u v : Vertex 1}
    (h : (latticeGraph 1).Adj u v) :
    |lineOffset t 0 (v - o) - lineOffset t 0 (u - o)| ≤ 5 / 4 := by
  have heq : lineOffset t 0 (v - o) - lineOffset t 0 (u - o) =
      lineOffset t 0 (v - u) := by
    simp only [lineOffset, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Int.cast_sub]
    ring
  rw [heq]
  rcases latticeGraph_adj.mp h with rfl | rfl | ⟨j, rfl | rfl⟩
  all_goals
    try have hj : j = 0 := Subsingleton.elim _ _
    try subst j
    simp only [lineOffset, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Pi.sub_apply,
      Pi.add_apply, Pi.single_eq_same, Int.cast_sub, Int.cast_add, Int.cast_one,
      Int.cast_zero, add_zero, sub_zero, sub_self, mul_zero]
  · simpa only [show (u.1 : ℝ) + 1 - u.1 = 1 by ring, mul_one, zero_sub, abs_neg] using ht
  · simpa only [show (u.1 : ℝ) - 1 - u.1 = -1 by ring, mul_neg, mul_one, zero_sub, neg_neg] using ht
  · rw [show (u.2 0 : ℝ) + 1 - u.2 0 = 1 by ring]
    norm_num
  · rw [show (u.2 0 : ℝ) - 1 - u.2 0 = -1 by ring]
    norm_num

theorem approach_support_of_dart_snd {u v : Vertex 1} (p : (latticeGraph 1).Walk u v)
    {R : Set (Vertex 1)} (hu : u ∈ R) (h : ∀ d ∈ p.darts, d.snd ∈ R) :
    ∀ z ∈ p.support, z ∈ R := by
  induction p with
  | nil => simpa only [Walk.support_nil, List.mem_singleton, forall_eq]
  | @cons u w v e p ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hu
    · exact ih (h ⟨(u, w), e⟩ List.mem_cons_self)
        (fun d hd => h d (List.mem_cons_of_mem _ hd)) z hz

theorem approach_split_first_dart {u v : Vertex 1} (p : (latticeGraph 1).Walk u v)
    (P : (latticeGraph 1).Dart → Prop) (h : ∃ d ∈ p.darts, P d) :
    ∃ (x z : Vertex 1) (e : (latticeGraph 1).Adj x z)
      (a : (latticeGraph 1).Walk u x) (b : (latticeGraph 1).Walk z v),
      p = a.append (b.cons e) ∧ P ⟨(x, z), e⟩ ∧ ∀ d ∈ a.darts, ¬ P d := by
  classical
  induction p with
  | nil => obtain ⟨_, hd, _⟩ := h; exact (List.not_mem_nil hd).elim
  | @cons u w v e p ih =>
    by_cases he : P ⟨(u, w), e⟩
    · exact ⟨u, w, e, .nil, p, rfl, he, fun _ hd => False.elim (List.not_mem_nil hd)⟩
    · obtain ⟨d, hd, hPd⟩ := h
      have hd' : d ∈ p.darts := (List.mem_cons.mp hd).resolve_left (fun h => he (h ▸ hPd))
      obtain ⟨x, z, exz, a, b, hab, hP, ha⟩ := ih ⟨d, hd', hPd⟩
      refine ⟨x, z, exz, a.cons e, b, congrArg (Walk.cons e) hab, hP, ?_⟩
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact he
      · exact ha d hd

theorem approach_split_last_dart {u v : Vertex 1} (p : (latticeGraph 1).Walk u v)
    (P : (latticeGraph 1).Dart → Prop) (h : ∃ d ∈ p.darts, P d) :
    ∃ (x z : Vertex 1) (e : (latticeGraph 1).Adj x z)
      (a : (latticeGraph 1).Walk u x) (b : (latticeGraph 1).Walk z v),
      p = a.append (b.cons e) ∧ P ⟨(x, z), e⟩ ∧ ∀ d ∈ b.darts, ¬ P d := by
  classical
  induction p with
  | nil => obtain ⟨_, hd, _⟩ := h; exact (List.not_mem_nil hd).elim
  | @cons u w v e p ih =>
    by_cases htail : ∃ d ∈ p.darts, P d
    · obtain ⟨x, z, exz, a, b, hab, hP, hb⟩ := ih htail
      exact ⟨x, z, exz, a.cons e, b, congrArg (Walk.cons e) hab, hP, hb⟩
    · obtain ⟨d, hd, hPd⟩ := h
      rcases List.mem_cons.mp hd with rfl | hd
      · exact ⟨u, w, e, .nil, p, rfl, hPd, fun d hd hPd => htail ⟨d, hd, hPd⟩⟩
      · exact (htail ⟨d, hd, hPd⟩).elim

end FPPCurvature
