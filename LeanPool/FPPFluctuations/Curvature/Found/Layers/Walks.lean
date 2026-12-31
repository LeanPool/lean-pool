/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.Layers
public import LeanPool.FPPFluctuations.Lattice.Strip.Defs
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp

/-! Strip edges, layered walks, and decomposition across an intermediate cut. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph CurvatureVariance.Infra.FPP

private theorem found_adj_column_bounds {u v : Vertex 1} (h : (latticeGraph 1).Adj u v) :
    u.1 ≤ min u.1 v.1 + 1 ∧ v.1 ≤ min u.1 v.1 + 1 := by
  rcases latticeGraph_adj.mp h with rfl | rfl | ⟨_, rfl | rfl⟩ <;>
    simp only [Prod.fst_add, Prod.fst_sub, add_zero, sub_zero] <;> omega

private theorem found_ediv_eq_iff {L : ℕ} (hL : 1 ≤ L) (c i : ℤ) :
    c / (L : ℤ) = i ↔ i * L ≤ c ∧ c < (i + 1) * L := by
  have hpos : 0 < (L : ℤ) := by omega
  rw [Int.ediv_eq_iff_of_pos hpos, add_mul, one_mul]

theorem inLayer_iff_mem_stripEdgeSet {L : ℕ} (hL : 1 ≤ L) (i : ℤ) (e : Edge 1) :
    InLayer L i e ↔ e ∈ stripEdgeSet (i * L) ((i + 1) * L) := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | mk u v =>
    have hadj : (latticeGraph 1).Adj u v := he
    have hc := found_adj_column_bounds hadj
    change (¬ (u.1 = v.1 ∧ (L : ℤ) ∣ min u.1 v.1) ∧ min u.1 v.1 / (L : ℤ) = i) ↔
      (∀ x ∈ s(u, v), i * L ≤ x.1 ∧ x.1 ≤ (i + 1) * L) ∧
        ¬ ∃ c ∈ ({i * L, (i + 1) * L} : Set ℤ), ∀ x ∈ s(u, v), x.1 = c
    constructor
    · rintro ⟨hn, hdiv⟩
      have ⟨hlo, hhi⟩ := (found_ediv_eq_iff hL _ _).mp hdiv
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases Sym2.mem_iff.mp hx with rfl | rfl <;> omega
      · rintro ⟨c, hc', hh⟩
        have hu := hh u (Sym2.mem_mk_left _ _)
        have hv := hh v (Sym2.mem_mk_right _ _)
        apply hn
        refine ⟨hu.trans hv.symm, ?_⟩
        rw [hu, hv, min_self]
        rcases hc' with hc' | hc'
        · rw [show c = i * L from hc', mul_comm]
          exact dvd_mul_right _ _
        · rw [show c = (i + 1) * L from hc', mul_comm]
          exact dvd_mul_right _ _
    · rintro ⟨hb, hf⟩
      have hu := hb u (Sym2.mem_mk_left _ _)
      have hv := hb v (Sym2.mem_mk_right _ _)
      have hface (c : ℤ) (hc' : c ∈ ({i * L, (i + 1) * L} : Set ℤ))
          (huc : u.1 = c) (hvc : v.1 = c) : False := by
        apply hf
        refine ⟨c, hc', fun x hx => ?_⟩
        rcases Sym2.mem_iff.mp hx with rfl | rfl
        · exact huc
        · exact hvc
      have hhi : min u.1 v.1 < (i + 1) * L := by
        by_contra! h
        exact hface _ (Or.inr rfl) (by omega) (by omega)
      have hdiv := (found_ediv_eq_iff hL _ _).mpr ⟨by omega, hhi⟩
      refine ⟨fun ⟨heq, hdvd⟩ => ?_, hdiv⟩
      have hm := Int.ediv_mul_cancel hdvd
      rw [hdiv] at hm
      exact hface _ (Or.inl rfl) (by omega) (by omega)

theorem isLayeredWalk_iff_isStripWalk {L : ℕ} (hL : 1 ≤ L) (i : ℤ) {u v : Vertex 1}
    (p : (latticeGraph 1).Walk u v) :
    IsLayeredWalk L i (i + 1) p ↔ IsStripWalk (i * L) ((i + 1) * L) p := by
  constructor
  · intro hp d hd
    obtain ⟨hn, hlo, hhi⟩ := hp.1 d hd
    exact (inLayer_iff_mem_stripEdgeSet hL i _).mp ⟨hn, by omega⟩
  · intro hp
    have hs (d : (latticeGraph 1).Dart) (hd : d ∈ p.darts) :
        InLayer L i ⟨d.edge, d.edge_mem⟩ :=
      (inLayer_iff_mem_stripEdgeSet hL i _).mpr (hp d hd)
    refine ⟨fun d hd => ⟨(hs d hd).1, (hs d hd).2.ge, ?_⟩, ?_⟩
    · rw [(hs d hd).2]
      exact lt_add_one i
    · rw [List.pairwise_map]
      exact List.pairwise_of_forall_mem_list fun d hd e he => by
        rw [(hs d hd).2, (hs e he).2]

theorem layeredTime_succ {L : ℕ} (hL : 1 ≤ L) (i : ℤ) (ω : Config 1) (y w : ℤ) :
    layeredTime L i (i + 1) ω y w =
      stripTime (i * L) ((i + 1) * L) ω (cutSite L i y) (cutSite L (i + 1) w) := by
  simp only [layeredTime, stripTime, isLayeredWalk_iff_isStripWalk hL]

theorem IsLayeredWalk.mono {L : ℕ} {i j i' j' : ℤ} {u v : Vertex 1}
    {p : (latticeGraph 1).Walk u v} (hp : IsLayeredWalk L i j p) (hi : i' ≤ i) (hj : j ≤ j') :
    IsLayeredWalk L i' j' p := by
  refine ⟨fun d hd => ?_, hp.2⟩
  obtain ⟨hn, hlo, hhi⟩ := hp.1 d hd
  exact ⟨hn, hi.trans hlo, hhi.trans_le hj⟩

theorem IsLayeredWalk.append {L : ℕ} {i j k : ℤ} {u v w : Vertex 1}
    {p : (latticeGraph 1).Walk u v} {q : (latticeGraph 1).Walk v w}
    (hij : i ≤ j) (hjk : j ≤ k) (hp : IsLayeredWalk L i j p) (hq : IsLayeredWalk L j k q) :
    IsLayeredWalk L i k (p.append q) := by
  refine ⟨fun d hd => ?_, ?_⟩
  · rw [Walk.darts_append, List.mem_append] at hd
    exact hd.elim ((hp.mono le_rfl hjk).1 d) ((hq.mono hij le_rfl).1 d)
  · rw [Walk.darts_append, List.map_append, List.pairwise_append]
    refine ⟨hp.2, hq.2, ?_⟩
    intro a ha b hb
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ha
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hb
    exact ((hp.1 d hd).2.2.trans_le (hq.1 e he).2.1).le

private theorem found_layeredWalk_of_sublist {L : ℕ} {i j : ℤ} {u v x y : Vertex 1}
    {p : (latticeGraph 1).Walk u v} {q : (latticeGraph 1).Walk x y}
    (hp : IsLayeredWalk L i j p) (hq : q.darts.Sublist p.darts) :
    IsLayeredWalk L i j q :=
  ⟨fun d hd => hp.1 d (hq.subset hd), hp.2.sublist (hq.map _)⟩

theorem IsLayeredWalk.takeUntil {L : ℕ} {i j : ℤ} {u v x : Vertex 1}
    {p : (latticeGraph 1).Walk u v} (hp : IsLayeredWalk L i j p) (hx : x ∈ p.support) :
    IsLayeredWalk L i j (p.takeUntil x hx) :=
  found_layeredWalk_of_sublist hp (p.darts_takeUntil_prefix_darts hx).sublist

theorem IsLayeredWalk.dropUntil {L : ℕ} {i j : ℤ} {u v x : Vertex 1}
    {p : (latticeGraph 1).Walk u v} (hp : IsLayeredWalk L i j p) (hx : x ∈ p.support) :
    IsLayeredWalk L i j (p.dropUntil x hx) :=
  found_layeredWalk_of_sublist hp (p.darts_dropUntil_suffix_darts hx).sublist

theorem layeredTime_le_walkCost {L : ℕ} {i j y w : ℤ} (ω : Config 1)
    {p : (latticeGraph 1).Walk (cutSite L i y) (cutSite L j w)} (hp : IsLayeredWalk L i j p) :
    layeredTime L i j ω y w ≤ walkCost ω p :=
  iInf₂_le p hp

private theorem found_layeredWalk_split {L : ℕ} (hL : 1 ≤ L) {i j k : ℤ} {u v : Vertex 1}
    (p : (latticeGraph 1).Walk u v) (hp : IsLayeredWalk L i k p)
    (hu : u.1 ≤ j * L) (hv : j * L < v.1) :
    ∃ (x : Vertex 1) (a : (latticeGraph 1).Walk u x) (b : (latticeGraph 1).Walk x v),
      x.1 = j * L ∧ IsLayeredWalk L i j a ∧ IsLayeredWalk L j k b ∧ a.append b = p := by
  have hpos : 0 < (L : ℤ) := by omega
  induction p with
  | nil => exact (not_lt_of_ge hu hv).elim
  | @cons u z v h p ih =>
    let d : (latticeGraph 1).Dart := ⟨(u, z), h⟩
    have hd : d ∈ (p.cons h).darts := List.mem_cons_self
    have htail : p.darts.Sublist (p.cons h).darts := List.sublist_cons_self d p.darts
    have hpair := hp.2
    rw [Walk.darts_cons, List.map_cons, List.pairwise_cons] at hpair
    by_cases hj : j ≤ layerOf L ⟨d.edge, d.edge_mem⟩
    · have hmin : j * L ≤ min u.1 z.1 := (Int.le_ediv_iff_mul_le hpos).mp hj
      refine ⟨u, .nil, p.cons h, by omega, by simp [IsLayeredWalk], ⟨?_, hp.2⟩, rfl⟩
      intro e he
      obtain ⟨hn, _, hhi⟩ := hp.1 e he
      refine ⟨hn, ?_, hhi⟩
      rw [Walk.darts_cons, List.mem_cons] at he
      rcases he with rfl | he
      · exact hj
      · exact hj.trans (hpair.1 _ (List.mem_map_of_mem he))
    · have hmin : min u.1 z.1 < j * L :=
        (Int.ediv_lt_iff_lt_mul hpos).mp (lt_of_not_ge hj)
      have hz : z.1 ≤ j * L := by
        have := (found_adj_column_bounds h).2
        omega
      obtain ⟨x, a, b, hx, ha, hb, hab⟩ :=
        ih (found_layeredWalk_of_sublist hp htail) hz hv
      refine ⟨x, a.cons h, b, hx, ⟨?_, ?_⟩, hb, ?_⟩
      · intro e he
        rw [Walk.darts_cons, List.mem_cons] at he
        rcases he with rfl | he
        · exact ⟨(hp.1 d hd).1, (hp.1 d hd).2.1, lt_of_not_ge hj⟩
        · exact ha.1 e he
      · rw [Walk.darts_cons, List.map_cons, List.pairwise_cons]
        refine ⟨fun l hl => ?_, ha.2⟩
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hl
        have hep : e ∈ p.darts := by
          rw [← hab, Walk.darts_append]
          exact List.mem_append_left _ he
        exact hpair.1 _ (List.mem_map_of_mem hep)
      · change (a.append b).cons h = p.cons h
        rw [hab]

/-- Splitting a layered walk at the start of its first dart in layer `j` or later. -/
theorem layeredTime_eq_iInf_add {L : ℕ} (hL : 1 ≤ L) {i j k : ℤ} (hij : i < j) (hjk : j < k)
    (ω : Config 1) (y w : ℤ) :
    layeredTime L i k ω y w = ⨅ x : ℤ, layeredTime L i j ω y x + layeredTime L j k ω x w := by
  apply le_antisymm
  · apply le_iInf
    intro x
    simp only [layeredTime, ENNReal.iInf_add]
    simp only [ENNReal.add_iInf]
    refine le_iInf₂ fun p hp => le_iInf₂ fun q hq => ?_
    have hc := layeredTime_le_walkCost ω (IsLayeredWalk.append hij.le hjk.le hp hq)
    rw [walkCost_append, ENNReal.coe_add] at hc
    exact hc
  · refine le_iInf₂ fun p hp => ?_
    have hpos : 0 < (L : ℤ) := by omega
    obtain ⟨x, a, b, hx, ha, hb, hab⟩ := found_layeredWalk_split hL p hp
      (mul_le_mul_of_nonneg_right hij.le hpos.le) (mul_lt_mul_of_pos_right hjk hpos)
    obtain ⟨c, x⟩ := x
    change c = j * L at hx
    subst c
    have hx : cutSite L j (x 0) = (j * L, x) := by
      apply Prod.ext
      · rfl
      · funext t
        rw [Subsingleton.elim t 0]
        rfl
    revert a b
    rw [← hx]
    intro a b ha hb hab
    rw [← hab, walkCost_append, ENNReal.coe_add]
    exact (iInf_le _ (x 0)).trans
      (add_le_add (layeredTime_le_walkCost ω ha) (layeredTime_le_walkCost ω hb))

theorem lexCost_append (ω σ : Config 1) {u v w : Vertex 1} (p : (latticeGraph 1).Walk u v)
    (q : (latticeGraph 1).Walk v w) :
    ofLex (lexCost ω σ (p.append q)) = ofLex (lexCost ω σ p) + ofLex (lexCost ω σ q) := by
  simp only [lexCost, ofLex_toLex, walkCost_append, NNReal.coe_add, Prod.mk_add_mk]

end FPPCurvature
