/-
Copyright (c) 2026 Quanyu Tang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang
-/

/- Modified by Lean Pool for integration and the pinned toolchain. -/

module

public import LeanPool.IrregularRegular.Greedy
public import LeanPool.IrregularRegular.Graph
import Mathlib.Tactic

/-! Specialization of greedy selection to actual edges of the regular graph. -/

public section

open Finset
open scoped Sym2

namespace IrregularRegular

/-- The edges blocked by an unordered pair are the union of the incident pools of its endpoints. -/
noncomputable def blockedBy {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : Sym2 V) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun f => ∃ v, v ∈ e ∧ v ∈ f

private theorem blockedBy_mk {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    blockedBy G s(u, v) = G.incidenceFinset u ∪ G.incidenceFinset v := by
  classical
  ext f
  simp only [blockedBy, mem_filter, mem_union, SimpleGraph.incidenceFinset_eq_filter,
    Sym2.mem_iff]
  constructor
  · rintro ⟨hf, w, hw | hw, hwf⟩
    · exact Or.inl ⟨hf, hw ▸ hwf⟩
    · exact Or.inr ⟨hf, hw ▸ hwf⟩
  · rintro (⟨hf, hw⟩ | ⟨hf, hw⟩)
    · exact ⟨hf, u, Or.inl rfl, hw⟩
    · exact ⟨hf, v, Or.inr rfl, hw⟩

/-- At most `2d` edges are blocked by a chosen edge, including the edge itself. -/
theorem card_blockedBy_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hG : G.IsRegularOfDegree d)
    (e : Sym2 V) : (blockedBy G e).card ≤ 2 * d := by
  induction e using Sym2.ind with
  | mk u v =>
    rw [blockedBy_mk]
    calc
      _ ≤ (G.incidenceFinset u).card + (G.incidenceFinset v).card := card_union_le _ _
      _ = 2 * d := by rw [G.card_incidenceFinset_eq_degree, G.card_incidenceFinset_eq_degree,
        hG u, hG v, two_mul]

/-- Choose the requested candidates so that no two selected edges share a vertex. -/
theorem exists_vertex_disjoint_candidates {V T : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hG : G.IsRegularOfDegree d)
    (pool : T → Finset (Sym2 V)) (hsub : ∀ t, pool t ⊆ G.edgeFinset)
    (requests : List T) (hpool : ∀ t ∈ requests, 2 * d * requests.length < (pool t).card) :
    ∃ es : List (Sym2 V), List.Forall₂ (fun t e => e ∈ pool t) requests es ∧
      es.Pairwise (fun e f => ∀ v, v ∈ e → v ∉ f) := by
  classical
  induction requests with
  | nil => exact ⟨[], .nil, .nil⟩
  | cons t ts ih =>
    have hlt : ∀ u ∈ ts, 2 * d * ts.length < (pool u).card := by
      intro u hu
      exact (Nat.mul_le_mul_left _ (by simp)).trans_lt (hpool u (List.mem_cons_of_mem t hu))
    obtain ⟨es, hm, hp⟩ := ih hlt
    have hlen : ts.length = es.length := hm.length_eq
    let used := es.toFinset.biUnion (blockedBy G)
    have hused : used.card ≤ 2 * d * es.length := by
      unfold used
      calc
        _ ≤ es.toFinset.card * (2 * d) := card_biUnion_le_card_mul _ _ _ fun e _ =>
          card_blockedBy_le G hG e
        _ ≤ _ := by
          rw [Nat.mul_comm es.toFinset.card]
          exact Nat.mul_le_mul_left _ (List.toFinset_card_le es)
    have hsmall : used.card < (pool t).card := by
      apply hused.trans_lt
      rw [← hlen]
      exact (Nat.mul_le_mul_left _ (by simp)).trans_lt (hpool t (by simp))
    have hnon : (pool t \ used).Nonempty := by
      rw [← card_pos]
      have h := le_card_sdiff used (pool t)
      omega
    obtain ⟨e, he⟩ := hnon
    obtain ⟨hemem, hefresh⟩ := mem_sdiff.mp he
    refine ⟨e :: es, .cons hemem hm, List.pairwise_cons.mpr ⟨?_, hp⟩⟩
    intro f hf v hv hf'
    exact hefresh (mem_biUnion.mpr ⟨f, List.mem_toFinset.mpr hf,
      mem_filter.mpr ⟨hsub t hemem, v, hf', hv⟩⟩)

end IrregularRegular
