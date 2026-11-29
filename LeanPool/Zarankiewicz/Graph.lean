/-
Copyright (c) 2026 Bibek Nagpal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bibek Nagpal
-/

module

public import LeanPool.Zarankiewicz.Incidence
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Zarankiewicz

/-! # Roman's inequality for the graph-theoretic Zarankiewicz function -/

public section

open Finset

namespace SimpleGraph

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V]
    (G : SimpleGraph (V ⊕ W)) [DecidableRel G.Adj]

/-- Rows incident with column `w`. -/
def columnRows (w : W) : Finset V := univ.filter fun v => G.Adj (.inl v) (.inr w)

/-- Every common-column set of the prescribed row size avoids having `l + 1`
members, since those members would give an explicit forbidden subgraph. -/
theorem card_commonColumns_le {s l : ℕ}
    (hf : (completeBipartiteGraph (Fin s) (Fin (l + 1))).Free G)
    (A : Finset V) (hA : A.card = s) :
    (univ.filter fun w => A ⊆ G.columnRows w).card ≤ l := by
  by_contra! h
  obtain ⟨T, hT, hc⟩ := exists_subset_card_eq (show l + 1 ≤ _ from h)
  apply hf
  apply completeBipartiteGraph_isContained_iff.mpr
  refine ⟨A.map Function.Embedding.inl, T.map Function.Embedding.inr,
    by simpa using hA, by simpa using hc, ?_⟩
  intro x hx y hy
  obtain ⟨v, hv, rfl⟩ := mem_map.mp hx
  obtain ⟨w, hw, rfl⟩ := mem_map.mp hy
  exact (mem_filter.mp ((mem_filter.mp (hT hw)).2 hv)).2

omit [DecidableEq V] in
/-- Summing the sizes of the column neighbourhoods counts every edge once. -/
theorem sum_card_columnRows (hG : G ≤ completeBipartiteGraph V W) :
    ∑ w, (G.columnRows w).card = G.edgeFinset.card := by
  let L := (univ : Finset V).map (Function.Embedding.inl : V ↪ V ⊕ W)
  let R := (univ : Finset W).map (Function.Embedding.inr : W ↪ V ⊕ W)
  have hb := IsBipartiteWith.completeBipartiteGraph V W
  have hb' : G.IsBipartiteWith L R := by
    simpa [L, R] using (show G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) from
      ⟨hb.disjoint, fun {_ _} h => hb.mem_of_adj (hG h)⟩)
  have hd (w : W) : (G.columnRows w).card = G.degree (.inr w) := by
    have he : (G.columnRows w).map Function.Embedding.inl = G.neighborFinset (.inr w) := by
      ext x
      cases x with
      | inl v => simp [columnRows, adj_comm]
      | inr u =>
        have hn : ¬ G.Adj (.inr w) (.inr u) := fun h => by simpa using hG h
        simp [hn]
    simpa using congrArg Finset.card he
  simp_rw [hd]
  convert G.isBipartiteWith_sum_degrees_eq_card_edges' hb' using 1
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro w _
  congr 1

/-- Roman's upper bound, with natural-number arithmetic and no rounding loss.
Taking `k ≥ r` gives positive coefficient on the extremal number. -/
theorem zarankiewicz_roman (m n k r l : ℕ) :
    zarankiewicz m n (r + 1) (l + 1) * k.choose r + n * k.choose (r + 1) ≤
      m.choose (r + 1) * l + n * (k * k.choose r) := by
  classical
  by_cases hz : zarankiewicz m n (r + 1) (l + 1) = 0
  · have h := Nat.mul_le_mul_left n (Zarankiewicz.choose_support 0 k r)
    simp at h
    simpa [hz] using h.trans (Nat.le_add_left _ _)
  · obtain ⟨G, inst, hG, hf, he⟩ :=
      (lt_zarankiewicz_iff (Fintype.card_fin m) (Fintype.card_fin n)
        (Fintype.card_fin (r + 1)) (Fintype.card_fin (l + 1)) _).mp
        (show zarankiewicz m n (r + 1) (l + 1) - 1 < _ by omega)
    have hr := Zarankiewicz.roman G.columnRows k r l (G.card_commonColumns_le hf)
    rw [G.sum_card_columnRows hG, Fintype.card_fin, Fintype.card_fin] at hr
    exact (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega : zarankiewicz m n
      (r + 1) (l + 1) ≤ G.edgeFinset.card)) _).trans hr

end SimpleGraph
