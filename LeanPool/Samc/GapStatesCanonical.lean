/-
Copyright (c) 2026 Jason Cantarella and Seth Nelson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Cantarella and Seth Nelson
-/

/-
Modified from designbynumbers/samc-lean for Lean Pool.
The original MIT copyright and permission notice follows.

MIT License

Copyright (c) 2026 Jason Cantarella and Seth Nelson

Permission is hereby granted, free of charge, to any person obtaining a copy of this
software and associated documentation files (the "Software"), to deal in the Software
without restriction, including without limitation the rights to use, copy, modify, merge,
publish, distribute, sublicense, and/or sell copies of the Software, and to permit persons
to whom the Software is furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all copies or
substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED,
INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR
PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE
FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR
OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER
DEALINGS IN THE SOFTWARE.
-/

module

public import LeanPool.Samc.GapStatesGather

/-! Bring the remaining gaps across the leaf's transfer edge, then gather
both states onto the same alternating target. -/

@[expose] public section
noncomputable section
namespace Samc.GapStates
open SimpleGraph
universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable

/-- If m<k gaps exhaust C, at least one gap lies outside C. -/
lemma exists_gap_outside {G T : SimpleGraph V} {k m : ℕ}
    {D : Finset (Sym2 V)} (hD : IsGapSet G T k D)
    {C : T.ConnectedComponent} {x : V} (O : CycleOrder T C x)
    (hm : m < k) (hlen : 2 * m < O.path.length)
    (hgathered : ∀ e ∈ D, CycleEdge T C e → e ∈ placed O.path m) :
    ∃ e ∈ D, ¬ CycleEdge T C e := by
  have hcard : (placed O.path m).card < D.card := by
    rw [placed_card O.simple (by omega), hD.2.1]
    exact hm
  obtain ⟨e, he, hn⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  exact ⟨e, he, fun hC => hn (hgathered e he hC)⟩

attribute [-instance] SimpleGraph.instDecidableMemSupp in
lemma outside_count_positive {G T : SimpleGraph V} {k : ℕ}
    {D : Finset (Sym2 V)} (hD : IsGapSet G T k D) (C : T.ConnectedComponent)
    (hex : ∃ e ∈ D, ¬ CycleEdge T C e) :
    0 < (missingEdges (T.induce C.suppᶜ) ((removeEdges T D).induce C.suppᶜ)).card := by
  obtain ⟨e, he, hn⟩ := hex
  induction e using Sym2.ind with
  | _ a b =>
    have hab : T.Adj a b := hD.1 he
    have ha : a ∉ C.supp := fun ha => hn (Samc.cycleEdge_of_adj C ha hab)
    have hb : b ∉ C.supp := fun hb => ha ((C.mem_supp_congr_adj hab).mpr hb)
    apply Finset.card_pos.mpr
    refine ⟨s((⟨a, ha⟩ : ↥(C.suppᶜ)), (⟨b, hb⟩ : ↥(C.suppᶜ))), ?_⟩
    exact (mem_missingEdges_induce hD C.suppᶜ _).mpr he

/-- Equality of the states restricted to C preserves all its gap memberships. -/
lemma cycle_gaps_same {G T : SimpleGraph V} {k : ℕ}
    {D E : Finset (Sym2 V)} (_hD : IsGapSet G T k D) (_hE : IsGapSet G T k E)
    (C : T.ConnectedComponent)
    (hsame : (removeEdges T E).induce C.supp = (removeEdges T D).induce C.supp)
    {e : Sym2 V} (he : CycleEdge T C e) : e ∈ E ↔ e ∈ D := by
  induction e using Sym2.ind with
  | _ a b =>
    have ha : a ∈ C.supp := he.2 a (by simp)
    have hb : b ∈ C.supp := he.2 b (by simp)
    have heq := congrArg (fun H : SimpleGraph C.supp => H.Adj ⟨a, ha⟩ ⟨b, hb⟩) hsame
    have hadj : T.Adj a b := he.1
    simp only [SimpleGraph.induce_adj, removeEdges, SimpleGraph.deleteEdges_adj,
      Finset.mem_coe, hadj, true_and] at heq
    exact not_iff_not.mp (Iff.of_eq heq)

attribute [-instance] SimpleGraph.instDecidableMemSupp in
/-- Apply 2.7 outside C if necessary to put a gap at y, retaining all gaps
already placed on C. An already incident gap needs no such application. -/
lemma gap_to_transfer_source {G T : SimpleGraph V} {k : ℕ}
    (hsetup : StandingHypotheses G T k)
    (D : Finset (Sym2 V)) (hD : IsGapSet G T k D)
    (C : T.ConnectedComponent) (y : V) (hy : y ∉ C.supp)
    (hconn : (G.induce C.suppᶜ).Connected)
    (hex : ∃ e ∈ D, ¬ CycleEdge T C e) :
    ∃ (E : Finset (Sym2 V)) (w : V), IsGapSet G T k E ∧ s(w, y) ∈ E ∧
      BySwaps G k (removeEdges T D) (removeEdges T E) ∧
      (∀ e, CycleEdge T C e → (e ∈ E ↔ e ∈ D)) := by
  by_cases hincident : ∃ w, s(w, y) ∈ D
  · obtain ⟨w, hw⟩ := hincident
    exact ⟨D, w, hD, hw, .refl, fun _ _ => Iff.rfl⟩
  obtain ⟨w, hyw⟩ := (T.degree_pos_iff_exists_adj y).mp (by rw [hsetup.factor.2]; omega)
  have hw : w ∉ C.supp := fun hw => hy ((C.mem_supp_congr_adj hyw).mpr hw)
  have hocc : (removeEdges T D).Adj y w := by
    refine SimpleGraph.deleteEdges_adj.mpr ⟨hyw, ?_⟩
    intro h
    exact hincident ⟨w, by simpa only [Sym2.eq_swap, Finset.mem_coe] using h⟩
  obtain ⟨E, hE, hgap, hr, hs⟩ := move_gap_outside_cycle hsetup D hD C hconn
    (outside_count_positive hD C hex) ⟨y, hy⟩ ⟨w, hw⟩ hocc
  exact ⟨E, w, hE, by simpa only [Sym2.eq_swap] using hgap, hr,
    fun _ he => cycle_gaps_same hD hE C hs he⟩

attribute [-instance] SimpleGraph.instDecidableMemSupp in
/-- When C is gathered but m<k, bring a gap to y in the complement and
perform the paper's exact transfer to eₙ. All placed gaps survive. -/
lemma import_gap_to_leaf {G T : SimpleGraph V} {k m : ℕ}
    (hsetup : StandingHypotheses G T k)
    (D : Finset (Sym2 V)) (hD : IsGapSet G T k D)
    {C : T.ConnectedComponent} {x : V} (O : CycleOrder T C x)
    (hm : m < k) (hplaced : placed O.path m ⊆ D)
    (hgathered : ∀ e ∈ D, CycleEdge T C e → e ∈ placed O.path m)
    (y : V) (hy : y ∉ C.supp) (hxy : G.Adj x y)
    (hconn : (G.induce C.suppᶜ).Connected) :
    ∃ E, IsGapSet G T k E ∧ BySwaps G k (removeEdges T D) (removeEdges T E) ∧
      placed O.path m ⊆ E ∧ ∃ e ∈ (O.path.drop (2 * m)).edgeSet, e ∈ E := by
  have hn := O.room hsetup.long_cycles
  have hlength := O.length_eq
  have hlen : 2 * m < O.path.length := by omega
  have hex := exists_gap_outside hD O hm hlen hgathered
  obtain ⟨E, w, hE, hwy, hDE, hsame⟩ :=
    gap_to_transfer_source hsetup D hD C y hy hconn hex
  have hgatheredE : ∀ e ∈ E, CycleEdge T C e → e ∈ placed O.path m := by
    intro e he hC
    exact hgathered e ((hsame e hC).mp he) hC
  have hplacedE : placed O.path m ⊆ E := by
    intro e he
    obtain ⟨i, hi, rfl⟩ := (mem_placed _ _ _).mp he
    exact (hsame _ (O.edge_mem (by omega))).mpr
      (hplaced ((mem_placed _ _ _).mpr ⟨i, hi, rfl⟩))
  let c := O.path.getVert (O.path.length - 1)
  have hc : (removeEdges T E).degree c = 2 :=
    O.degree_two_after_placed hsetup.factor hE hlen hgatheredE (by omega) (by omega)
  have hx : (removeEdges T E).degree x = 2 := by
    have hd := O.degree_two_after_placed hsetup.factor hE hlen hgatheredE
      (j := O.path.length) (by omega) le_rfl
    exact O.path.getVert_length ▸ hd
  have hcxT : T.Adj c x := by
    have h := O.path.adj_getVert_succ (show O.path.length - 1 < O.path.length by omega)
    simpa [c, Nat.sub_add_cancel (by omega : 1 ≤ O.path.length)] using h
  have hcx : (removeEdges T E).Adj c x :=
    Samc.factor_edges_occupied_at_degree_two hsetup.factor
      (show removeEdges T E ≤ T from fun _ _ h ↦ h.1) hc hcxT
  have hxC : x ∈ C.supp := by simpa using O.vertex_mem O.path.length
  have htransfer : TransferEdge G T y x := ⟨hxy.symm, by
    intro heq
    exact hy (heq.trans hxC)⟩
  obtain ⟨E', hE', hr, _, hedges⟩ := transfer_gapSet hsetup.factor E hE hwy hcx hc hx htransfer
  have hnew : s(c, x) ∈ E' := by
    change s(c, x) ∈ (E' : Set (Sym2 V))
    rw [hedges]
    exact Or.inr rfl
  refine ⟨E', hE', hDE.trans hr, ?_, ?_⟩
  · intro e he
    change e ∈ (E' : Set (Sym2 V))
    rw [hedges]
    refine Or.inl ⟨hplacedE he, ?_⟩
    intro heq
    have hC : CycleEdge T C e := by
      obtain ⟨i, hi, rfl⟩ := (mem_placed _ _ _).mp he
      exact O.edge_mem (by omega)
    have hyC := hC.2 y (by rw [show e = s(w, y) from heq]; simp)
    exact hy hyC
  · refine ⟨s(c, x), ?_, hnew⟩
    have he := edgeAt_mem (O.path.drop (2 * m))
      (i := O.path.length - 1 - 2 * m) (by rw [Walk.drop_length]; omega)
    rw [edgeAt_drop, show 2 * m + (O.path.length - 1 - 2 * m) = O.path.length - 1 by omega] at he
    simpa [edgeAt, c, Nat.sub_add_cancel (by omega : 1 ≤ O.path.length)] using he

/-- One-cycle hosts require no transfer. In other hosts the chosen leaf
comes with a connected complement and an actual transfer edge. -/
def LeafAccess {G T : SimpleGraph V} (C : T.ConnectedComponent) (x : V) : Prop :=
  (∀ v, v ∈ C.supp) ∨
    ∃ y, y ∉ C.supp ∧ G.Adj x y ∧ (G.induce C.suppᶜ).Connected

attribute [-instance] SimpleGraph.instDecidableMemSupp in
lemma gather_advance {G T : SimpleGraph V} {k m : ℕ}
    (hsetup : StandingHypotheses G T k)
    (D : Finset (Sym2 V)) (hD : IsGapSet G T k D)
    {C : T.ConnectedComponent} {x : V} (O : CycleOrder T C x)
    (haccess : LeafAccess (G := G) C x)
    (hm : 0 < m) (hmk : m < k) (hplaced : placed O.path m ⊆ D) :
    ∃ E, IsGapSet G T k E ∧ BySwaps G k (removeEdges T D) (removeEdges T E) ∧
      placed O.path (m + 1) ⊆ E := by
  have hn := O.room hsetup.long_cycles
  have hlen : 2 * m < O.path.length := by have := O.length_eq; omega
  by_cases hex : ∃ e ∈ (O.path.drop (2 * m)).edgeSet, e ∈ D
  · exact gather_next hsetup.factor D hD O.path O.simple hm hlen hplaced hex
  have hnone : ∀ e ∈ (O.path.drop (2 * m)).edgeSet, e ∉ D := by simpa using hex
  have hgathered := O.gaps_gathered hsetup.factor hD hm hlen hplaced hnone
  rcases haccess with hall | ⟨y, hy, hxy, hconn⟩
  · obtain ⟨e, he, hnC⟩ := exists_gap_outside hD O hmk hlen hgathered
    exact (hnC ⟨hD.1 he, fun v _ => hall v⟩).elim
  · obtain ⟨E, hE, hr, hplacedE, hexE⟩ :=
      import_gap_to_leaf hsetup D hD O hmk hplaced hgathered y hy hxy hconn
    obtain ⟨E', hE', hr', hplaced'⟩ :=
      gather_next hsetup.factor E hE O.path O.simple hm hlen hplacedE hexE
    exact ⟨E', hE', hr.trans hr', hplaced'⟩

/-- First placement uses 2.7; later placements use the gathering/transfer
step above. The cardinality k identifies the final gap set with the fixed
target, so its admissibility follows from the constructed state. -/
lemma reach_canonical {G T : SimpleGraph V} {k : ℕ}
    (hsetup : StandingHypotheses G T k)
    (D : Finset (Sym2 V)) (hD : IsGapSet G T k D)
    {C : T.ConnectedComponent} {x : V} (O : CycleOrder T C x)
    (haccess : LeafAccess (G := G) C x) :
    IsGapSet G T k (placed O.path k) ∧
      BySwaps G k (removeEdges T D) (removeEdges T (placed O.path k)) := by
  have hn := O.room hsetup.long_cycles
  have hlength := O.length_eq
  have hroom : 2 * k < Fintype.card V :=
    lt_of_lt_of_le (hsetup.long_cycles C) (by
      simpa only [Nat.card_eq_fintype_card] using
        Nat.card_le_card_of_injective (fun v : C.supp => (v : V)) Subtype.val_injective)
  -- If C starts gap-free, perform the m=0 transfer before the first placement.
  have hseed : ∃ B, IsGapSet G T k B ∧
      BySwaps G k (removeEdges T D) (removeEdges T B) ∧
      ∃ e ∈ B, CycleEdge T C e := by
    by_cases hgap : ∃ e ∈ D, CycleEdge T C e
    · exact ⟨D, hD, .refl, hgap⟩
    have hgathered : ∀ e ∈ D, CycleEdge T C e → e ∈ placed O.path 0 := by
      intro e he hC
      exact (hgap ⟨e, he, hC⟩).elim
    rcases haccess with hall | ⟨y, hy, hxy, hconn⟩
    · obtain ⟨e, he⟩ := Finset.card_pos.mp (by rw [hD.2.1]; exact hsetup.positive)
      exact (hgap ⟨e, he, hD.1 he, fun v _ => hall v⟩).elim
    · obtain ⟨B, hB, hr, _, e, he, heB⟩ := import_gap_to_leaf hsetup D hD O
        (m := 0) hsetup.positive (by simp [placed]) hgathered y hy hxy hconn
      refine ⟨B, hB, hr, e, heB, (O.edges_eq e).mpr (Or.inl ?_)⟩
      simpa using he
  obtain ⟨B, hB, hDB, _⟩ := hseed
  have hfirst : ∃ E, IsGapSet G T k E ∧
      BySwaps G k (removeEdges T D) (removeEdges T E) ∧ placed O.path 1 ⊆ E := by
    by_cases hf : edgeAt O.path 0 ∈ B
    · exact ⟨B, hB, hDB, by simpa [placed] using hf⟩
    have hocc : Occupied (removeEdges T B) (edgeAt O.path 0) := by
      change _ ∈ (removeEdges T B).edgeSet
      rw [removeEdges, SimpleGraph.edgeSet_deleteEdges]
      exact ⟨(O.edge_mem (by omega)).1, hf⟩
    obtain ⟨E, hE, he, hr⟩ := lem_edge_swaps G T k hsetup.positive hsetup.connected
      hsetup.bipartite hsetup.factor hroom B hB (removeEdges T B) rfl (edgeAt O.path 0) hocc
    exact ⟨E, hE, hDB.trans hr, by simpa [placed] using he⟩
  have hall : ∀ m, 1 ≤ m → m ≤ k → ∃ E, IsGapSet G T k E ∧
      BySwaps G k (removeEdges T D) (removeEdges T E) ∧ placed O.path m ⊆ E := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => intro _; exact hfirst
    | succ m hm ih =>
      intro hmk
      obtain ⟨E, hE, hr, hp⟩ := ih (by omega)
      obtain ⟨E', hE', hr', hp'⟩ := gather_advance hsetup E hE O haccess (by omega) (by omega) hp
      exact ⟨E', hE', hr.trans hr', hp'⟩
  obtain ⟨E, hE, hr, hp⟩ := hall k hsetup.positive le_rfl
  have heq : placed O.path k = E := Finset.eq_of_subset_of_card_le hp (by
    rw [placed_card O.simple (by omega), hE.2.1])
  rw [heq]
  exact ⟨hE, hr⟩

end Samc.GapStates
