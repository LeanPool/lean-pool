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

public import LeanPool.Samc.GapStatesCycles
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-! The ordering e₁,f₁,…,eₙ,fₙ in Lemma 2.9.  Cutting off fₙ leaves
an odd-length simple path whose last vertex is the transfer vertex x. -/

@[expose] public section
noncomputable section
namespace Samc.GapStates
open SimpleGraph
universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable

/-- The edge in position i of a walk (used only for i below its length). -/
def edgeAt {T : SimpleGraph V} {a b : V} (P : T.Walk a b) (i : ℕ) : Sym2 V :=
  s(P.getVert i, P.getVert (i + 1))

omit [Fintype V] in
lemma edgeAt_mem {T : SimpleGraph V} {a b : V} (P : T.Walk a b)
    {i : ℕ} (hi : i < P.length) : edgeAt P i ∈ P.edgeSet := by
  change edgeAt P i ∈ P.edges
  unfold edgeAt
  rw [← Walk.getElem_edges (p := P) (i := i) (by simpa using hi)]
  exact List.getElem_mem _

omit [Fintype V] in
lemma edgeAt_adj {T : SimpleGraph V} {a b : V} (P : T.Walk a b)
    {i : ℕ} (hi : i < P.length) : T.Adj (P.getVert i) (P.getVert (i + 1)) :=
  P.adj_getVert_succ hi

omit [Fintype V] in
lemma edgeAt_injective {T : SimpleGraph V} {a b : V} {P : T.Walk a b}
    (hp : P.IsPath) {i j : ℕ} (hi : i < P.length) (hj : j < P.length)
    (h : edgeAt P i = edgeAt P j) : i = j := by
  have he : P.edges[i]'(by simpa using hi) = P.edges[j]'(by simpa using hj) := by
    simpa only [Walk.getElem_edges, edgeAt] using h
  exact (List.Nodup.getElem_inj_iff hp.isTrail.edges_nodup).mp he

omit [Fintype V] in
lemma edgeAt_drop {T : SimpleGraph V} {a b : V} (P : T.Walk a b) (i j : ℕ) :
    edgeAt (P.drop i) j = edgeAt P (i + j) := by
  simp only [edgeAt, Walk.drop_getVert, Nat.add_assoc]

omit [Fintype V] in
lemma mem_edges_index {T : SimpleGraph V} {a b : V} (P : T.Walk a b)
    {e : Sym2 V} (he : e ∈ P.edgeSet) : ∃ i < P.length, e = edgeAt P i := by
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp he
  exact ⟨i, by simpa using hi, by simpa only [Walk.getElem_edges, edgeAt] using he.symm⟩

omit [Fintype V] in
lemma edgeAt_not_mem_drop {T : SimpleGraph V} {a b : V} {P : T.Walk a b}
    (hp : P.IsPath) {i j : ℕ} (hi : i < P.length) (hij : i < j) :
    edgeAt P i ∉ (P.drop j).edgeSet := by
  intro he
  obtain ⟨r, hr, he⟩ := mem_edges_index (P.drop j) he
  rw [edgeAt_drop] at he
  have hl := Walk.drop_length P j
  have hinj := edgeAt_injective hp hi (show j + r < P.length by omega) he
  omega

/-- The first m alternating edges, namely the paper's {e₁,…,e_m}. -/
def placed {T : SimpleGraph V} {a b : V} (P : T.Walk a b) (m : ℕ) :
    Finset (Sym2 V) := (Finset.range m).image (fun i => edgeAt P (2 * i))

omit [Fintype V] in
lemma mem_placed {T : SimpleGraph V} {a b : V} (P : T.Walk a b) (m : ℕ)
    (e : Sym2 V) : e ∈ placed P m ↔ ∃ i < m, edgeAt P (2 * i) = e := by
  simp only [placed, Finset.mem_image, Finset.mem_range]

omit [Fintype V] in
lemma placed_card {T : SimpleGraph V} {a b : V} {P : T.Walk a b}
    (hp : P.IsPath) {m : ℕ} (hm : 2 * m ≤ P.length + 1) : (placed P m).card = m := by
  rw [placed, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj he
  have hi' := Finset.mem_range.mp hi
  have hj' := Finset.mem_range.mp hj
  have := edgeAt_injective hp (by omega : 2 * i < P.length)
    (by omega : 2 * j < P.length) he
  omega

omit [Fintype V] in
lemma placed_succ {T : SimpleGraph V} {a b : V} (P : T.Walk a b) (m : ℕ) :
    placed P (m + 1) = insert (edgeAt P (2 * m)) (placed P m) := by
  simp [placed, Finset.range_add_one, Finset.image_insert]

/-- A leaf-cycle ordering, chosen independently of the input gap set. -/
structure CycleOrder (T : SimpleGraph V) (C : T.ConnectedComponent) (x : V) where
  /-- The vertex joined to the transfer vertex by the closing edge. -/
  start : V
  /-- The simple path traversing the cycle with its closing edge removed. -/
  path : T.Walk start x
  simple : path.IsPath
  closing : T.Adj x start
  /-- Half the cycle length, which is even by bipartiteness. -/
  n : ℕ
  length_eq : path.length + 1 = 2 * n
  support_eq : {v | v ∈ path.support} = C.supp
  edges_eq : ∀ e, CycleEdge T C e ↔ e ∈ path.edgeSet ∨ e = s(x, start)

lemma exists_cycle_order {G T : SimpleGraph V} (hT : IsTwoFactor G T)
    (hbip : G.IsBipartite) (C : T.ConnectedComponent) (x : V) (hx : x ∈ C.supp) :
    Nonempty (CycleOrder T C x) := by
  have hcycles : T.IsCycles := by
    intro v _
    rw [T.ncard_neighborSet, hT.2]
  have hn : (T.neighborSet x).Nonempty := by
    rw [← Set.ncard_pos (Set.toFinite _), T.ncard_neighborSet, hT.2]
    omega
  obtain ⟨W, hW, hverts⟩ :=
    hcycles.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp hx hn
  have hnot : ¬ W.Nil := hW.not_nil
  have heven : Even W.length := by
    simpa using (isBipartite_iff_forall_walk_even_length.mp hbip) x (W.mapLe hT.1)
  obtain ⟨n, hn⟩ := heven
  have hs : {v | v ∈ W.tail.support} = C.supp := by
    ext v
    rw [← hverts, Walk.mem_verts_toSubgraph]
    conv_rhs => rw [← W.cons_tail_eq hnot, Walk.support_cons, List.mem_cons]
    change (v ∈ W.tail.support) ↔ _
    constructor
    · exact Or.inr
    · rintro (rfl | h)
      · exact W.tail.end_mem_support
      · exact h
  refine ⟨⟨W.snd, W.tail, hW.isPath_tail, W.adj_snd hnot, n,
    (W.length_tail_add_one hnot).trans (by omega), hs, ?_⟩⟩
  intro e
  have hwhole : CycleEdge T C e ↔ e ∈ W.edgeSet := by
    induction e using Sym2.ind with
    | _ v w =>
      constructor
      · intro he
        have hv : v ∈ W.toSubgraph.verts := hverts ▸ he.2 v (by simp)
        exact Walk.adj_toSubgraph_iff_mem_edges.mp
          ((hW.adj_toSubgraph_iff_of_isCycles hcycles hv w).mpr he.1)
      · intro he
        exact ⟨W.edges_subset_edgeSet he, by
          intro z hz
          have hz' : z ∈ W.support := by
            rcases (show z = v ∨ z = w by simpa using hz) with rfl | rfl
            · exact W.fst_mem_support_of_mem_edges he
            · exact W.snd_mem_support_of_mem_edges he
          rwa [← Walk.mem_verts_toSubgraph, hverts] at hz'⟩
  rw [hwhole]
  conv_lhs => rw [← W.cons_tail_eq hnot]
  change (e ∈ s(x, W.snd) :: W.tail.edges) ↔ _
  simp only [List.mem_cons, or_comm, Walk.edgeSet, Set.mem_ofPred_eq]

omit [Fintype V] in
lemma CycleOrder.room [Finite V] {T : SimpleGraph V} {k : ℕ}
    (hlong : LongCycles T k) {C : T.ConnectedComponent} {x : V}
    (O : CycleOrder T C x) : k < O.n := by
  let := Fintype.ofFinite V
  have hcard : Nat.card C.supp = O.path.length + 1 := by
    rw [← O.support_eq, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have heq : Finset.univ.filter (fun v => v ∈ O.path.support) = O.path.support.toFinset := by
      ext v
      simp
    change (Finset.univ.filter (fun v => v ∈ O.path.support)).card = _
    rw [heq, List.toFinset_card_of_nodup O.simple.support_nodup, Walk.length_support]
  have hl := hlong C
  rw [hcard, O.length_eq] at hl
  omega

/-- Two distinct neighbors exhaust a degree-two vertex. -/
lemma factor_neighbors {G T : SimpleGraph V} (hT : IsTwoFactor G T)
    {a b c : V} (hab : T.Adj a b) (hac : T.Adj a c) (hbc : b ≠ c) :
    ∀ w, T.Adj a w → w = b ∨ w = c := by
  have hs : ({b, c} : Finset V) ⊆ T.neighborFinset a := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · simpa using hab
    · simpa using hac
  have heq : ({b, c} : Finset V) = T.neighborFinset a :=
    Finset.eq_of_subset_of_card_le hs (by simp [hbc, hT.2])
  intro w hw
  have hw' : w ∈ ({b, c} : Finset V) := heq ▸ (show w ∈ T.neighborFinset a by simpa using hw)
  simpa using hw'

/-- Gaps in an admissible deleted-factor state cannot share an endpoint. -/
lemma occupied_next_to_gap {G T : SimpleGraph V} {k : ℕ}
    (hT : IsTwoFactor G T) {D : Finset (Sym2 V)} (hD : IsGapSet G T k D)
    {a b c : V} (hab : s(a, b) ∈ D) (hac : T.Adj a c) (hbc : b ≠ c) :
    (removeEdges T D).Adj a c := by
  have hd := hD.2.2.2.1 a
  obtain ⟨w, hw⟩ := ((removeEdges T D).degree_pos_iff_exists_adj a).mp (by omega)
  have hn : w ≠ b := by
    rintro rfl
    exact ((SimpleGraph.deleteEdges_adj.mp hw).2) hab
  have he := factor_neighbors hT (hD.1 hab) hac hbc w hw.1
  rcases he with he | rfl
  · exact (hn he).elim
  · exact hw

lemma occupied_after_gap {G T : SimpleGraph V} {k : ℕ}
    (hT : IsTwoFactor G T) {D : Finset (Sym2 V)} (hD : IsGapSet G T k D)
    {a b : V} {P : T.Walk a b} (hp : P.IsPath) {i : ℕ}
    (hi : i + 1 < P.length) (hgap : edgeAt P i ∈ D) :
    Occupied (removeEdges T D) (edgeAt P (i + 1)) := by
  apply occupied_next_to_gap hT hD (a := P.getVert (i + 1))
    (b := P.getVert i) (by simpa only [edgeAt, Sym2.eq_swap] using hgap)
    (P.adj_getVert_succ hi)
  intro he
  have := hp.getVert_injOn (by change i ≤ P.length; omega)
    (by change i + 1 + 1 ≤ P.length; omega) he
  omega

omit [Fintype V] in
lemma CycleOrder.vertex_mem {T : SimpleGraph V} {C : T.ConnectedComponent} {x : V}
    (O : CycleOrder T C x) (i : ℕ) : O.path.getVert i ∈ C.supp := by
  rw [← O.support_eq]
  exact O.path.getVert_mem_support i

omit [Fintype V] in
lemma CycleOrder.edge_mem {T : SimpleGraph V} {C : T.ConnectedComponent} {x : V}
    (O : CycleOrder T C x) {i : ℕ} (hi : i < O.path.length) :
    CycleEdge T C (edgeAt O.path i) := by
  exact (O.edges_eq _).mpr (Or.inl (edgeAt_mem _ hi))

lemma CycleOrder.closing_occupied {G T : SimpleGraph V} {k : ℕ}
    (hT : IsTwoFactor G T) {D : Finset (Sym2 V)} (hD : IsGapSet G T k D)
    {C : T.ConnectedComponent} {x : V} (O : CycleOrder T C x)
    (hlen : 1 < O.path.length) (hgap : edgeAt O.path 0 ∈ D) :
    (removeEdges T D).Adj x O.start := by
  have hg : s(O.start, O.path.getVert 1) ∈ D := by
    simpa [edgeAt] using hgap
  apply Adj.symm
  apply occupied_next_to_gap hT hD hg O.closing.symm
  intro he
  have := O.simple.getVert_injOn (by change 1 ≤ O.path.length; omega)
    (show O.path.length ≤ O.path.length from le_rfl)
    (by simpa using he)
  omega

/-- If no further gap occurs on the unprocessed suffix, the gaps on C are
exactly among the already placed alternating edges. -/
lemma CycleOrder.gaps_gathered {G T : SimpleGraph V} {k m : ℕ}
    (hT : IsTwoFactor G T) {D : Finset (Sym2 V)} (hD : IsGapSet G T k D)
    {C : T.ConnectedComponent} {x : V} (O : CycleOrder T C x)
    (hm : 0 < m) (hlen : 2 * m < O.path.length)
    (hplaced : placed O.path m ⊆ D)
    (hnone : ∀ e ∈ (O.path.drop (2 * m)).edgeSet, e ∉ D) :
    ∀ e ∈ D, CycleEdge T C e → e ∈ placed O.path m := by
  have hfirst : edgeAt O.path 0 ∈ D :=
    hplaced ((mem_placed _ _ _).mpr ⟨0, hm, by simp⟩)
  intro e he hC
  rcases (O.edges_eq e).mp hC with hp | rfl
  · obtain ⟨i, hi, rfl⟩ := mem_edges_index O.path hp
    have hib : i < 2 * m := by
      by_contra hn
      have hr : i - 2 * m < (O.path.drop (2 * m)).length := by
        rw [Walk.drop_length]
        omega
      have he' := edgeAt_mem (O.path.drop (2 * m)) hr
      rw [edgeAt_drop, Nat.add_sub_of_le (by omega : 2 * m ≤ i)] at he'
      exact hnone _ he' he
    by_cases heven : i % 2 = 0
    · exact (mem_placed _ _ _).mpr ⟨i / 2, by omega, by congr 1; omega⟩
    · have hprev : edgeAt O.path (i - 1) ∈ D := by
        apply hplaced
        exact (mem_placed _ _ _).mpr ⟨i / 2, by omega, by congr 1; omega⟩
      have hocc := occupied_after_gap hT hD O.simple
        (i := i - 1) (by omega) hprev
      have hieq : i - 1 + 1 = i := by omega
      rw [hieq] at hocc
      exact False.elim ((SimpleGraph.deleteEdges_adj.mp hocc).2 he)
  · exact False.elim ((SimpleGraph.deleteEdges_adj.mp
      (O.closing_occupied hT hD (by omega) hfirst)).2 he)

/-- Once C is gathered, vertices beyond the last placed gap have degree two.
This verifies the paper's three occupied edges at the transfer destination. -/
lemma CycleOrder.degree_two_after_placed {G T : SimpleGraph V} {k m : ℕ}
    (hT : IsTwoFactor G T) {D : Finset (Sym2 V)} (_hD : IsGapSet G T k D)
    {C : T.ConnectedComponent} {x : V} (O : CycleOrder T C x)
    (hlen : 2 * m < O.path.length)
    (hgathered : ∀ e ∈ D, CycleEdge T C e → e ∈ placed O.path m)
    {j : ℕ} (hj : 2 * m ≤ j) (hj' : j ≤ O.path.length) :
    (removeEdges T D).degree (O.path.getVert j) = 2 := by
  have hadj : ∀ w, T.Adj (O.path.getVert j) w → (removeEdges T D).Adj (O.path.getVert j) w := by
    intro w hw
    refine SimpleGraph.deleteEdges_adj.mpr ⟨hw, ?_⟩
    intro hgap
    have hC : CycleEdge T C s(O.path.getVert j, w) := by
      refine ⟨hw, ?_⟩
      intro v hv
      rcases Sym2.mem_iff.mp hv with rfl | rfl
      · exact O.vertex_mem j
      · exact C.mem_supp_of_adj_mem_supp (O.vertex_mem j) hw
    obtain ⟨i, hi, he⟩ := (mem_placed _ _ _).mp (hgathered _ hgap hC)
    have hv : O.path.getVert j ∈ edgeAt O.path (2 * i) := he ▸ (by simp)
    rcases Sym2.mem_iff.mp hv with heq | heq
    · have := O.simple.getVert_injOn hj' (by change 2 * i ≤ O.path.length; omega) heq
      omega
    · have := O.simple.getVert_injOn hj' (by change 2 * i + 1 ≤ O.path.length; omega) heq
      omega
  have heq : (removeEdges T D).neighborFinset (O.path.getVert j) =
      T.neighborFinset (O.path.getVert j) := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset]
    exact ⟨fun h => h.1, hadj w⟩
  change ((removeEdges T D).neighborFinset (O.path.getVert j)).card = _
  rw [heq, SimpleGraph.card_neighborFinset_eq_degree, hT.2]

end Samc.GapStates
