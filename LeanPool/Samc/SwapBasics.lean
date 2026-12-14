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

public import LeanPool.Samc.Defs

/-! # Construction, reversal, and composition of endpoint swaps -/

@[expose] public section

noncomputable section

namespace Samc

open SimpleGraph

universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable

/-- An auxiliary finite neighbor set with its classical decision procedure
fixed in one place; this avoids instance-dependent neighbor enumerations in counts. -/
def countedNeighbors (A : SimpleGraph V) (v : V) : Finset V :=
  Finset.univ.filter (A.Adj v)

@[simp] lemma mem_countedNeighbors (A : SimpleGraph V) (v w : V) :
    w ∈ countedNeighbors A v ↔ A.Adj v w := by simp [countedNeighbors]

lemma card_countedNeighbors (A : SimpleGraph V) (v : V) :
    (countedNeighbors A v).card = A.degree v := by
  apply congrArg Finset.card
  ext w
  simp

lemma countedNeighbors_sdiff (A B : SimpleGraph V) (v : V) :
    countedNeighbors (A \ B) v = countedNeighbors A v \ countedNeighbors B v := by
  ext w
  simp

/-- An endpoint has only one occupied neighbor. -/
lemma Endpoint.unique_neighbor {Γ : SimpleGraph V} {x y z : V}
    (hx : Endpoint Γ x) (hxy : Γ.Adj x y) (hxz : Γ.Adj x z) : y = z := by
  obtain ⟨w, _, hw⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hx
  exact (hw y hxy).trans (hw z hxz).symm

/-- The graph obtained by the edge replacement +xy-yz, before checking degrees. -/
def exchange (Γ : SimpleGraph V) (x y z : V) : SimpleGraph V :=
  Γ.deleteEdges {s(y, z)} ⊔ SimpleGraph.edge x y

omit [Fintype V] in
lemma exchange_edgeSet (Γ : SimpleGraph V) {x y z : V} (hxy : x ≠ y) :
    (exchange Γ x y z).edgeSet = (Γ.edgeSet \ {s(y, z)}) ∪ {s(x, y)} := by
  simp [exchange, SimpleGraph.edgeSet_edge_of_ne hxy]

omit [Fintype V] in
lemma exchange_adj (Γ : SimpleGraph V) {x y z v w : V} (hxy : x ≠ y) :
    (exchange Γ x y z).Adj v w ↔
      (Γ.Adj v w ∧ s(v, w) ≠ s(y, z)) ∨ s(v, w) = s(x, y) := by
  rw [← SimpleGraph.mem_edgeSet, exchange_edgeSet Γ hxy]
  simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff, SimpleGraph.mem_edgeSet]

/-- The acting endpoint gains its new neighbor. -/
lemma exchange_neighbors_x (Γ : SimpleGraph V) {x y z : V}
    (hxy : x ≠ y) (hxz : x ≠ z) :
    (exchange Γ x y z).neighborFinset x = insert y (Γ.neighborFinset x) := by
  ext w
  simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert]
  rw [exchange_adj Γ hxy]
  simp only [Sym2.eq_iff]
  simp_all [or_comm]

/-- At the pivot, the old neighbor is replaced by the acting endpoint. -/
lemma exchange_neighbors_y (Γ : SimpleGraph V) {x y z : V}
    (hxy : x ≠ y) (hyz : y ≠ z) :
    (exchange Γ x y z).neighborFinset y = insert x ((Γ.neighborFinset y).erase z) := by
  ext w
  simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_erase]
  rw [exchange_adj Γ hxy]
  simp only [Sym2.eq_iff]
  simp [Ne.symm hxy, hyz, and_comm, or_comm]

/-- The far end of the deleted edge loses the pivot. -/
lemma exchange_neighbors_z (Γ : SimpleGraph V) {x y z : V}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    (exchange Γ x y z).neighborFinset z = (Γ.neighborFinset z).erase y := by
  ext w
  simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase]
  rw [exchange_adj Γ hxy]
  simp only [Sym2.eq_iff]
  simp_all [and_comm, or_comm, ne_comm]

lemma exchange_neighbors_other (Γ : SimpleGraph V) {x y z v : V}
    (hxy : x ≠ y) (hvx : v ≠ x) (hvy : v ≠ y) (hvz : v ≠ z) :
    (exchange Γ x y z).neighborFinset v = Γ.neighborFinset v := by
  ext w
  simp only [SimpleGraph.mem_neighborFinset]
  rw [exchange_adj Γ hxy]
  simp only [Sym2.eq_iff]
  simp_all [or_comm]

/-- Degree changes in a candidate swap, with distinct vertices and an unused new edge. -/
lemma exchange_degrees (Γ : SimpleGraph V) {x y z : V}
    (hxy : x ≠ y) (hnew : ¬ Γ.Adj x y) (hold : Γ.Adj y z) :
    (exchange Γ x y z).degree x = Γ.degree x + 1 ∧
    (exchange Γ x y z).degree y = Γ.degree y ∧
    (exchange Γ x y z).degree z + 1 = Γ.degree z ∧
    ∀ v, v ≠ x → v ≠ y → v ≠ z →
      (exchange Γ x y z).degree v = Γ.degree v := by
  have hxz : x ≠ z := by
    intro h
    subst z
    exact hnew hold.symm
  have hyz : y ≠ z := hold.ne
  have hnew' : ¬ Γ.Adj y x := fun h => hnew h.symm
  have hzpos := hold.degree_pos_right
  have hypos := hold.degree_pos_left
  refine ⟨?_, ?_, ?_, ?_⟩
  · change ((exchange Γ x y z).neighborFinset x).card = _
    rw [exchange_neighbors_x Γ hxy hxz]
    simp [hnew]
  · change ((exchange Γ x y z).neighborFinset y).card = _
    rw [exchange_neighbors_y Γ hxy hyz]
    rw [Finset.card_insert_of_notMem
      (show x ∉ (Γ.neighborFinset y).erase z by simp [hnew']),
      Finset.card_erase_of_mem (show z ∈ Γ.neighborFinset y by simpa using hold)]
    simp only [SimpleGraph.card_neighborFinset_eq_degree]
    omega
  · change ((exchange Γ x y z).neighborFinset z).card + 1 = _
    rw [exchange_neighbors_z Γ hxy hxz hyz]
    rw [Finset.card_erase_of_mem (show y ∈ Γ.neighborFinset z by simpa using hold.symm)]
    simp only [SimpleGraph.card_neighborFinset_eq_degree]
    omega
  · intro v hvx hvy hvz
    exact congrArg Finset.card (exchange_neighbors_other Γ hxy hvx hvy hvz)

/-- The elementary legality test used for every swap in the paper: the acting
vertex has degree one and the far end of the deleted edge has degree two. -/
lemma exchange_isState {G Γ : SimpleGraph V} {k : ℕ} (hΓ : IsState G k Γ)
    {x y z : V} (hx : Endpoint Γ x) (hxy : G.Adj x y)
    (hnew : ¬ Γ.Adj x y) (hold : Γ.Adj y z) (hz : Γ.degree z = 2) :
    IsState G k (exchange Γ x y z) := by
  have hxz : x ≠ z := by
    intro h
    subst z
    exact hnew hold.symm
  obtain ⟨hdx, hdy, hdz, hdother⟩ := exchange_degrees Γ hxy.ne hnew hold
  have hdx2 : (exchange Γ x y z).degree x = 2 := by simpa [show Γ.degree x = 1 from hx] using hdx
  have hdz1 : (exchange Γ x y z).degree z = 1 := by omega
  have hend : ∀ v, Endpoint (exchange Γ x y z) v ↔
      v = z ∨ (Endpoint Γ v ∧ v ≠ x) := by
    intro v
    by_cases hvx : v = x
    · subst v
      simp [Endpoint, hdx2, hxz]
    by_cases hvz : v = z
    · subst v
      simp [Endpoint, hdz1]
    have hd : (exchange Γ x y z).degree v = Γ.degree v := by
      by_cases hvy : v = y
      · subst v; exact hdy
      · exact hdother v hvx hvy hvz
    simp [Endpoint, hd, hvx, hvz]
  refine ⟨?_, ?_, ?_⟩
  · intro v w hvw
    rcases (exchange_adj Γ hxy.ne).mp hvw with h | h
    · exact hΓ.1 h.1
    · have : s(v, w) ∈ G.edgeSet := by rw [h]; exact hxy
      exact this
  · intro v
    by_cases hvx : v = x
    · exact Or.inr (hvx ▸ hdx2)
    by_cases hvz : v = z
    · exact Or.inl (hvz ▸ hdz1)
    by_cases hvy : v = y
    · subst v; rw [hdy]; exact hΓ.2.1 y
    · rw [hdother v hvx hvy hvz]
      exact hΓ.2.1 v
  · have hfilter : Finset.univ.filter (Endpoint (exchange Γ x y z)) =
        insert z ((Finset.univ.filter (Endpoint Γ)).erase x) := by
      ext v
      simp [hend, and_comm]
    rw [hfilter, Finset.card_insert_of_notMem (by simp [Endpoint, hz]),
      Finset.card_erase_of_mem (by simpa using hx)]
    have hxmem : x ∈ Finset.univ.filter (Endpoint Γ) := by simp [hx]
    have hpos := Finset.card_pos.mpr ⟨x, hxmem⟩
    have hcount := hΓ.2.2
    omega

/-- Package the legality test as an actual single SAMC swap. -/
lemma swapAt_exchange {G Γ : SimpleGraph V} {k : ℕ} (hΓ : IsState G k Γ)
    {x y z : V} (hx : Endpoint Γ x) (hxy : G.Adj x y)
    (hnew : ¬ Γ.Adj x y) (hold : Γ.Adj y z) (hz : Γ.degree z = 2) :
    SwapAt G k Γ (exchange Γ x y z) x y z := by
  exact ⟨hΓ, exchange_isState hΓ hx hxy hnew hold hz, hx, hxy, hnew, hold,
    exchange_edgeSet Γ hxy.ne⟩

/-- A stated swap determines exactly the exchange graph. -/
lemma SwapAt.eq_exchange {G Γ Γ' : SimpleGraph V} {k : ℕ} {x y z : V}
    (h : SwapAt G k Γ Γ' x y z) : Γ' = exchange Γ x y z := by
  exact SimpleGraph.edgeSet_injective
    (h.2.2.2.2.2.2.trans (exchange_edgeSet Γ h.2.2.2.1.ne).symm)

/-- Every SAMC swap reverses by acting at the new endpoint. -/
lemma SwapAt.reverse {G Γ Γ' : SimpleGraph V} {k : ℕ} {x y z : V}
    (h : SwapAt G k Γ Γ' x y z) : SwapAt G k Γ' Γ z y x := by
  have heq := h.eq_exchange
  obtain ⟨hΓ, hΓ', hx, hxy, hnew, hold, hedges⟩ := h
  have hyz : y ≠ z := hold.ne
  have hzx : z ≠ x := by
    intro he
    subst z
    exact hnew hold.symm
  have hdiff : s(x, y) ≠ s(y, z) := by
    intro he
    apply hnew
    change s(x, y) ∈ Γ.edgeSet
    rw [he]
    exact hold
  obtain ⟨hdx, _, hdz, _⟩ := exchange_degrees Γ hxy.ne hnew hold
  rw [← heq] at hdx hdz
  have hx2 : Γ'.degree x = 2 := by simpa [show Γ.degree x = 1 from hx] using hdx
  have hz1 : Endpoint Γ' z := by
    have hbefore := hΓ.2.1 z
    have hafter := hΓ'.2.1 z
    unfold Endpoint
    omega
  refine ⟨hΓ', hΓ, hz1, hΓ.1 hold.symm, ?_, ?_, ?_⟩
  · rw [heq, exchange_adj Γ hxy.ne]
    simp [Sym2.eq_swap, Ne.symm hdiff]
  · rw [heq, exchange_adj Γ hxy.ne]
    exact Or.inr (Sym2.eq_swap ..)
  · rw [hedges, show s(y, x) = s(x, y) from Sym2.eq_swap,
      show s(z, y) = s(y, z) from Sym2.eq_swap]
    have hmem : s(y, z) ∈ Γ.edgeSet := hold
    have hnmem : s(x, y) ∉ Γ.edgeSet := hnew
    ext e
    by_cases heold : e = s(y, z)
    · subst e
      simp [hmem, Ne.symm hdiff]
    by_cases henew : e = s(x, y)
    · subst e
      simp [hnmem, hdiff]
    · simp [heold, henew]

lemma Swap.reverse {G Γ Γ' : SimpleGraph V} {k : ℕ}
    (h : Swap G k Γ Γ') : Swap G k Γ' Γ := by
  obtain ⟨x, y, z, h⟩ := h
  exact ⟨z, y, x, h.reverse⟩

lemma BySwaps.reverse {G Γ Γ' : SimpleGraph V} {k : ℕ}
    (h : BySwaps G k Γ Γ') : BySwaps G k Γ' Γ := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact ih.head hstep.reverse

lemma BySwaps.isState {G Γ Γ' : SimpleGraph V} {k : ℕ}
    (h : BySwaps G k Γ Γ') (hΓ : IsState G k Γ) : IsState G k Γ' := by
  induction h with
  | refl => exact hΓ
  | tail _ hstep _ => obtain ⟨_, _, _, hs⟩ := hstep; exact hs.2.1

/-- The containment observation immediately after Definition 2.3. -/
lemma neighborhood_subset_of_reachable {G T Γ Δ : SimpleGraph V} {k : ℕ}
    (hpath : BySwaps G k Γ Δ) (hq : q T Γ ≤ q T Δ) :
    neighborhood G T k Γ ⊆ neighborhood G T k Δ := by
  intro Ξ hΞ
  exact ⟨hΞ.1, hΞ.2.1.trans hq, hpath.reverse.trans hΞ.2.2⟩

/-- Maximality forbids the improving sequences used for contradictions in 2.5. -/
lemma overlap_le_of_maximal {G T Γ Δ : SimpleGraph V} {k : ℕ}
    (hΓ : IsState G k Γ)
    (hmax : IsMaximalNeighborhood G T k (neighborhood G T k Γ))
    (hpath : BySwaps G k Γ Δ) : q T Δ ≤ q T Γ := by
  by_contra hnot
  have hlt : q T Γ < q T Δ := Nat.lt_of_not_ge hnot
  have hΔ : IsState G k Δ := hpath.isState hΓ
  have hsub := neighborhood_subset_of_reachable (T := T) hpath hlt.le
  have hmem : Δ ∈ neighborhood G T k Δ := ⟨hΔ, le_rfl, .refl⟩
  have hbad := (hmax.2 Δ hΔ hsub hmem).2.1
  omega

/-- Equal-overlap moves from a maximal neighborhood preserve that neighborhood. -/
lemma neighborhood_eq_of_reachable_of_q_eq {G T Γ Δ : SimpleGraph V} {k : ℕ}
    (hpath : BySwaps G k Γ Δ) (hq : q T Γ = q T Δ) :
    neighborhood G T k Γ = neighborhood G T k Δ := by
  exact Set.Subset.antisymm (neighborhood_subset_of_reachable hpath hq.le)
    (neighborhood_subset_of_reachable hpath.reverse hq.ge)

/-- A global overlap maximum has a maximal neighborhood. This auxiliary is
also useful to certify finite examples without using the paper's theorems. -/
lemma maximalNeighborhood_of_overlap_bound {G T Γ : SimpleGraph V} {k : ℕ}
    (hΓ : IsState G k Γ) (hbound : ∀ Δ, IsState G k Δ → q T Δ ≤ q T Γ) :
    IsMaximalNeighborhood G T k (neighborhood G T k Γ) := by
  refine ⟨⟨Γ, hΓ, rfl⟩, ?_⟩
  intro Δ hΔ hsub
  have hmem : Γ ∈ neighborhood G T k Γ := ⟨hΓ, le_rfl, .refl⟩
  have hreach := (hsub hmem).2.2
  exact neighborhood_subset_of_reachable hreach (hbound Δ hΔ)

/-- Counting degrees in the paper's state definition gives |E(Γ)| + k = |V|. -/
lemma IsState.card_edges_add {G Γ : SimpleGraph V} {k : ℕ} (hΓ : IsState G k Γ) :
    Γ.edgeFinset.card + k = Fintype.card V := by
  have hlocal : ∀ v, Γ.degree v + (if Endpoint Γ v then 1 else 0) = 2 := by
    intro v
    rcases hΓ.2.1 v with h | h <;> simp [Endpoint, h]
  have hsum : (∑ v, Γ.degree v) + (Finset.univ.filter (Endpoint Γ)).card =
      2 * Fintype.card V := by
    calc
      _ = ∑ v, (Γ.degree v + if Endpoint Γ v then 1 else 0) := by
        simp [Finset.sum_add_distrib]
      _ = ∑ _v : V, 2 := Finset.sum_congr rfl (fun v _ => hlocal v)
      _ = _ := by simp [Nat.mul_comm]
  rw [SimpleGraph.sum_degrees_eq_twice_card_edges, hΓ.2.2] at hsum
  omega

lemma q_le_card_edges (T Γ : SimpleGraph V) : q T Γ ≤ Γ.edgeFinset.card := by
  exact Finset.card_le_card Finset.inter_subset_left

lemma q_eq_card_edges_of_le {T Γ : SimpleGraph V} (h : Γ ≤ T) :
    q T Γ = Γ.edgeFinset.card := by
  unfold q
  rw [Finset.inter_eq_left.mpr (by
    intro e he
    simp only [SimpleGraph.mem_edgeFinset] at he ⊢
    exact SimpleGraph.edgeSet_mono h he)]

end Samc
