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

public import LeanPool.Samc.FIsTBasics
public import Mathlib.Combinatorics.SimpleGraph.Matching

/-! # Existence of a set of nonincident gaps in a long cycle -/

@[expose] public section

noncomputable section

namespace Samc

open SimpleGraph

universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable

/-- Removing pairwise nonincident edges from a 2-factor gives a state.
The number of endpoints follows by counting degrees and deleted edges. -/
lemma gapSet_of_nonincident {G T : SimpleGraph V} (hT : IsTwoFactor G T)
    (D : Finset (Sym2 V)) (hD : (D : Set (Sym2 V)) ⊆ T.edgeSet)
    (hdisjoint : ∀ e ∈ D, ∀ f ∈ D, ∀ v : V, v ∈ e → v ∈ f → e = f) :
    IsGapSet G T D.card D := by
  classical
  let Γ := removeEdges T D
  have hdegrees : ∀ v, Γ.degree v = 1 ∨ Γ.degree v = 2 := by
    intro v
    by_cases hex : ∃ w, s(v, w) ∈ D
    · obtain ⟨w, hw⟩ := hex
      have hadj : T.Adj v w := hD hw
      have hneighbors : Γ.neighborFinset v = (T.neighborFinset v).erase w := by
        ext z
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase]
        change (T.deleteEdges (D : Set (Sym2 V))).Adj v z ↔ z ≠ w ∧ T.Adj v z
        rw [SimpleGraph.deleteEdges_adj]
        constructor
        · rintro ⟨hz, hn⟩
          exact ⟨fun heq => hn (heq.symm ▸ hw), hz⟩
        · rintro ⟨hne, hz⟩
          refine ⟨hz, fun hzd => ?_⟩
          have heq := hdisjoint s(v, z) hzd s(v, w) hw v (by simp) (by simp)
          have : z = w := by
            rcases Sym2.eq_iff.mp heq with heq | heq
            · exact heq.2
            · exact heq.2.trans heq.1
          exact hne this
      left
      change (Γ.neighborFinset v).card = 1
      rw [hneighbors, Finset.card_erase_of_mem (by simpa using hadj),
        SimpleGraph.card_neighborFinset_eq_degree, hT.2]
    · have hneighbors : Γ.neighborFinset v = T.neighborFinset v := by
        ext w
        simp only [SimpleGraph.mem_neighborFinset]
        change (T.deleteEdges (D : Set (Sym2 V))).Adj v w ↔ T.Adj v w
        simp only [SimpleGraph.deleteEdges_adj]
        exact and_iff_left (fun hw => hex ⟨w, hw⟩)
      right
      exact (congrArg Finset.card hneighbors).trans (hT.2 v)
  have hedge : Γ.edgeFinset.card + D.card = Fintype.card V := by
    have heq : Γ.edgeFinset = T.edgeFinset \ D := by
      ext e
      simp only [Finset.mem_sdiff, SimpleGraph.mem_edgeFinset]
      change e ∈ (T.deleteEdges (D : Set (Sym2 V))).edgeSet ↔ _
      simp only [SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff, Finset.mem_coe]
    rw [heq, Finset.card_sdiff_add_card_eq_card, hT.card_edges]
    intro e he
    exact SimpleGraph.mem_edgeFinset.mpr (hD he)
  refine ⟨hD, rfl, (T.deleteEdges_le D).trans hT.1, hdegrees, ?_⟩
  have hlocal : ∀ v, Γ.degree v + (if Endpoint Γ v then 1 else 0) = 2 := by
    intro v
    rcases hdegrees v with h | h <;> simp [Endpoint, h]
  have hsum : (∑ v, Γ.degree v) + (Finset.univ.filter (Endpoint Γ)).card =
      2 * Fintype.card V := by
    calc
      _ = ∑ v, (Γ.degree v + if Endpoint Γ v then 1 else 0) := by
        simp [Finset.sum_add_distrib]
      _ = ∑ _v : V, 2 := Finset.sum_congr rfl (fun v _ => hlocal v)
      _ = _ := by simp [Nat.mul_comm]
  rw [SimpleGraph.sum_degrees_eq_twice_card_edges] at hsum
  change (Finset.univ.filter (Endpoint Γ)).card = 2 * D.card
  omega

/-- Existence implicit in Theorem 2.4: choose k alternating edges on one
long T-cycle. Their 2k vertices are distinct, so their deletion is a state. -/
lemma StandingHypotheses.exists_gapSet {G T : SimpleGraph V} {k : ℕ}
    (h : StandingHypotheses G T k) : ∃ D, IsGapSet G T k D := by
  classical
  obtain ⟨v⟩ := h.connected.nonempty
  have hcycles : T.IsCycles := by
    intro w _
    rw [SimpleGraph.ncard_neighborSet, h.factor.2]
  have hn : (T.neighborSet v).Nonempty :=
    (T.degree_pos_iff_nonempty).mp (by rw [h.factor.2]; omega)
  obtain ⟨p, hp, hsupp⟩ := hcycles.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (c := T.connectedComponentMk v) (by simp) hn
  have hsupp' : (p.support.toFinset : Set V) = (T.connectedComponentMk v).supp := by
    rw [← hsupp]
    ext w
    simp only [Finset.mem_coe, List.mem_toFinset, Walk.mem_verts_toSubgraph]
  have hlength : 2 * k ≤ p.length := by
    have hbound := p.support.toFinset_card_le
    rw [p.length_support] at hbound
    have hlong := h.long_cycles (T.connectedComponentMk v)
    have hcard : Nat.card (T.connectedComponentMk v).supp = p.support.toFinset.card := by
      rw [← hsupp', Nat.card_coe_set_eq, Set.ncard_coe_finset]
    rw [hcard] at hlong
    omega
  have hinj : ∀ i < 2 * k, ∀ j < 2 * k, p.getVert i = p.getVert j → i = j := by
    intro i hi j hj heq
    exact hp.getVert_injOn' (by simp only [Set.mem_ofPred_eq]; omega)
      (by simp only [Set.mem_ofPred_eq]; omega) heq
  let edgeAt := fun i => s(p.getVert (2 * i), p.getVert (2 * i + 1))
  let D := (Finset.range k).image edgeAt
  have hD : (D : Set (Sym2 V)) ⊆ T.edgeSet := by
    intro e he
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
    exact p.adj_getVert_succ (by have := Finset.mem_range.mp hi; omega)
  have hindex : ∀ i < k, ∀ j < k, ∀ w : V,
      w ∈ edgeAt i → w ∈ edgeAt j → i = j := by
    intro i hi j hj w hwi hwj
    simp only [edgeAt, Sym2.mem_iff] at hwi hwj
    rcases hwi with rfl | rfl <;> rcases hwj with heq | heq
    all_goals
      have he := hinj _ (by omega) _ (by omega) heq
      omega
  have hcard : D.card = k := by
    rw [Finset.card_image_iff.mpr, Finset.card_range]
    intro i hi j hj heq
    exact hindex i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)
      (p.getVert (2 * i)) (by simp [edgeAt]) (heq ▸ (by simp [edgeAt]))
  have hdisjoint : ∀ e ∈ D, ∀ f ∈ D, ∀ w : V, w ∈ e → w ∈ f → e = f := by
    intro e he f hf w hwe hwf
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hf
    exact congrArg edgeAt (hindex i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)
      w hwe hwf)
  exact ⟨D, hcard ▸ gapSet_of_nonincident h.factor D hD hdisjoint⟩

end Samc
