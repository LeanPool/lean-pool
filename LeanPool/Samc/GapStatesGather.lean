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

public import LeanPool.Samc.GapStatesOrder
public import LeanPool.Samc.GapStatesTransport

/-! The gathering induction's path step, using only the statement of 2.6. -/

@[expose] public section
noncomputable section
namespace Samc.GapStates
open SimpleGraph
universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable

private lemma edges_between_ends {α : Type*} {L : List α} {a b : α}
    (hfirst : L.head? = some a) (hlast : L.getLast? = some b) (hne : a ≠ b) :
    ∃ M, L = a :: (M ++ [b]) := by
  cases L with
  | nil => simp at hfirst
  | cons c L =>
    have hc : c = a := by simpa using hfirst
    subst c
    cases L with
    | nil => exact (hne (Option.some.inj hlast)).elim
    | cons d L =>
      have hl : (d :: L).getLast? = some b := by simpa using hlast
      refine ⟨(d :: L).dropLast, ?_⟩
      have he : (d :: L).getLast (by simp) = b := List.getLast_of_getLast?_eq_some hl
      rw [← he, List.dropLast_concat_getLast]

/-- Take the prefix through the chosen gap, reverse it, and apply 2.6.
The guard is outside the path, as it is for every later gathering step. -/
lemma gather_path_first {G T : SimpleGraph V} {k : ℕ}
    (hT : IsTwoFactor G T) (D : Finset (Sym2 V)) (hD : IsGapSet G T k D)
    {a b : V} (P : T.Walk a b) (hp : P.IsPath)
    (f : Sym2 V) (hfirst : P.edges.head? = some f) (hf : f ∉ D)
    (e : Sym2 V) (he : e ∈ P.edgeSet) (hgap : e ∈ D)
    (d : V) (hguard : (removeEdges T D).Adj a d) (hd : d ∉ P.support) :
    ∃ D', IsGapSet G T k D' ∧
      BySwaps G k (removeEdges T D) (removeEdges T D') ∧ f ∈ D' ∧
      ∀ g ∉ P.edgeSet, (g ∈ D' ↔ g ∈ D) := by
  obtain ⟨u, v, Q, R, huv, hsplit, heq⟩ := Samc.split_walk_at_edge P he
  have hQ : ¬ Q.Nil := by
    intro hn
    cases Q with
    | nil =>
      have hfe : s(a, v) = f := by simpa [hsplit] using hfirst
      exact hf (hfe ▸ heq ▸ hgap)
    | cons => exact Walk.not_nil_cons hn
  let A := Q.concat huv
  have hP : P = A.append R := by simpa [A, Walk.concat_append] using hsplit
  have hpA : A.IsPath := (hP ▸ hp).of_append_left
  have hhead : A.edges.head? = some f := by
    cases Q with
    | nil => exact (hQ Walk.Nil.nil).elim
    | cons hadj Q => simpa [hsplit, A, Walk.concat_eq_append] using hfirst
  have hlast : A.edges.getLast? = some e := by
    simp only [A, Walk.edges_concat, List.concat_eq_append]
    rw [List.getLast?_append_of_ne_nil _ (by simp)]
    simp [heq]
  have hne : e ≠ f := by rintro rfl; exact hf hgap
  obtain ⟨M, hM⟩ := edges_between_ends
    (show A.reverse.edges.head? = some e by simpa [List.head?_reverse] using hlast)
    (show A.reverse.edges.getLast? = some f by
      simpa [List.getLast?_eq_head?_reverse] using hhead) hne
  have hAedge : A.reverse.edgeSet ⊆ P.edgeSet := by
    rw [Walk.edgeSet_reverse, hP, Walk.edgeSet_append]
    exact Set.subset_union_left
  have hendpoint : Endpoint (removeEdges T D) v := by
    apply endpoint_of_gap hT hD (b := u)
    simpa only [heq, Sym2.eq_swap] using hgap
  have hocc : Occupied (removeEdges T D) f := by
    have hfP : f ∈ P.edges := List.mem_of_mem_head? hfirst
    change f ∈ (removeEdges T D).edgeSet
    rw [removeEdges, SimpleGraph.edgeSet_deleteEdges]
    exact ⟨P.edges_subset_edgeSet hfP, by simpa using hf⟩
  have hinside : InteriorEdgesContained (removeEdges T D) (A.reverse.mapLe hT.1) := by
    simpa [InteriorEdgesContained, Walk.edgeSet] using
      (Samc.factor_path_interior hT (show removeEdges T D ≤ T from fun _ _ h => h.1)
        A.reverse hpA.reverse)
  have hguard_ne : s(a, d) ≠ f := by
    intro heq'
    have hfP : f ∈ P.edgeSet := List.mem_of_mem_head? hfirst
    rw [← heq'] at hfP
    exact hd (P.snd_mem_support_of_mem_edges hfP)
  obtain ⟨D', hD', hr, _, hf', hsame⟩ := transport_gapSet hT D hD
    (A.reverse.mapLe hT.1) (by simpa using hpA.reverse)
    (by simpa using A.reverse.edgeSet_subset_edgeSet)
    e f M (by simpa using hM)
    ⟨SimpleGraph.edgeSet_mono hT.1 (hD.1 hgap), by
      simp [Occupied, removeEdges, SimpleGraph.edgeSet_deleteEdges, hgap]⟩
    hendpoint hocc d hguard hguard_ne hinside
  have hr' : BySwapsWithin G k A.reverse.edgeSet (removeEdges T D) (removeEdges T D') := by
    simpa using hr
  refine ⟨D', hD', hr'.bySwaps, hf', ?_⟩
  intro g hg
  apply hsame
  simpa using (fun h => hg (hAedge h))

/-- The first remaining gap on the suffix can be moved to e_(m+1),
without changing e₁,…,e_m. -/
lemma gather_next {G T : SimpleGraph V} {k m : ℕ}
    (hT : IsTwoFactor G T) (D : Finset (Sym2 V)) (hD : IsGapSet G T k D)
    {a x : V} (P : T.Walk a x) (hp : P.IsPath)
    (hm : 0 < m) (hlen : 2 * m < P.length)
    (hplaced : placed P m ⊆ D)
    (hex : ∃ e ∈ (P.drop (2 * m)).edgeSet, e ∈ D) :
    ∃ D', IsGapSet G T k D' ∧
      BySwaps G k (removeEdges T D) (removeEdges T D') ∧ placed P (m + 1) ⊆ D' := by
  by_cases hf : edgeAt P (2 * m) ∈ D
  · exact ⟨D, hD, .refl, by simpa only [placed_succ, Finset.insert_subset_iff] using
      (And.intro hf hplaced)⟩
  have hprev : edgeAt P (2 * m - 2) ∈ D := by
    apply hplaced
    exact (mem_placed _ _ _).mpr ⟨m - 1, by omega, by congr 1; omega⟩
  have hguard : (removeEdges T D).Adj (P.getVert (2 * m)) (P.getVert (2 * m - 1)) := by
    have h := occupied_after_gap hT hD hp (i := 2 * m - 2) (by omega) hprev
    have h1 : 2 * m - 2 + 1 = 2 * m - 1 := by omega
    have h2 : 2 * m - 1 + 1 = 2 * m := by omega
    rw [h1] at h
    change (removeEdges T D).Adj (P.getVert (2 * m - 1)) (P.getVert (2 * m - 1 + 1)) at h
    rw [h2] at h
    exact h.symm
  have houtside : P.getVert (2 * m - 1) ∉ (P.drop (2 * m)).support := by
    intro hv
    obtain ⟨i, hi, hbound⟩ := Walk.mem_support_iff_exists_getVert.mp hv
    rw [Walk.drop_getVert] at hi
    have hlen' := Walk.drop_length P (2 * m)
    have heq := hp.getVert_injOn (by change 2 * m + i ≤ P.length; omega)
      (by change 2 * m - 1 ≤ P.length; omega) hi
    omega
  have hfirst : (P.drop (2 * m)).edges.head? = some (edgeAt P (2 * m)) := by
    rw [List.head?_eq_getElem?]
    rw [List.getElem?_eq_getElem (by simp [Walk.length_edges, Walk.drop_length]; omega)]
    simp only [Walk.getElem_edges, Walk.drop_getVert, Nat.add_zero, zero_add, edgeAt]
  -- Nat.find chooses the nearest remaining gap along the displayed forward arc.
  have hex' : ∃ i, i < (P.drop (2 * m)).length ∧ edgeAt (P.drop (2 * m)) i ∈ D := by
    obtain ⟨e, he, hg⟩ := hex
    obtain ⟨i, hi, rfl⟩ := mem_edges_index _ he
    exact ⟨i, hi, hg⟩
  let j := Nat.find hex'
  have hj := Nat.find_spec hex'
  obtain ⟨D', hD', hr, hf', hsame⟩ := gather_path_first hT D hD (P.drop (2 * m))
    (hp.drop _) (edgeAt P (2 * m)) hfirst hf (edgeAt (P.drop (2 * m)) j)
    (edgeAt_mem _ hj.1) hj.2 (P.getVert (2 * m - 1)) hguard houtside
  refine ⟨D', hD', hr, ?_⟩
  rw [placed_succ, Finset.insert_subset_iff]
  refine ⟨hf', ?_⟩
  intro e he
  obtain ⟨i, hi, rfl⟩ := (mem_placed _ _ _).mp he
  apply (hsame _ (edgeAt_not_mem_drop hp (by omega) (by omega))).mpr
  exact hplaced ((mem_placed _ _ _).mpr ⟨i, hi, rfl⟩)

end Samc.GapStates
