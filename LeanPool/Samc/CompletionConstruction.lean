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

public import LeanPool.Samc.CompletionPath

/-! # Construction of the completion factor and its gaps -/

@[expose] public section
noncomputable section
namespace Samc
open SimpleGraph
universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable

/-- The blue non-crossing edges at endpoints, the set D in the last paragraph
of Lemma 2.5, represented first as a graph to count incident edges. -/
def completionGapGraph (T Γ : SimpleGraph V) : SimpleGraph V where
  Adj x y := T.Adj x y ∧ ¬ Γ.Adj x y ∧ Endpoint Γ x ∧ Endpoint Γ y
  symm := ⟨by
    intro x y h
    exact ⟨h.1.symm, fun h' => h.2.1 h'.symm, h.2.2.2, h.2.2.1⟩⟩
  loopless := ⟨by intro x h; exact h.1.ne rfl⟩

/-- Each endpoint sees exactly one edge of D; other vertices see none. -/
lemma completionGapGraph_degree {G T Γ : SimpleGraph V} {k : ℕ}
    (hT : IsTwoFactor G T) (hΓ : IsState G k Γ) (hlong : LongCycles T k)
    (hmax : IsMaximalNeighborhood G T k (neighborhood G T k Γ)) (v : V) :
    (completionGapGraph T Γ).degree v = if Endpoint Γ v then 1 else 0 := by
  rw [← card_countedNeighbors]
  by_cases hv : Endpoint Γ v
  · have hneighbors : countedNeighbors (completionGapGraph T Γ) v =
        countedNeighbors (T \ Γ) v := by
      ext w
      simp only [mem_countedNeighbors, completionGapGraph, sdiff_adj]
      constructor
      · exact fun h => ⟨h.1, h.2.1⟩
      · intro h
        exact ⟨h.1, h.2, hv, endpoint_of_blue hT hΓ hmax hv h⟩
    have hnored : countedNeighbors (Γ \ T) v = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro w hw
      have hw' : Γ.Adj v w ∧ ¬ T.Adj v w := (mem_countedNeighbors _ _ _).mp hw
      exact hw'.2 (endpoint_edge_mem_T hT hΓ hlong hmax hv hw'.1)
    have hbalance := color_degree_balance T Γ v
    rw [hnored, Finset.card_empty, hT.2 v, show Γ.degree v = 1 from hv] at hbalance
    rw [hneighbors, ite_eq_left hv]
    omega
  · have hn : countedNeighbors (completionGapGraph T Γ) v = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro w hw
      exact hv ((mem_countedNeighbors _ _ _).mp hw).2.2.1
    simp [hn, hv]

/-- Adding D completes every endpoint and leaves every other degree at two. -/
lemma completion_factor {G T Γ : SimpleGraph V} {k : ℕ}
    (hT : IsTwoFactor G T) (hΓ : IsState G k Γ) (hlong : LongCycles T k)
    (hmax : IsMaximalNeighborhood G T k (neighborhood G T k Γ)) :
    IsTwoFactor G (Γ ⊔ completionGapGraph T Γ) := by
  constructor
  · intro v w h
    rcases h with h | h
    · exact hΓ.1 h
    · exact hT.1 h.1
  · intro v
    have hn : countedNeighbors (Γ ⊔ completionGapGraph T Γ) v =
        countedNeighbors Γ v ∪ countedNeighbors (completionGapGraph T Γ) v := by
      ext w; simp
    have hd : Disjoint (countedNeighbors Γ v) (countedNeighbors (completionGapGraph T Γ) v) := by
      apply Finset.disjoint_left.mpr
      intro w hw hw'
      exact ((mem_countedNeighbors _ _ _).mp hw').2.1 ((mem_countedNeighbors _ _ _).mp hw)
    rw [← card_countedNeighbors, hn, Finset.card_union_of_disjoint hd,
      card_countedNeighbors, card_countedNeighbors,
      completionGapGraph_degree hT hΓ hlong hmax]
    rcases hΓ.2.1 v with hv | hv <;> simp [Endpoint, hv]

/-- The 2k endpoint incidences count each edge of D twice, so |D|=k. -/
lemma completionGapGraph_card {G T Γ : SimpleGraph V} {k : ℕ}
    (hT : IsTwoFactor G T) (hΓ : IsState G k Γ) (hlong : LongCycles T k)
    (hmax : IsMaximalNeighborhood G T k (neighborhood G T k Γ)) :
    (completionGapGraph T Γ).edgeFinset.card = k := by
  have hsum : (∑ v, (completionGapGraph T Γ).degree v) = 2 * k := by
    simp_rw [completionGapGraph_degree hT hΓ hlong hmax]
    simpa using hΓ.2.2
  rw [SimpleGraph.sum_degrees_eq_twice_card_edges] at hsum
  omega

/-- Deleting the added blue edges recovers exactly the original state. -/
lemma completion_remove (T Γ : SimpleGraph V) :
    removeEdges (Γ ⊔ completionGapGraph T Γ) (completionGapGraph T Γ).edgeFinset = Γ := by
  ext v w
  simp only [removeEdges, SimpleGraph.deleteEdges_adj, sup_adj,
    Finset.mem_coe, SimpleGraph.mem_edgeFinset, mem_edgeSet]
  change (Γ.Adj v w ∨ (T.Adj v w ∧ ¬ Γ.Adj v w ∧ Endpoint Γ v ∧ Endpoint Γ w)) ∧
    ¬ (T.Adj v w ∧ ¬ Γ.Adj v w ∧ Endpoint Γ v ∧ Endpoint Γ w) ↔ Γ.Adj v w
  tauto

end Samc
