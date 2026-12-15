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

public import LeanPool.Samc.SwapBasics

/-! # Edge counts for comparing a completion and the reference factor -/

@[expose] public section

noncomputable section

namespace Samc

open SimpleGraph

universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable

/-- A finite 2-factor has as many edges as vertices, by degree counting. -/
lemma IsTwoFactor.card_edges {G F : SimpleGraph V} (hF : IsTwoFactor G F) :
    F.edgeFinset.card = Fintype.card V := by
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges F
  simp only [hF.2, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  omega

/-- Distinct 2-factors have an edge of the first outside the second. -/
lemma IsTwoFactor.exists_edge_not_mem {G F T : SimpleGraph V}
    (hF : IsTwoFactor G F) (hT : IsTwoFactor G T) (hne : F ≠ T) :
    ∃ f, f ∈ F.edgeSet ∧ f ∉ T.edgeSet := by
  by_contra! h
  have hsub : F.edgeFinset ⊆ T.edgeFinset := by
    intro f hf
    exact SimpleGraph.mem_edgeFinset.mpr (h f (SimpleGraph.mem_edgeFinset.mp hf))
  have heq : F.edgeFinset = T.edgeFinset :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hF.card_edges, hT.card_edges])
  apply hne
  apply SimpleGraph.edgeSet_injective
  simpa only [SimpleGraph.coe_edgeFinset] using congrArg (fun s : Finset (Sym2 V) =>
    (s : Set (Sym2 V))) heq

/-- A long reference cycle supplies the global room needed in Lemma 2.7. -/
lemma StandingHypotheses.room {G T : SimpleGraph V} {k : ℕ}
    (h : StandingHypotheses G T k) : 2 * k < Fintype.card V := by
  obtain ⟨v⟩ := h.connected.nonempty
  have hcard := Nat.card_le_card_of_injective
    (fun x : (T.connectedComponentMk v).supp => (x : V)) Subtype.val_injective
  exact (h.long_cycles (T.connectedComponentMk v)).trans_le
    (by simpa only [Nat.card_eq_fintype_card] using hcard)

/-- Deleting D loses exactly the edges of D that overlap T. This counts
only the final gap set; transfer intermediates need not be contained in F. -/
lemma q_removeEdges_add {F T : SimpleGraph V} {D : Finset (Sym2 V)}
    (hD : (D : Set (Sym2 V)) ⊆ F.edgeSet) :
    q T (removeEdges F D) + (D ∩ T.edgeFinset).card = q T F := by
  have hsub : D ∩ T.edgeFinset ⊆ F.edgeFinset ∩ T.edgeFinset := by
    intro e he
    obtain ⟨heD, heT⟩ := Finset.mem_inter.mp he
    exact Finset.mem_inter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr (hD heD), heT⟩
  have heq : (removeEdges F D).edgeFinset ∩ T.edgeFinset =
      (F.edgeFinset ∩ T.edgeFinset) \ (D ∩ T.edgeFinset) := by
    ext e
    simp only [Finset.mem_inter, Finset.mem_sdiff, SimpleGraph.mem_edgeFinset]
    rw [show (removeEdges F D).edgeSet = F.edgeSet \ (D : Set (Sym2 V)) from
      SimpleGraph.edgeSet_deleteEdges (G := F) D]
    simp only [Set.mem_sdiff, Finset.mem_coe]
    tauto
  change ((removeEdges F D).edgeFinset ∩ T.edgeFinset).card + _ = _
  rw [heq]
  exact Finset.card_sdiff_add_card_eq_card hsub

/-- With all initial gaps in T, a final gap on a red F-edge strictly
increases overlap, precisely the counting step in Lemma 2.8. -/
lemma q_improves_of_red_gap {G F T : SimpleGraph V} {k : ℕ}
    {D D' : Finset (Sym2 V)} (hD : IsGapSet G F k D)
    (hD' : IsGapSet G F k D') (hDT : (D : Set (Sym2 V)) ⊆ T.edgeSet)
    {f : Sym2 V} (hfD' : f ∈ D') (hfT : f ∉ T.edgeSet) :
    q T (removeEdges F D) < q T (removeEdges F D') := by
  have hinit := q_removeEdges_add (T := T) hD.1
  have hfinal := q_removeEdges_add (T := T) hD'.1
  have hinter : D ∩ T.edgeFinset = D := Finset.inter_eq_left.mpr (by
    intro e he
    exact SimpleGraph.mem_edgeFinset.mpr (hDT he))
  have hstrict : (D' ∩ T.edgeFinset).card < D'.card := by
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, ?_⟩
    intro heq
    have hf : f ∈ D' ∩ T.edgeFinset := heq.symm ▸ hfD'
    exact hfT (SimpleGraph.mem_edgeFinset.mp (Finset.mem_inter.mp hf).2)
  rw [hinter, hD.2.1] at hinit
  rw [hD'.2.1] at hstrict
  omega

end Samc
