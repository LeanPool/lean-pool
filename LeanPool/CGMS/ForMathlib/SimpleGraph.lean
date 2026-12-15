/-
Copyright (c) 2026 Brian Sanders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Sanders
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.TypeStar

/-!
# Simple-graph lemmas used by the proof

Facts about cliques, neighbour sets and edge counts of simple graphs under `comap` and
complement, used in the proof of the Campos–Griffiths–Morris–Sahasrabudhe theorem.

These lemmas mention nothing from this library and are candidates for Mathlib.
They support the translation of L. C. Paulson's AFP entry *An Exponential Improvement for
Diagonal Ramsey*.

## Main declarations

* `CGMS.card_neighborFinset_comap`
* `CGMS.isNClique_of_isNClique_comap`
* `CGMS.exists_subclique_of_isNClique`
* `CGMS.card_edgeFinset_add_compl`

## References

* [L. C. Paulson, *An Exponential Improvement for Diagonal Ramsey*, Archive of Formal Proofs,
  2024](https://isa-afp.org/entries/Diagonal_Ramsey.html)
-/

public section

namespace CGMS

open SimpleGraph in
/-- **The neighbour-count of a `comap`-pulled-back graph, in terms of the
original graph.** For `x : α`, the `H.comap f`-neighbours of `x` correspond
bijectively (via `f`) to `H`'s `f x`-neighbours that lie in `f`'s range. This is the general fact
bridging `Neighbours`/degree counts across `NoCliques.restrict`. -/
theorem card_neighborFinset_comap {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α ↪ β) (H : SimpleGraph β) [DecidableRel H.Adj] [DecidableRel (H.comap f).Adj]
    (x : α) :
    ((H.comap f).neighborFinset x).card =
      (H.neighborFinset (f x) ∩ Finset.univ.image f).card := by
  classical
  have himg : ((H.comap f).neighborFinset x).image f =
      H.neighborFinset (f x) ∩ Finset.univ.image f := by
    ext v
    simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset, Finset.mem_inter]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [SimpleGraph.comap_adj] at hy
      exact ⟨hy, y, Finset.mem_univ y, rfl⟩
    · rintro ⟨hv, y, -, rfl⟩
      exact ⟨y, by rwa [SimpleGraph.comap_adj], rfl⟩
  rw [← himg, Finset.card_image_of_injective _ f.injective]

open SimpleGraph in
/-- **A clique in a `comap`-pulled-back graph pushes forward to a same-size
clique in the original graph.** The general fact underlying `noRedClique`/
`noBlueClique` transfer for `NoCliques.restrict`. -/
theorem isNClique_of_isNClique_comap {α β : Type*} {f : α ↪ β} {H : SimpleGraph β} {n : ℕ}
    {s : Finset α} (h : (H.comap f).IsNClique n s) : H.IsNClique n (s.map f) := by
  classical
  constructor
  · intro x hx y hy hxy
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at hx hy
    obtain ⟨x', hx', rfl⟩ := hx
    obtain ⟨y', hy', rfl⟩ := hy
    have hxy' : x' ≠ y' := fun heq => hxy (by rw [heq])
    exact h.isClique hx' hy' hxy'
  · rw [Finset.card_map]; exact h.card_eq

open SimpleGraph in
/-- **A smaller clique sits inside a larger one.** Given an `m`-clique and
`l ≤ m`, some `l`-subset of it is itself a clique. -/
theorem exists_subclique_of_isNClique {V : Type*} {G : SimpleGraph V}
    {K : Finset V} {m l : ℕ} (h : G.IsNClique m K) (hl : l ≤ m) :
    ∃ K' ⊆ K, G.IsNClique l K' := by
  have hlc : l ≤ K.card := by rw [h.card_eq]; exact hl
  obtain ⟨K', hK'sub, hK'card⟩ := Finset.exists_subset_card_eq hlc
  exact ⟨K', hK'sub, h.isClique.subset hK'sub, hK'card⟩

open SimpleGraph in
/-- **A graph's edges and its complement's edges partition all possible
edges.** A general `SimpleGraph` fact, via the `CompleteAtomicBooleanAlgebra`
structure on `SimpleGraph` (`C ⊔ Cᶜ = ⊤`, `C ⊓ Cᶜ = ⊥`). -/
theorem card_edgeFinset_add_compl {V : Type*} [Fintype V] [DecidableEq V] (C : SimpleGraph V)
    [DecidableRel C.Adj] :
    C.edgeFinset.card + Cᶜ.edgeFinset.card = (Fintype.card V).choose 2 := by
  classical
  have huniv : C.edgeFinset ∪ Cᶜ.edgeFinset = (⊤ : SimpleGraph (V)).edgeFinset := by
    ext e
    induction e using Sym2.inductionOn with
    | hf x y =>
      have := fun h => C.ne_of_adj (a := x) (b := y) h
      simp only [Finset.mem_union, mem_edgeFinset, mem_edgeSet, compl_adj, top_adj]
      tauto
  rw [← Finset.card_union_of_disjoint (SimpleGraph.disjoint_edgeFinset.2 disjoint_compl_right),
    huniv, SimpleGraph.card_edgeFinset_top_eq_card_choose_two]

end CGMS
