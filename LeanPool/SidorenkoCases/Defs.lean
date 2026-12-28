/-
Copyright (c) 2026 The Formal Conjectures Authors and Eonwoo Yoo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Conjectures Authors, Eonwoo Yoo
-/

/-
Copyright 2026 The Formal Conjectures Authors.
Modifications Copyright 2026 Eonwoo Yoo.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
/- Lean Pool adapted the imports and updated the code for its Lean and Mathlib version. -/

module

public import TauCeti.Combinatorics.DenseGraphLimits.HomDensity.Finite
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse

/-! # Homomorphism densities for finite graphs -/

@[expose] public section

open Finset SimpleGraph TauCeti.DenseGraphLimits

namespace SidorenkoConjecture

/-- In a finite graph, the edge density is the sum of degrees divided by the squared order. -/
theorem edgeDensity_eq_sum_degrees {W : Type*} [Fintype W]
    (G : SimpleGraph W) [DecidableRel G.Adj] :
    homDensityFin (completeGraph (Fin 2)) G =
      (∑ w, (G.degree w : ℝ)) / (Fintype.card W : ℝ) ^ 2 := by
  rw [completeGraph_eq_top, homDensityFin_top_fin_two]
  congr 1
  exact_mod_cast G.sum_degrees_eq_twice_card_edges.symm

lemma edgeCount_eq_zero_of_subsingleton {V : Type*} [Fintype V] [Subsingleton V]
    (H : SimpleGraph V) [DecidableRel H.Adj] : H.edgeFinset.card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro e he
  rw [mem_edgeFinset] at he
  induction e with
  | mk u v =>
    rw [mem_edgeSet] at he
    exact H.ne_of_adj he (Subsingleton.elim u v)

theorem sidorenko_tree_subsingleton {V W : Type} [Fintype V] [Fintype W]
    [Subsingleton V] [Nonempty W] (H : SimpleGraph V) (G : SimpleGraph W)
    [DecidableRel H.Adj] :
    homDensityFin (completeGraph (Fin 2)) G ^ H.edgeFinset.card ≤ homDensityFin H G := by
  rw [edgeCount_eq_zero_of_subsingleton H, pow_zero]
  have h : H = ⊥ := by
    ext v w
    simp only [bot_adj, iff_false]
    exact fun hadj => hadj.ne (Subsingleton.elim v w)
  rw [h, homDensityFin_bot_left]

/-- A nontrivial finite tree has a leaf whose removal leaves a tree with one fewer vertex. -/
theorem treeRemoveLeaf {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    {H : SimpleGraph V} (ht : H.IsTree) :
    ∃ (v : V) (u : ↑(({v} : Set V)ᶜ)), H.Adj v u ∧
      (∀ w, H.Adj v w → w = ↑u) ∧ (H.induce ({v} : Set V)ᶜ).IsTree ∧
      Fintype.card (↑(({v} : Set V)ᶜ)) + 1 = Fintype.card V := by
  classical
  obtain ⟨v, hv⟩ := ht.exists_vert_degree_one_of_nontrivial
  obtain ⟨u, hu, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hv
  refine ⟨v, ⟨u, hu.ne.symm⟩, hu, huniq, ⟨ht.connected.induce_compl_singleton_of_degree_eq_one hv,
    ht.isAcyclic.induce _⟩, ?_⟩
  rw [Fintype.card_compl_set, @Fintype.card_unique ↑({v} : Set V)]
  exact Nat.sub_add_cancel Fintype.card_pos

end SidorenkoConjecture
