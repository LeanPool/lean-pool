/-
Copyright (c) 2026 Quanyu Tang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang
-/

/- Modified by Lean Pool for integration and the pinned toolchain. -/

module

public import LeanPool.IrregularRegular.Threshold
public import LeanPool.IrregularRegular.Lattice
public import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Tactic

/-! The degree-count effect of adding one candidate edge. -/

public section

open Finset
open scoped BigOperators Sym2

namespace IrregularRegular

private theorem hist_as_sum {V : Type*} [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (i : ℕ) : (degreeCount H i : ℤ) = ∑ v, unitVec (H.degree v) i := by
  classical
  simp only [degreeCount, card_eq_sum_ones, sum_filter, Nat.cast_sum, unitVec]
  apply sum_congr rfl
  intro v _
  split <;> simp_all

private theorem neighbor_add_left {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (u v : V) (hne : u ≠ v) :
    (H ⊔ SimpleGraph.edge u v).neighborFinset u = insert v (H.neighborFinset u) := by
  ext z
  simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.sup_adj, SimpleGraph.edge_adj,
    mem_insert, true_and, hne, false_and, or_false]
  by_cases h : z = v
  · subst z; simp [hne]
  · simp [h]

/-- A single absent edge changes the histogram by the sum of the two increments. -/
theorem degreeCount_add_edge {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (u v : V) (hne : u ≠ v) (habs : ¬ H.Adj u v)
    (i : ℕ) : (degreeCount (H ⊔ SimpleGraph.edge u v) i : ℤ) - degreeCount H i =
      edgeMove (H.degree u) (H.degree v) i := by
  classical
  let K := H ⊔ SimpleGraph.edge u v
  have hn : v ∉ H.neighborFinset u := by simpa only [SimpleGraph.mem_neighborFinset] using habs
  have hn' : u ∉ H.neighborFinset v := by
    simpa only [SimpleGraph.mem_neighborFinset] using (fun h => habs (H.adj_symm h))
  have hdu : K.degree u = H.degree u + 1 := by
    simp only [K, ← SimpleGraph.card_neighborFinset_eq_degree]
    rw [neighbor_add_left H u v hne, card_insert_of_notMem hn]
  have hdv : K.degree v = H.degree v + 1 := by
    have hh : K.neighborFinset v = insert u (H.neighborFinset v) := by
      ext z
      simp only [K, SimpleGraph.mem_neighborFinset, SimpleGraph.sup_adj, SimpleGraph.edge_adj,
        mem_insert, hne.symm, false_and, true_and, false_or]
      by_cases hz : z = u
      · subst z; simp [hne.symm]
      · simp [hz]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hh, card_insert_of_notMem hn',
      SimpleGraph.card_neighborFinset_eq_degree]
  have hd_other (w : V) (hu : w ≠ u) (hv : w ≠ v) : K.degree w = H.degree w := by
    have hh : K.neighborFinset w = H.neighborFinset w := by
      ext z
      simp [K, SimpleGraph.mem_neighborFinset, SimpleGraph.edge_adj, hu, hv]
    exact congrArg Finset.card hh
  rw [hist_as_sum K i, hist_as_sum H i, ← sum_sub_distrib]
  let f w := unitVec (K.degree w) i - unitVec (H.degree w) i
  change (∑ w, f w) = _
  have huv : v ∈ (univ : Finset V).erase u := mem_erase.mpr ⟨hne.symm, mem_univ _⟩
  rw [← sum_erase_add univ f (mem_univ u), ← sum_erase_add _ f huv]
  have hz : ∑ w ∈ ((univ : Finset V).erase u).erase v, f w = 0 := by
    apply sum_eq_zero
    intro w hw
    have hw₁ := mem_erase.mp hw
    rw [show f w = unitVec (K.degree w) i - unitVec (H.degree w) i from rfl,
      hd_other w (mem_erase.mp hw₁.2).1 hw₁.1, sub_self]
  rw [hz, zero_add]
  simp only [f, hdu, hdv, edgeMove, increment, Pi.add_apply, Pi.sub_apply]
  abel

/-- A single present edge changes the histogram by the negative of the two
increments computed in the graph with that edge removed. -/
theorem degreeCount_delete_edge {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (u v : V) (h : H.Adj u v) (i : ℕ) :
    (degreeCount (H \ SimpleGraph.edge u v) i : ℤ) - degreeCount H i =
      -edgeMove ((H \ SimpleGraph.edge u v).degree u) ((H \ SimpleGraph.edge u v).degree v) i := by
  classical
  let E := SimpleGraph.edge u v
  let K := H \ E
  have hne : u ≠ v := h.ne
  have hEdge : E.Adj u v := (SimpleGraph.edge_adj ..).mpr ⟨Or.inl ⟨rfl, rfl⟩, hne⟩
  have hAbs : ¬ K.Adj u v := fun h' => h'.2 hEdge
  have hle : E ≤ H := (H.edge_le_iff).mpr (Or.inr h)
  have hK : K ⊔ E = H := by
    ext x y
    change (H.Adj x y ∧ ¬ E.Adj x y) ∨ E.Adj x y ↔ H.Adj x y
    exact ⟨fun he => he.elim And.left (fun hh => hle hh),
      fun hh => if ee : E.Adj x y then Or.inr ee else Or.inl ⟨hh, ee⟩⟩
  have he := degreeCount_add_edge K u v hne hAbs i
  have hc : degreeCount (K ⊔ E) i = degreeCount H i := by
    unfold degreeCount
    congr 1
    apply filter_congr
    intro w _
    have hp : (K ⊔ E).neighborFinset w = H.neighborFinset w := by
      ext z
      simp only [SimpleGraph.mem_neighborFinset, hK]
    change ((K ⊔ E).neighborFinset w).card = i ↔ (H.neighborFinset w).card = i
    rw [hp]
  change (degreeCount (K ⊔ E) i : ℤ) - degreeCount K i = _ at he
  rw [hc] at he
  change (degreeCount K i : ℤ) - degreeCount H i = _
  linarith only [he]

/-- Removing the edge from the graph is erasing the opposite endpoint from its neighbor set. -/
theorem neighborFinset_delete_edge {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (u v : V) :
    (H \ SimpleGraph.edge u v).neighborFinset u = (H.neighborFinset u).erase v := by
  ext w
  simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.sdiff_adj, SimpleGraph.edge_adj, mem_erase]
  constructor
  · intro ⟨hw, ha⟩
    refine ⟨?_, hw⟩
    rintro rfl
    exact ha ⟨Or.inl ⟨True.intro, rfl⟩, hw.ne⟩
  · intro ⟨hw, ha⟩
    refine ⟨ha, ?_⟩
    rintro ⟨⟨_, rfl⟩ | ⟨h, rfl⟩, hh⟩
    · exact hw rfl
    · exact hh rfl

/-- Apply one signed correction, where `true` means deletion. -/
def toggleCandidate {V : Type*} (H : SimpleGraph V) (u v : V) (p : Bool) : SimpleGraph V :=
  if p then H \ SimpleGraph.edge u v else H ⊔ SimpleGraph.edge u v

noncomputable instance {V : Type*} (H : SimpleGraph V) (u v : V) (p : Bool) :
    DecidableRel (toggleCandidate H u v p).Adj := Classical.decRel _

/-- In a signed candidate, the actual correction equals the requested degree-count change. -/
theorem toggleCandidate_hist {V : Type*} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) [DecidableRel H.Adj] (u v : V) (a b i : ℕ) (p : Bool)
    (h : IsCandidate G H u v a b p) :
    (degreeCount (toggleCandidate H u v p) i : ℤ) - degreeCount H i =
      if p then -edgeMove a b i else edgeMove a b i := by
  classical
  obtain ⟨hG, hp, hab⟩ := h
  have hab' : edgeMove ((H.neighborFinset u).erase v).card ((H.neighborFinset v).erase u).card =
    edgeMove a b := by
    rcases hab with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · rw [hl, hr]
    · rw [hl, hr]
      exact add_comm _ _
  cases p
  · have hn : ¬H.Adj u v := by simpa using hp
    have huv : v ∉ H.neighborFinset u := by simpa only [SimpleGraph.mem_neighborFinset] using hn
    have hvu : u ∉ H.neighborFinset v := by
      simp only [SimpleGraph.mem_neighborFinset]
      exact fun h' => hn (H.adj_symm h')
    rw [erase_eq_of_notMem huv, erase_eq_of_notMem hvu] at hab'
    rw [SimpleGraph.card_neighborFinset_eq_degree,
      SimpleGraph.card_neighborFinset_eq_degree] at hab'
    have hh := degreeCount_add_edge H u v hG.ne hn i
    rw [hab'] at hh
    simpa only [toggleCandidate, Bool.false_eq_true, ↓reduceIte] using hh
  · have hp' : H.Adj u v := by simpa using hp
    have hn1 := neighborFinset_delete_edge H u v
    have hn2 : (H \ SimpleGraph.edge u v).neighborFinset v = (H.neighborFinset v).erase u := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.sdiff_adj, SimpleGraph.edge_adj,
        mem_erase]
      by_cases h' : w = u
      · subst w; simp [hG.ne.symm]
      · simp [h', hG.ne.symm]
    have hh := degreeCount_delete_edge H u v hp' i
    have he : edgeMove ((H \ SimpleGraph.edge u v).degree u) ((H \ SimpleGraph.edge u v).degree v) =
      edgeMove a b := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
        hn1, hn2, hab']
    rw [he] at hh
    simpa only [toggleCandidate, ↓reduceIte] using hh

/-- Toggling a disjoint edge preserves all adjacency tests at this vertex. -/
theorem toggleCandidate_adj_of_ne {V : Type*} (H : SimpleGraph V) (u v w t : V)
    (h₁ : w ≠ u) (h₂ : w ≠ v) (p : Bool) :
    (toggleCandidate H u v p).Adj w t ↔ H.Adj w t := by
  have hn : ¬(SimpleGraph.edge u v).Adj w t := by simp [SimpleGraph.edge_adj, h₁, h₂]
  cases p <;> simp [toggleCandidate, SimpleGraph.sup_adj, SimpleGraph.sdiff_adj, hn]

/-- Each correction stays within the original graph. -/
theorem toggleCandidate_le {V : Type*} {G H : SimpleGraph V} (hH : H ≤ G)
    {u v : V} (he : G.Adj u v) (p : Bool) : toggleCandidate H u v p ≤ G := by
  cases p
  · exact sup_le hH ((G.edge_le_iff).mpr (Or.inr he))
  · exact (sdiff_le : H \ SimpleGraph.edge u v ≤ H).trans hH

end IrregularRegular
