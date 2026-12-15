/-
Copyright (c) 2026 Eonwoo Yoo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eonwoo Yoo
-/
/- Modified by Lean Pool contributors for integration. -/
module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Prod

/-!
# Trimming incident edges

Keeps one edge at a vertex and lifts independent dominating sets through the reduction.
-/

@[expose] public section

namespace IndependentDominationCKKO.Proof

open Finset

variable {V : Type*}

/-- The neighbors of a vertex that belong to the active vertex set. -/
noncomputable def neighbors (G : SimpleGraph V) (s : Finset V) (v : V) : Finset V :=
  by classical exact s.filter (G.Adj v)

@[simp] theorem mem_neighbors {G : SimpleGraph V} {s : Finset V} {u v : V} :
    u ∈ neighbors G s v ↔ u ∈ s ∧ G.Adj v u := by classical simp [neighbors]

/-- An independent dominating set of the graph induced by the active vertices. -/
structure Witness (G : SimpleGraph V) (s I : Finset V) : Prop where
  sub : I ⊆ s
  independent : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y
  dominates : ∀ x ∈ s, x ∈ I ∨ ∃ y ∈ I, G.Adj x y

/-- Ordered adjacent pairs of active vertices. -/
noncomputable def arcs (G : SimpleGraph V) (s : Finset V) : Finset (V × V) :=
  by classical exact (s ×ˢ s).filter (fun p => G.Adj p.1 p.2)

@[simp] theorem mem_arcs {G : SimpleGraph V} {s : Finset V} {x y : V} :
    (x, y) ∈ arcs G s ↔ x ∈ s ∧ y ∈ s ∧ G.Adj x y := by
  classical simp [arcs, and_assoc]

/-- Retain only the edge to u at w, as in CKKO Lemma 2.1. -/
def trim (G : SimpleGraph V) (w u : V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ (x = w → y = u) ∧ (y = w → x = u)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem trim_neighbors_subset (G : SimpleGraph V) (s : Finset V) (w u x : V) :
    neighbors (trim G w u) s x ⊆ neighbors G s x := by
  intro y hy
  exact mem_neighbors.mpr ⟨(mem_neighbors.mp hy).1, (mem_neighbors.mp hy).2.1⟩

theorem trim_arcs_lt (G : SimpleGraph V) (s : Finset V) {w u : V} (hw : w ∈ s)
    (hm : 1 < (neighbors G s w).card) :
    (arcs (trim G w u) s).card < (arcs G s).card := by
  classical
  obtain ⟨z, hz, hzu⟩ : ∃ z ∈ neighbors G s w, z ≠ u := by
    by_contra! h
    have hs : neighbors G s w ⊆ {u} := fun y hy => by simpa using h y hy
    have := card_le_card hs
    simp at this
    omega
  apply card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · rintro ⟨a, b⟩ hab
    obtain ⟨ha, hb, he⟩ := mem_arcs.mp hab
    exact mem_arcs.mpr ⟨ha, hb, he.1⟩
  · intro he
    have hz' := mem_neighbors.mp hz
    have h : (w, z) ∈ arcs (trim G w u) s := he ▸ mem_arcs.mpr ⟨hw, hz'.1, hz'.2⟩
    exact hzu ((mem_arcs.mp h).2.2.2.1 rfl)

theorem trim_no_isolates (G : SimpleGraph V) (s : Finset V) {w u : V}
    (hw : w ∈ s) (hu : u ∈ neighbors G s w)
    (hn : ∀ x ∈ s, (neighbors G s x).Nonempty)
    (hl : ∀ x ∈ neighbors G s w, (neighbors G s x).card ≠ 1) :
    ∀ x ∈ s, (neighbors (trim G w u) s x).Nonempty := by
  intro x hx
  obtain ⟨huS, hwu⟩ := mem_neighbors.mp hu
  by_cases hxw : x = w
  · subst x
    exact ⟨u, mem_neighbors.mpr ⟨huS, hwu, fun _ => rfl, fun h => (hwu.ne h.symm).elim⟩⟩
  obtain ⟨y, hy⟩ := hn x hx
  obtain ⟨hyS, hxy⟩ := mem_neighbors.mp hy
  by_cases hyw : y = w
  · subst y
    have hne := hl x (mem_neighbors.mpr ⟨hx, hxy.symm⟩)
    by_contra hempty
    have hall : neighbors G s x = {w} := by
      ext z
      simp only [mem_neighbors, mem_singleton]
      constructor
      · rintro ⟨hz, hxz⟩
        by_contra hzw
        exact hempty ⟨z, mem_neighbors.mpr ⟨hz, hxz, fun h => (hxw h).elim, fun h => (hzw h).elim⟩⟩
      · rintro rfl
        exact ⟨hw, hxy⟩
    simp [hall] at hne
  · exact ⟨y, mem_neighbors.mpr ⟨hyS, hxy, fun h => (hxw h).elim, fun h => (hyw h).elim⟩⟩

/-- Recover an independent dominating set without increasing its cardinality. -/
theorem lift_trim (G : SimpleGraph V) (s I : Finset V) {w u : V}
    (hu : u ∈ neighbors G s w) (hI : Witness (trim G w u) s I) :
    ∃ J, Witness G s J ∧ J.card ≤ I.card := by
  classical
  obtain ⟨huS, hwu⟩ := mem_neighbors.mp hu
  by_cases hind : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y
  · refine ⟨I, ⟨hI.sub, hind, ?_⟩, le_rfl⟩
    intro x hx
    rcases hI.dominates x hx with h | ⟨y, hy, he⟩
    · exact Or.inl h
    · exact Or.inr ⟨y, hy, he.1⟩
  push Not at hind
  obtain ⟨a, ha, b, hb, hab⟩ := hind
  have hrest : ∀ x ∈ I.erase w, ∀ y ∈ I.erase w, ¬ G.Adj x y := by
    intro x hx y hy hxy
    obtain ⟨hxw, hx⟩ := mem_erase.mp hx
    obtain ⟨hyw, hy⟩ := mem_erase.mp hy
    exact hI.independent x hx y hy ⟨hxy, fun h => (hxw h).elim, fun h => (hyw h).elim⟩
  have hp : w ∈ I ∧ ∃ c ∈ I.erase w, G.Adj w c := by
    by_cases haw : a = w
    · subst a
      exact ⟨ha, b, mem_erase.mpr ⟨hab.ne.symm, hb⟩, hab⟩
    by_cases hbw : b = w
    · subst b
      exact ⟨hb, a, mem_erase.mpr ⟨haw, ha⟩, hab.symm⟩
    exact (hrest a (mem_erase.mpr ⟨haw, ha⟩) b (mem_erase.mpr ⟨hbw, hb⟩) hab).elim
  obtain ⟨hw, c, hc, hwc⟩ := hp
  have hdom : ∀ x ∈ s, x ≠ u → x ∈ I.erase w ∨ ∃ y ∈ I.erase w, G.Adj x y := by
    intro x hx hxu
    by_cases hxw : x = w
    · subst x
      exact Or.inr ⟨c, hc, hwc⟩
    rcases hI.dominates x hx with h | ⟨y, hy, hxy⟩
    · exact Or.inl (mem_erase.mpr ⟨hxw, h⟩)
    · exact Or.inr ⟨y, mem_erase.mpr ⟨fun hyw => hxu (hxy.2.2 hyw), hy⟩, hxy.1⟩
  by_cases h : ∃ y ∈ I.erase w, G.Adj u y
  · refine ⟨I.erase w, ⟨(erase_subset ..).trans hI.sub, hrest, ?_⟩, card_le_card (erase_subset ..)⟩
    intro x hx
    by_cases he : x = u
    · exact he ▸ Or.inr h
    · exact hdom x hx he
  · refine ⟨insert u (I.erase w), ⟨insert_subset huS ((erase_subset ..).trans hI.sub), ?_, ?_⟩, ?_⟩
    · intro x hx y hy hxy
      rcases mem_insert.mp hx with hxu | hxm <;> rcases mem_insert.mp hy with hyu | hym
      · exact hxy.ne (hxu.trans hyu.symm)
      · exact h ⟨_, hym, hxu ▸ hxy⟩
      · exact h ⟨_, hxm, hyu ▸ hxy.symm⟩
      · exact hrest _ hxm _ hym hxy
    · intro x hx
      by_cases he : x = u
      · exact Or.inl (mem_insert.mpr (.inl he))
      rcases hdom x hx he with hm | ⟨y, hy, hxy⟩
      · exact Or.inl (mem_insert_of_mem hm)
      · exact Or.inr ⟨y, mem_insert_of_mem hy, hxy⟩
    · exact (card_insert_le ..).trans (le_of_eq (card_erase_add_one hw))

end IndependentDominationCKKO.Proof
