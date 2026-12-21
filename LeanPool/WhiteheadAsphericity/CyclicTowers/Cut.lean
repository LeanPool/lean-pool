/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.CyclicTowers.Bipolar
public import LeanPool.WhiteheadAsphericity.CyclicTowers.Counting

/-!
# Partitions of turn graphs (adapted from CyclicTowers.Cut)

A vertex partition S and a distinguished direction i in S, with opposite
outside S, permit contracting the original letter after inserting a new
edge. A crossing is counted at its unique end in S. Occurrences, not edges
of the simple turn graph, determine the new lengths.

The topological justification for the move is an input: `NoReducingPartition`
states that no such profile lowers the complexity of the chosen diagram.
-/

@[expose] public section

open Finset CyclicTowers.Bipolar

namespace CyclicTowers.Counting.Diagram

variable {D A V E J P : Type*} (X : Diagram D A V E J P)
variable [DecidableEq D]

/-- Basic properties of the (non-isolated) connected components of a
simple turn graph. Opposite closure and absence of cut vertices are *not*
among the assumptions. -/
structure TurnComponents (d : ℕ) (cs : Finset (Finset D)) : Prop where
  nonempty : ∀ C ∈ cs, C.Nonempty
  separate : (↑cs : Set (Finset D)).PairwiseDisjoint id
  cover : ∀ i j, X.Adj d i j → ∃ C ∈ cs, i ∈ C
  used : ∀ C ∈ cs, ∀ i ∈ C, ∃ j, X.Adj d i j
  closed : ∀ C ∈ cs, ∀ i ∈ C, ∀ j, X.Adj d i j → j ∈ C
  symm : ∀ i j, X.Adj d i j → X.Adj d j i
  connected : ∀ C ∈ cs, Connected (X.Adj d) C

/-- Count the active occurrences whose two directions lie on opposite sides of the cut. -/
def crossings (S : Finset D) (d : ℕ) : ℕ :=
  ∑ i ∈ S, ((X.positions (X.letter i) d).filter fun p => X.other i p ∉ S).card

/-- All crossings come from the distinguished direction, at this level
and at every higher level. -/
theorem crossings_at_pivot {S : Finset D} {i : D} {d t : ℕ}
    (hi : i ∈ S) (ht : d ≤ t)
    (close : ∀ x ∈ S, x ≠ i → ∀ y, X.Adj d x y → y ∈ S) :
    X.crossings S t =
    ((X.positions (X.letter i) t).filter fun p => X.other i p ∉ S).card := by
  apply sum_eq_single_of_mem i hi
  intro x hx hxi
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro p hp
  obtain ⟨hp',hn⟩ := mem_filter.mp hp
  exact hn (close _ hx hxi _ (X.adj_nested ht ⟨p,hp',rfl⟩))



/-- No partition at an active level decreases the word-length profile. -/
def NoReducingPartition (M : ℕ) : Prop :=
  ∀ (i : D) (S : Finset D), i ∈ S → X.opp i ∉ S →
    ∀ d ∈ Icc 1 M, (∀ x ∈ S, x ≠ i → ∀ y, X.Adj d x y → y ∈ S) →
      (∃ j ∈ S, X.Adj d i j) → False

variable {M d : ℕ} {cs : ℕ → Finset (Finset D)}

omit [DecidableEq D] in
theorem opposite_components (minimal : X.NoReducingPartition M)
    (hd : d ∈ Icc 1 M) {blocks : Finset (Finset D)} (H : X.TurnComponents d blocks) :
    X.Components d blocks where
  nonempty := H.nonempty
  separate := H.separate
  cover := H.cover
  closed := H.closed
  opposite := by
    intro C hC i hi
    by_contra hn
    obtain ⟨j,hj⟩ := H.used C hC i hi
    exact minimal i C hi hn d hd (fun x hx _ => H.closed C hC x hx)
      ⟨j,H.closed _ hC _ hi _ hj,hj⟩

/-- The vertex-splitting argument of Lemma 4.2 in the Whitehead preprint
rules out a cut vertex as in Corollary 4.3(a). Isolate a closed nonempty
part of the component that omits the pivot and its opposite. -/
theorem no_cut (minimal : X.NoReducingPartition M)
    (hd : d ∈ Icc 1 M) {blocks : Finset (Finset D)} (H : X.TurnComponents d blocks)
    (C : Finset D) (hC : C ∈ blocks) (i : D) :
    Connected (X.Adj d) (C.erase i) := by
  by_cases hi : i ∈ C
  case neg => rw [erase_eq_of_notMem hi]; exact H.connected _ hC
  by_contra bad
  obtain ⟨W,hw,ne,avoid,closed⟩ := componentAway H.symm bad (X.opp i)
  have no_i : i ∉ W := fun hw' => (mem_erase.mp (hw hw')).1 rfl
  have no_opp : X.opp i ∉ insert i W := by
    intro h
    rcases mem_insert.mp h with he|he
    · have hbool := congrArg (fun x => (X.direction x).2) he
      simp only [opp, Equiv.apply_symm_apply] at hbool
      cases h : (X.direction i).2 <;> simp [h] at hbool
    · exact avoid he
  apply minimal i (insert i W) (mem_insert_self _ _) no_opp d hd
  · intro x hx hxi y hxy
    have hxw := (mem_insert.mp hx).resolve_left hxi
    by_cases h : y = i
    · exact mem_insert.mpr (.inl h)
    · have hy := H.closed C hC x (mem_erase.mp (hw hxw)).2 y hxy
      exact mem_insert.mpr (.inr (closed x hxw y (mem_erase.mpr ⟨h,hy⟩) hxy))
  · by_contra hn
    apply no_i
    apply H.connected C hC W (fun x hx => (mem_erase.mp (hw hx)).2) ne _ hi
    intro x hx y hy hxy
    by_cases h : y = i
    · subst y
      exact False.elim (hn ⟨x,mem_insert.mpr (.inr hx),H.symm _ _ hxy⟩)
    · exact closed x hx y (mem_erase.mpr ⟨h,hy⟩) hxy

/-- Output ready for the simultaneous bipolar order. Parent containment
is proved from the multiplicities and the two connectivity properties. -/
theorem turnFamily (minimal : X.NoReducingPartition M)
    (H : ∀ d ∈ Icc 1 M, X.TurnComponents d (cs d)) :
    CyclicTowers.Bipolar.Family M cs X.Adj where
  symm := fun d hd => (H d hd).symm
  unique := by
    intro d hd C hC B hB x hx hx'
    by_contra hne
    exact disjoint_left.mp ((H d hd).separate hC hB hne) hx hx'
  connected := fun d hd => (H d hd).connected
  noCut := fun d hd => X.no_cut minimal hd (H d hd)
  parent := by
    intro d hd e he hde C hC
    obtain ⟨x,hx⟩ := (H e he).nonempty _ hC
    obtain ⟨y,hxy⟩ := (H e he).used C hC x hx
    obtain ⟨B,hB,hxB⟩ := (H d hd).cover _ _ (X.adj_nested hde hxy)
    refine ⟨B,hB,?_⟩
    have incl : C ⊆ C ∩ B := by
      apply (H e he).connected C hC (C ∩ B) inter_subset_left
        ⟨x,mem_inter.mpr ⟨hx,hxB⟩⟩
      intro i hi j hj hij
      exact mem_inter.mpr ⟨hj,(H d hd).closed _ hB _ (mem_inter.mp hi).2 _
        (X.adj_nested hde hij)⟩
    exact Subset.trans incl inter_subset_right
  mono := fun _ _ _ _ hde _ _ => X.adj_nested hde

end CyclicTowers.Counting.Diagram
