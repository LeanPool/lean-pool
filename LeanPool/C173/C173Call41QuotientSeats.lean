/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173Call41MaskCount

/-! Give each actual identity class one of the four original seats, and
translate all selected adjacency occurrences to the native mask seats. -/

@[expose] public section
namespace C173.Call41

open Call05 (verts)
open Call32 (Mask fullMask)
open Call35 (Atom Row identityPairs feasibleAtom feasible_row_iff)

/-- Choose an original representative of a literal identity quotient. -/
noncomputable def representative {n : Nat} (r : Row (Fin n))
    (q : Quot (identityPairs r)) : Fin n :=
  Classical.choose (Quot.exists_rep q)

private theorem representative_spec {n : Nat} (r : Row (Fin n))
    (q : Quot (identityPairs r)) :
    Quot.mk _ (representative r q) = q := Classical.choose_spec (Quot.exists_rep q)

/-- Each distinct identity class occupies one original finite label, viewed
in the four-slot comparison. This does not require a site map to be injective. -/
noncomputable def seat {n : Nat} (r : Row (Fin n)) (hn : n ≤ 4) (i : Fin n) : Fin 4 :=
  Fin.castLE hn (representative r (Quot.mk _ i))

/-- Seats coincide precisely for the actual quotient, not for coincident
images of independently labeled sites. -/
theorem seat_eq_iff {n : Nat} (r : Row (Fin n)) (hn : n ≤ 4) (i j : Fin n) :
    seat r hn i = seat r hn j ↔ Quot.mk (identityPairs r) i = Quot.mk _ j := by
  constructor
  · intro e
    have he : representative r (Quot.mk _ i) = representative r (Quot.mk _ j) :=
      Fin.ext (congrArg (fun k : Fin 4 ↦ k.val) e)
    rw [← representative_spec r (Quot.mk _ i),
      ← representative_spec r (Quot.mk _ j), he]
  · intro e
    unfold seat
    rw [e]

/-- A seat is live if selected by a quotient class. Other slots are padding. -/
def live {n : Nat} (r : Row (Fin n)) (hn : n ≤ 4) (k : Fin 4) : Prop :=
  ∃ i, seat r hn i = k

/-- An adjacency loop is created exactly when a selected adjacency pair has
both endpoints in a single actual quotient class. -/
def hasLoop {n : Nat} (r : Row (Fin n)) (hn : n ≤ 4) : Prop :=
  ∃ i j, Atom.pair .adjacency i j ∈ r ∧ seat r hn i = seat r hn j

/-- An unordered native seat pair is selected if at least one adjacency
occurrence lands there. Repeated pairs are therefore collapsed by existence. -/
def hasEdge {n : Nat} (r : Row (Fin n)) (hn : n ≤ 4) (k l : Fin 4) : Prop :=
  ∃ i j, Atom.pair .adjacency i j ∈ r ∧
    ((seat r hn i = k ∧ seat r hn j = l) ∨ (seat r hn i = l ∧ seat r hn j = k))

/-- The six flags are read from literal original endpoints after quotienting. -/
noncomputable def rowMask {n : Nat} (r : Row (Fin n)) (hn : n ≤ 4) : Mask := by
  classical
  exact (decide (hasEdge r hn 0 1), decide (hasEdge r hn 0 2), decide (hasEdge r hn 1 2),
    decide (hasEdge r hn 0 3), decide (hasEdge r hn 1 3), decide (hasEdge r hn 2 3))

private theorem fin4_pairs : ∀ i j : Fin 4, i < j →
    (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) ∨
    (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3) := by
  decide +kernel

/-- Meaning of the mask on an unrestricted padded four-site assignment. -/
theorem rowMask_iff {n : Nat} (r : Row (Fin n)) (hn : n ≤ 4)
    (adj : Nat → Nat → Bool) (g : Fin 4 → Nat) :
    acceptsMask adj (rowMask r hn) g = true ↔
      ∀ i j : Fin 4, i < j → hasEdge r hn i j → adj (g i) (g j) = true := by
  classical
  have hp : ∀ i j : Fin 4,
      (!decide (hasEdge r hn i j) || adj (g i) (g j)) = true ↔
        (hasEdge r hn i j → adj (g i) (g j) = true) := by
    intro i j
    by_cases h : hasEdge r hn i j <;> simp [h]
  simp only [rowMask, acceptsMask, Bool.and_eq_true, hp]
  constructor
  · intro h i j hij
    rcases fin4_pairs i j hij with hp | hp | hp | hp | hp | hp <;>
      obtain ⟨rfl,rfl⟩ := hp
    · exact h.1.1
    · exact h.1.2.1
    · exact h.1.2.2
    · exact h.2.1.1
    · exact h.2.1.2
    · exact h.2.2
  · intro h
    exact ⟨⟨h 0 1 (by decide),h 0 2 (by decide),h 1 2 (by decide)⟩,
      ⟨h 0 3 (by decide),h 1 3 (by decide)⟩,h 2 3 (by decide)⟩

/-- For an undirected graph, the mask tests exactly the original adjacency
occurrences, provided the identity quotient creates no loop. -/
theorem rowMask_original {n : Nat} (r : Row (Fin n)) (hn : n ≤ 4)
    (adj : Nat → Nat → Bool) (g : Fin 4 → Nat)
    (hg : ∀ i j, adj (g i) (g j) = adj (g j) (g i)) (hloop : ¬hasLoop r hn) :
    acceptsMask adj (rowMask r hn) g = true ↔
      ∀ i j, Atom.pair .adjacency i j ∈ r → adj (g (seat r hn i)) (g (seat r hn j)) = true := by
  rw [rowMask_iff]
  constructor
  · intro h i j hij
    rcases Nat.lt_trichotomy (seat r hn i).val (seat r hn j).val with hlt | he | hgt
    · exact h _ _ hlt ⟨i,j,hij,Or.inl ⟨rfl,rfl⟩⟩
    · exact (hloop ⟨i,j,hij,Fin.ext he⟩).elim
    · rw [hg]
      exact h _ _ hgt ⟨i,j,hij,Or.inr ⟨rfl,rfl⟩⟩
  · rintro h k l _ ⟨i,j,hij,hs | hs⟩
    · rw [← hs.1, ← hs.2]
      exact h i j hij
    · rw [← hs.2, ← hs.1, hg]
      exact h i j hij

/-- A full quotient mask requires four live seats, independently of the
image coincidences allowed by incomplete masks. -/
theorem fullMask_all_live {n : Nat} (r : Row (Fin n)) (hn : n ≤ 4)
    (h : rowMask r hn = fullMask) : ∀ k, live r hn k := by
  classical
  have he01 : hasEdge r hn 0 1 := of_decide_eq_true (congrArg Prod.fst h)
  have he23 : hasEdge r hn 2 3 := of_decide_eq_true
    (congrArg (fun q : Mask ↦ q.2.2.2.2.2) h)
  have used : ∀ k l, hasEdge r hn k l → live r hn k ∧ live r hn l := by
    rintro k l ⟨i,j,_,hs | hs⟩
    · exact ⟨⟨i,hs.1⟩,⟨j,hs.2⟩⟩
    · exact ⟨⟨j,hs.2⟩,⟨i,hs.1⟩⟩
  have ha := used _ _ he01
  have hb := used _ _ he23
  intro k
  have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 :=
    (show ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by decide +kernel) k
  rcases hk with rfl | rfl | rfl | rfl
  · exact ha.1
  · exact ha.2
  · exact hb.1
  · exact hb.2

end C173.Call41
