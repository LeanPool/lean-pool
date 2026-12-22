/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.Reduce

/-! A bounded reachability computation for the small labelled graphs in
the certificate. Each iteration adds the neighbours of the current set. -/

@[expose] public section

namespace EN.Certificate

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Add the neighbours of every vertex in the current search set. -/
def addNeighbours (S : Finset V) : Finset V :=
  Finset.univ.filter fun v => v ∈ S ∨ ∃ u ∈ S, G.Adj u v

/-- The vertices reached from the start after the given number of search steps. -/
def reached (v : V) : ℕ → Finset V
  | 0 => {v}
  | n + 1 => addNeighbours G (reached v n)

private theorem reached_step_subset (v : V) (n : ℕ) : reached G v n ⊆ reached G v (n + 1) := by
  intro a ha
  simp [reached, addNeighbours, ha]

private theorem mem_reached_seed (v : V) (n : ℕ) : v ∈ reached G v n := by
  induction n with
  | zero => simp [reached]
  | succ n ih => exact reached_step_subset G v n ih

private theorem reachable_of_mem_reached (v : V) (n : ℕ) (u : V) (h : u ∈ reached G v n) :
    G.Reachable v u := by
  induction n generalizing u with
  | zero =>
    have he : u = v := by simpa [reached] using h
    subst u
    exact SimpleGraph.Reachable.rfl
  | succ n ih =>
    simp only [reached, addNeighbours, Finset.mem_filter, Finset.mem_univ, true_and] at h
    rcases h with h | ⟨a, ha, hu⟩
    · exact ih u h
    · exact (ih a ha).trans hu.reachable

private theorem card_reached_of_proper (hconn : G.Connected) (v : V) (n : ℕ)
    (hproper : reached G v n ≠ Finset.univ) : n + 1 ≤ (reached G v n).card := by
  induction n with
  | zero => simp [reached]
  | succ n ih =>
    have hsub := reached_step_subset G v n
    have hp : reached G v n ≠ Finset.univ := by
      intro he
      apply hproper
      exact Finset.eq_univ_of_forall fun u => hsub (he ▸ Finset.mem_univ u)
    obtain ⟨a, ha, b, hb, hab⟩ := cut_of_connected G hconn (reached G v n)
      ⟨v, mem_reached_seed G v n⟩ hp
    have hnext : b ∈ reached G v (n + 1) := by
      simp only [reached, addNeighbours, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Or.inr ⟨a, ha, hab⟩
    have hstrict : reached G v n ⊂ reached G v (n + 1) :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun he => hb (he ▸ hnext)⟩
    have hlt := Finset.card_lt_card hstrict
    have hle := ih hp
    omega

/-- Finite reachability detects connectedness after at most one step per vertex. -/
theorem connected_iff_reached :
    G.Connected ↔ ∃ v : V, reached G v (Fintype.card V) = Finset.univ := by
  constructor
  · intro hconn
    obtain ⟨v⟩ := hconn.nonempty
    refine ⟨v, ?_⟩
    by_contra hproper
    have hbig := card_reached_of_proper G hconn v _ hproper
    have hsmall := Finset.card_le_univ (reached G v (Fintype.card V))
    omega
  · rintro ⟨v, hv⟩
    have reach (u : V) : G.Reachable v u :=
      reachable_of_mem_reached G v _ u (hv ▸ Finset.mem_univ u)
    let _ : Nonempty V := ⟨v⟩
    exact ⟨fun a b => (reach a).symm.trans (reach b)⟩

end EN.Certificate

namespace EN.Certificate

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Stop expanding when the current layer covers every vertex, or when
the next layer has the same cardinality. Neighbour expansion is extensive,
so either test establishes a fixed point. -/
def reachUntil : ℕ → Finset V → Finset V
  | 0, s => s
  | k + 1, s =>
    if s.card = Fintype.card V then s else
    let t := addNeighbours G s
    if s.card = t.card then s else reachUntil k t

private theorem reach_fixed (v : V) (a k : ℕ)
    (h : reached G v (a + 1) = reached G v a) :
    reached G v (a + k) = reached G v a := by
  induction k with
  | zero => rfl
  | succ k ih => rw [← Nat.add_assoc, reached, ih]; exact h

theorem reachUntil_eq (v : V) (a k : ℕ) :
    reachUntil G k (reached G v a) = reached G v (a+k) := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    have hs := reached_step_subset G v a
    rw [reachUntil]
    split
    · rename_i h
      apply (reach_fixed G v a (k+1) _).symm
      exact (Finset.eq_of_subset_of_card_le hs
        (by rw [h]; apply Finset.card_le_univ)).symm
    · dsimp only
      split
      · rename_i h
        exact (reach_fixed G v a (k+1) (Finset.eq_of_subset_of_card_le hs h.ge).symm).symm
      · rw [show a + (k+1) = a+1+k by omega]
        exact ih (a+1)

theorem connected_iff_until :
    G.Connected ↔ ∃ v : V, (reachUntil G (Fintype.card V) {v}).card = Fintype.card V := by
  rw [connected_iff_reached]
  apply exists_congr
  intro v
  have he := reachUntil_eq G v 0 (Fintype.card V)
  rw [Nat.zero_add, reached] at he
  rw [he]
  constructor
  · intro h
    rw [h, Finset.card_univ]
  · intro h
    exact Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [h, Finset.card_univ])

end EN.Certificate
