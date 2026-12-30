/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.IndependentDominationExtremal.GridTags

/-! The equality family is a connected simple graph. The grid vertices
are independent and the remaining vertices form two disjoint cliques. -/

@[expose] public section
namespace MaxInd.Grid

theorem adj_symm (t : Nat) : ∀ x y : Vertex t, adj x y → adj y x := by
  intro x y h
  cases x with
  | grid i j k =>
    cases y with
    | grid u v l => exact False.elim h
    | side b a l => exact h
  | side b a k =>
    cases y with
    | grid u v l => exact h
    | side c d l =>
      change b = c ∧ ¬ (a = d ∧ k = l) at h
      change c = b ∧ ¬ (d = a ∧ l = k)
      exact ⟨h.1.symm, fun e => h.2 ⟨e.1.symm, e.2.symm⟩⟩

theorem adj_irrefl (t : Nat) : ∀ x : Vertex t, ¬ adj x x := by
  intro x
  cases x with
  | grid i j k => exact fun h => h
  | side b a k =>
    change ¬ (b = b ∧ ¬ (a = a ∧ k = k))
    exact fun h => h.2 ⟨rfl, rfl⟩

/-- Distinct vertices on the same side are adjacent, even when their
tags coincide. -/
theorem clique_edge_of_ne {t : Nat} {b c : Bool} {a d : K} {k l : Fin (20*t)}
    (hbc : b = c) (hne : (Vertex.side b a k : Vertex t) ≠ .side c d l) :
    adj (Vertex.side b a k : Vertex t) (.side c d l) := by
  change b = c ∧ ¬ (a = d ∧ k = l)
  refine ⟨hbc, ?_⟩
  intro h
  apply hne
  obtain ⟨ha, hk⟩ := h
  cases hbc
  cases ha
  cases hk
  rfl

theorem grid_connected {t : Nat} (ht : 1 ≤ t) : connected (@adj t) := by
  classical
  intro x y
  let k₀ : Fin (20*t) := ⟨0, by omega⟩
  let center : Vertex t := .grid 0 0 ⟨0, ht⟩
  -- From one reached vertex, the entire clique is reachable.
  have move : ∀ (b : Bool) (a d : K) (k l : Fin (20*t)),
      Reach (@adj t) x (.side b a k) → Reach (@adj t) x (.side b d l) := by
    intro b a d k l h
    by_cases he : (Vertex.side b a k : Vertex t) = .side b d l
    · rw [← he]
      exact h
    · exact Reach.step h (clique_edge_of_ne rfl he)
  -- Each side has a tag visible to the center.
  have viaSide : ∀ (b : Bool) (a : K) (k : Fin (20*t)),
      Reach (@adj t) x (.side b a k) → Reach (@adj t) x center := by
    intro b a k h
    refine Reach.step (move b a (back (coord b 0 0) 4) k k₀ h) ?_
    exact back_seen (coord b 0 0)
  have toCenter : Reach (@adj t) x center := by
    cases x with
    | grid i j k =>
      apply viaSide false (back i 4) k₀
      refine Reach.step Reach.refl ?_
      exact back_seen i
    | side b a k => exact viaSide b a k Reach.refl
  have toSide : ∀ (b : Bool) (a : K) (k : Fin (20*t)),
      Reach (@adj t) x (.side b a k) := by
    intro b a k
    apply move b (back (coord b 0 0) 4) a k₀ k
    refine Reach.step toCenter ?_
    exact back_seen (coord b 0 0)
  cases y with
  | side b a k => exact toSide b a k
  | grid i j k =>
    refine Reach.step (toSide false (back i 4) k₀) ?_
    exact back_seen i

theorem grid_independent (t : Nat) : independent (@adj t) isGrid := by
  intro x y hx hy h
  cases x with
  | side b a k => exact hx
  | grid i j k =>
    cases y with
    | side c d l => exact hy
    | grid u v l => exact h

theorem grid_alpha {t : Nat} (ht : 1 ≤ t) :
    alphaTwo (@adj t) (fun x => ¬ isGrid x) := by
  let k₀ : Fin (20*t) := ⟨0, by omega⟩
  constructor
  · refine ⟨.side false 0 k₀, .side true 0 k₀, ?_, ?_, ?_, ?_⟩
    · exact fun h => h
    · exact fun h => h
    · intro h
      cases h
    · change ¬ (false = true ∧ ¬ ((0 : K) = 0 ∧ k₀ = k₀))
      intro h
      cases h.1
  · intro x y z hx hy hz hxy hyz hxz
    cases x with
    | grid i j k => exact False.elim (hx True.intro)
    | side b a k =>
      cases y with
      | grid i j l => exact False.elim (hy True.intro)
      | side c d l =>
        cases z with
        | grid i j m => exact False.elim (hz True.intro)
        | side e f m =>
          have h : b = c ∨ c = e ∨ b = e := by
            cases b <;> cases c <;> cases e <;> decide
          rcases h with h | h | h
          · exact Or.inl (clique_edge_of_ne h hxy)
          · exact Or.inr (Or.inl (clique_edge_of_ne h hyz))
          · exact Or.inr (Or.inr (clique_edge_of_ne h hxz))

end MaxInd.Grid
