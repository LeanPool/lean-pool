/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.DegreeFibreSwitches.IsoTurn
public import LeanPool.DegreeFibreSwitches.IsoCut

/-!
# Cutting an alternating trail at an internal occurrence

To apply the shorter-trail budget each part needs an explicit closed walk.
For two odd arcs the extra copy of the chord closes the first one in blue
and starts the second one in red.
-/

@[expose] public section
namespace DegreeBox.Upper

variable {n : Nat} {c : Caps n} {a b : Fin n} {w u v : List (Fin n)}

/-- Append the chord to an odd first arc and move it to the head of the blue list. -/
theorem closeFirst (hu : u.length % 2 = 0) :
    One (evens (walk a u b)) (edge a b :: odds (walk a u b)) := by
  have odd : (walk a u b).length % 2 = 1 := by rw [walk_length]; omega
  refine ⟨a, u ++ [b], ?_, ?_, ?_⟩
  · simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  · rw [walk_split, evens_append_odd _ _ odd]
    simp [walk]
  · rw [walk_split, odds_append_odd _ _ odd, show walk b [] a = [edge b a] by rfl,
      evens_cons, odds_nil, edge_comm b a]
    change ([edge a b] ++ odds (walk a u b)).Perm (odds (walk a u b) ++ [edge a b])
    exact List.perm_append_comm

/-- Prepend the red chord to the second arc, whose first original edge is blue. -/
theorem closeSecond (hv : v.length % 2 = 0) :
    One (edge a b :: odds (walk b v a)) (evens (walk b v a)) := by
  refine ⟨a, b :: v, ?_, ?_, ?_⟩
  · rw [List.length_cons]
    omega
  · simp [walk]
  · simp [walk]

-- The missing-edge bound follows BoxArcs.lean in the finite-box proof.
private theorem missing_bound (h : u.length % 2 = 0) (miss : edge a b ∉ walk a u b) :
    3 ≤ (evens (walk a u b)).length + (odds (walk a u b)).length := by
  rw [alt_length, walk_length]
  have pos : 0 < u.length := by
    cases u with
    | nil => exact False.elim (miss (by simp [walk]))
    | cons x xs => simp
  omega

/- The split and membership arguments adapt BoxArcs.lean in the
finite-box proof. Here evenCut and chord take witnesses of One for each shorter part. -/
/-- A walk over budget cannot return to its start at even distance. Every
positive-width edge from the start to a distinct odd-position label is used. -/
theorem Hard.at_pair (h : Hard c a (u ++ b :: v)) :
    (u.length % 2 = 1 → a ≠ b) ∧
    (u.length % 2 = 0 → a ≠ b → 0 < c (edge a b) →
      edge a b ∈ walk a (u ++ b :: v) a) := by
  obtain ⟨len,U,gap⟩ := h
  rw [List.length_append, List.length_cons] at len
  rw [walk_split] at gap ⊢
  constructor
  · intro hu eq
    subst b
    have hv : v.length % 2 = 1 := by omega
    have even : (walk a u a).length % 2 = 0 := by rw [walk_length]; omega
    rw [evens_append_even _ _ even, odds_append_even _ _ even] at gap
    exact gap.evenCut (List.Perm.refl _) (List.Perm.refl _)
      ⟨a, u, hu, List.Perm.refl _, List.Perm.refl _⟩
      ⟨a, v, hv, List.Perm.refl _, List.Perm.refl _⟩
  · intro hu ne cap
    by_cases used : edge a b ∈ walk a u b ++ walk b v a
    · exact used
    exfalso
    have hv : v.length % 2 = 0 := by omega
    have odd : (walk a u b).length % 2 = 1 := by rw [walk_length]; omega
    have miss₁ : edge a b ∉ walk a u b :=
      fun he => used (List.mem_append_left _ he)
    have miss₂ : edge b a ∉ walk b v a := by
      rw [edge_comm b a]
      exact fun he => used (List.mem_append_right _ he)
    have hr : edge a b ∉ evens (walk a u b ++ walk b v a) :=
      fun he => used ((alt_perm _).mem_iff.mp (List.mem_append_left _ he))
    have hb : edge a b ∉ odds (walk a u b ++ walk b v a) :=
      fun he => used ((alt_perm _).mem_iff.mp (List.mem_append_right _ he))
    rw [evens_append_odd _ _ odd] at gap hr
    rw [odds_append_odd _ _ odd] at gap hb
    have len₂ := missing_bound hv miss₂
    rw [Nat.add_comm] at len₂
    exact gap.chord (List.Perm.refl _) (List.Perm.refl _) (edge_lt_iff.mpr ne)
      cap hr hb (closeFirst hu) (closeSecond hv) (missing_bound hu miss₁) len₂

-- Transfer membership through rotation as in the finite-box proof in BoxRotate.lean.
/-- Apply the start-position test to arbitrary ordered positions in the cyclic word. -/
theorem Hard.regular (h : Hard c a w) : Regular c a w := by
  apply regular_of_positions
  intro pre s u t v eq
  obtain ⟨rot,p⟩ := h.restart eq
  rw [List.append_assoc, List.cons_append] at rot p
  have pair := rot.at_pair
  exact ⟨pair.1, fun he hn hc => p.mem_iff.mpr (pair.2 he hn hc)⟩

end DegreeBox.Upper
