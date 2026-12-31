/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.DegreeFibreSwitches.BoxMinimal
public import LeanPool.DegreeFibreSwitches.BoxDegrees

/-!
# Cutting a critical walk at a displayed vertex

A return at even distance would leave a nonempty balanced initial part
and a nonempty remainder. At odd distance a missing positive-width edge
would close each arc to a shorter balanced change.
-/

@[expose] public section
namespace DegreeBox

variable {n : Nat} {c : Caps n} {a b : Fin n} {u v : List (Fin n)}

/-- A missing edge between the ends of an odd arc rules out length one. -/
private theorem arc_bound (h : u.length % 2 = 0) (miss : edge a b ∉ walk a u b) :
    3 ≤ (evens (walk a u b)).length + (odds (walk a u b)).length := by
  rw [alt_length, walk_length]
  have pos : 0 < u.length := by
    cases u with
    | nil => exact False.elim (miss (by simp [walk]))
    | cons x xs => simp
  omega

private theorem close_arc (hc : Clean (walk a u b)) (h : u.length % 2 = 0)
    (ne : a ≠ b) : Same (evens (walk a u b)) (edge a b :: odds (walk a u b)) := by
  intro t
  rw [deg_cons_edge a b _ _ ne]
  exact odd_ends hc h t

/-- A critical walk has no proper even return to the start. A support edge
from the start to an odd position must occur somewhere on the walk. -/
theorem Critical.at_pair (h : Critical c a (u ++ b :: v)) :
    (u.length % 2 = 1 → a ≠ b) ∧
    (u.length % 2 = 0 → a ≠ b → 0 < c (edge a b) →
      edge a b ∈ walk a (u ++ b :: v) a) := by
  obtain ⟨len,U,m⟩ := h
  rw [List.length_append, List.length_cons] at len
  rw [walk_split] at m ⊢
  have clean : Clean (walk a u b ++ walk b v a) :=
    (clean_perm (alt_perm _)).mp
      (clean_append.mpr ⟨(fits_right m.left).1, (fits_right m.right).1⟩)
  obtain ⟨left,right⟩ := clean_append.mp clean
  constructor
  · intro hu eq
    subst b
    have even : (walk a u a).length % 2 = 0 := by rw [walk_length]; omega
    rw [evens_append_even _ _ even, odds_append_even _ _ even] at m
    have pos : 0 < (evens (walk a u a)).length + (odds (walk a u a)).length := by
      rw [alt_length, walk_length]
      omega
    obtain ⟨he,ho⟩ := m.whole (List.Perm.refl _) (List.Perm.refl _)
      (closed_same left hu) pos
    have rest := alt_length (walk a v a)
    rw [he, ho, List.length_nil, walk_length] at rest
    omega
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
    -- Odd first length exchanges the two colours on the second arc.
    rw [evens_append_odd _ _ odd] at m hr
    rw [odds_append_odd _ _ odd] at m hb
    have second : Same (edge a b :: odds (walk b v a)) (evens (walk b v a)) := by
      rw [edge_comm a b]
      exact fun t => (close_arc right hv (Ne.symm ne) t).symm
    have len₂ := arc_bound hv miss₂
    rw [Nat.add_comm] at len₂
    exact m.chord (List.Perm.refl _) (List.Perm.refl _) (edge_lt_iff.mpr ne) cap
      hr hb (close_arc left hu ne) second (arc_bound hu miss₁) len₂

end DegreeBox
