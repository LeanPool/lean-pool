/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import LeanPool.BurnsideX.ART.Primitive
public import Mathlib.Data.Finset.Basic

/-! # Elementary ingredients for the six-word winner comparison -/

@[expose] public section

namespace ART

/-- Adding either endpoint letter, or reversing orientation, cannot shorten
the central word in the six-word comparison set. -/
theorem six_side_words_min_length {α : Type*} [DecidableEq α]
    (u c d x : List (α × Bool))
    (hx : x ∈ ({u, FreeGroup.invRev u, c ++ u, u ++ d,
      FreeGroup.invRev u ++ FreeGroup.invRev c,
      FreeGroup.invRev d ++ FreeGroup.invRev u} : Finset (List (α × Bool)))) :
    u.length ≤ x.length := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact le_rfl
  · rw [FreeGroup.invRev_length]
  · simp only [List.length_append]
    omega
  · simp only [List.length_append]
    omega
  · simp only [List.length_append, FreeGroup.invRev_length]
    omega
  · simp only [List.length_append, FreeGroup.invRev_length]
    omega

/-- A member of minimum possible length in a six-word comparison set is
the central word or its inverse; any attached endpoint is then empty. -/
theorem six_side_words_minimal_eq {α : Type*} [DecidableEq α]
    (u c d x : List (α × Bool))
    (hx : x ∈ ({u, FreeGroup.invRev u, c ++ u, u ++ d,
      FreeGroup.invRev u ++ FreeGroup.invRev c,
      FreeGroup.invRev d ++ FreeGroup.invRev u} : Finset (List (α × Bool))))
    (hlen : x.length ≤ u.length) : x = u ∨ x = FreeGroup.invRev u := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · have hc : c = [] := List.eq_nil_of_length_eq_zero (by
      simp only [List.length_append] at hlen
      omega)
    exact Or.inl (by rw [hc, List.nil_append])
  · have hd : d = [] := List.eq_nil_of_length_eq_zero (by
      simp only [List.length_append] at hlen
      omega)
    exact Or.inl (by rw [hd, List.append_nil])
  · have hc : c = [] := List.eq_nil_of_length_eq_zero (by
      simp only [List.length_append, FreeGroup.invRev_length] at hlen
      omega)
    exact Or.inr (by rw [hc]; exact List.append_nil _)
  · have hd : d = [] := List.eq_nil_of_length_eq_zero (by
      simp only [List.length_append, FreeGroup.invRev_length] at hlen
      omega)
    exact Or.inr (by rw [hd]; rfl)

/-- An odd power of a primitive free-group element is not a square.
Commutation with that power puts the proposed square root in the primitive
element's cyclic subgroup, and uniqueness of integer powers gives parity. -/
theorem IsPrimitive.odd_pow_ne_square {m : ℕ} {a : FreeGroup (Fin m)}
    (ha : IsPrimitive a) (n : ℕ) (hn : Odd n) (hnpos : 0 < n)
    (z : FreeGroup (Fin m)) : a ^ n ≠ z ^ 2 := by
  intro hsq
  have hcomm : Commute z (a ^ n) := by
    rw [hsq]
    exact Commute.self_pow z 2
  have hcommBase := commute_of_commute_pow z a n (by omega) hcomm
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp
    ((commute_iff_mem_zpowers_of_isPrimitive z a ha).mp hcommBase)
  have heq : a ^ (k + k) = a ^ (n : ℤ) := by
    calc
      _ = z * z := by rw [zpow_add, hk]
      _ = z ^ 2 := (pow_two z).symm
      _ = a ^ n := hsq.symm
      _ = a ^ (n : ℤ) := (zpow_natCast a n).symm
  have hexp : k + k = (n : ℤ) := IsMulTorsionFree.zpow_right_injective ha.ne_one heq
  obtain ⟨j, hj⟩ := hn
  omega

end ART
