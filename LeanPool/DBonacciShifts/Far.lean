/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.DBonacciShifts.Nearby

/-!
# Collisions at large offsets

At every large offset the zero row and the top row collide at some height.
-/

@[expose] public section

namespace Multinacci.Probes
open CanonicalPoint

variable {d : ℕ}

variable {i t k r : ℕ}

/-- Length of the reversed zero block at the indicated depth. -/
def boundary (t i : ℕ) := (revBlock (t + 2) (i + (t + 1)) 0).length

theorem step_segment (i t : ℕ) :
    revBlock (t + 2) (i + (t + 2)) 0 =
      revMap (t + 2) i (core (t + 1) ++ [t + 1]) ++ revMap (t + 2) i (core (t + 1)) := by
  rw [← rev_depth, reset (by omega) (by omega), core,
    show core (t + 1) ++ (t + 1) :: core (t + 1) =
      (core (t + 1) ++ [t + 1]) ++ core (t + 1) by simp, rev_sum]

theorem boundary_left (t i : ℕ) :
    (revMap (t + 2) i (core (t + 1) ++ [t + 1])).length = boundary t i := by
  unfold boundary
  rw [← rev_depth, uncut (by omega), Nat.zero_add, rev_sum]
  simp [revMap, tile, Nat.add_comm]

theorem boundary_right (t i : ℕ) :
    (revBlock (t + 2) (i + (t + 2)) (t + 1)).length = boundary t i := by
  rw [← rev_depth, top_full]
  unfold boundary
  rw [← rev_depth, uncut (by omega), Nat.zero_add]

theorem boundary_add (t i : ℕ) : boundary t (i + 1) =
    boundary t i + (revMap (t + 2) i (core (t + 1))).length := by
  unfold boundary
  rw [show i + 1 + (t + 1) = i + (t + 2) by omega, step_segment, List.length_append, boundary_left]
  rfl

theorem segment_right (t i : ℕ) :
    revBlock (t + 2) (i + (t + 2)) (t + 1) ++ revMap (t + 2) i (core (t + 1)) <+:
    row (t + 2) (i + (t + 2)) (t + 1) := by
  simp only [row, revMap, pair, show t + 1 ≠ 0 by omega, ↓reduceIte,
    List.flatMap_cons, List.flatMap_nil, List.append_nil]
  apply put
  change revMap (t + 2) i (core (t + 1)) <+: revBlock (t + 2) (i + (t + 2)) 0
  rw [← rev_depth, reset (by omega) (by omega), core]
  exact rev_prefix i ⟨_, rfl⟩

theorem cover (lo : 2 ^ (t + 1) ≤ k) : ∃ i, boundary t i ≤ k ∧ k < boundary t (i + 1) := by
  have base : boundary t 0 ≤ k := by
    unfold boundary
    rwa [Nat.zero_add, uncut (by omega), tile_size]
  have high : k < boundary t k := by
    unfold boundary
    rw [rev_len]
    have := grow (show 2 ≤ t + 2 by omega) (k + (t + 1))
    omega
  suffices ∀ n, k < boundary t n → ∃ i, boundary t i ≤ k ∧ k < boundary t (i + 1) from
    this k high
  intro n
  induction n with
  | zero => omega
  | succ n ih =>
    intro h
    by_cases e : boundary t n ≤ k
    · exact ⟨n, e, h⟩
    · exact ih (by omega)

theorem far (h : ∀ j, Test (t + 2) j k) : k < 2 ^ (t + 1) := by
  by_contra! f
  obtain ⟨i, lo, hi⟩ := cover f
  have p := row_has (t + 2) (i + (t + 2)) 0
  rw [step_segment] at p
  rw [boundary_add] at hi
  have e : 0 = t + 1 := by
    refine Test.on_prefix (h _) (by omega) (by omega) p (segment_right t i) ?_ ?_ ?_
    · rwa [List.length_append, boundary_left]
    · rwa [List.length_append, boundary_right]
    rw [List.getElem?_append_right (by rwa [boundary_left]),
        List.getElem?_append_right (by rwa [boundary_right]), boundary_left, boundary_right]
  omega

/-- The offset is the cut or the second permitted position above it. -/
def Hit (d r j : ℕ) : Prop :=
  j = cut d r ∨ (d - 1 ≤ r ∧ j = cut d r + 2 ^ (d - 2))

theorem necessity (hd : 2 ≤ d) (s : Separates d r k) : Hit d r k := by
  obtain ⟨t, rfl⟩ : ∃ t, d = t + 2 := ⟨d - 2, by omega⟩
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (s.minimum hd)
  have h : ∀ j, Test (t + 2) j u := s.all_tests hd
  rcases nearby (h _) (far h) with e | e
  · exact Or.inl (by rw [e, Nat.add_zero])
  · subst u
    exact Or.inr ⟨late hd s, rfl⟩

end Multinacci.Probes
