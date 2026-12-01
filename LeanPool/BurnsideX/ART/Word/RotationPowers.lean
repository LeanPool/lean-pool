/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import LeanPool.BurnsideX.ART.Word.Powers

/-!
# Rotation of repeated and inverse words

These word-level bridges use existing list rotations and free-group operations.
They are independent of all paper-specific definitions and rank construction.
-/

@[expose] public section

namespace ART

/-- Moving one letter around a repeated word rotates every copy of its period.
The repetition count may be zero, and the period may be empty. -/
theorem rotate_one_flatten_replicate {α : Type*} (L : List α) (k : ℕ) :
    ((List.replicate k L).flatten).rotate 1 =
      (List.replicate k (L.rotate 1)).flatten := by
  cases k with
  | zero => simp only [List.replicate_zero, List.flatten_nil, List.rotate_nil]
  | succ k =>
    cases L with
    | nil => simp only [List.flatten_replicate_nil, List.rotate_nil]
    | cons a L =>
      have hrot : (a :: L).rotate 1 = L ++ [a] := by
        rw [List.rotate_cons_succ, List.rotate_zero]
      rw [hrot, List.replicate_succ, List.flatten_cons, List.cons_append,
        List.rotate_cons_succ, List.rotate_zero]
      have hswap : L ++ (List.replicate k (a :: L)).flatten =
          (List.replicate k (L ++ [a])).flatten ++ L :=
        append_flatten_replicate_swap [a] L k
      rw [hswap]
      simp only [List.replicate_succ', List.flatten_append, List.flatten_singleton,
        List.append_assoc]

/-- Any rotation of a repeated word is the same repetition of the rotated
period. Iterating the one-letter identity avoids additional divisibility cases. -/
theorem rotate_flatten_replicate {α : Type*} (L : List α) (k i : ℕ) :
    ((List.replicate k L).flatten).rotate i =
      (List.replicate k (L.rotate i)).flatten := by
  induction i generalizing L with
  | zero => simp only [List.rotate_zero]
  | succ i ih =>
    rw [← List.rotate_rotate _ i 1, ih, rotate_one_flatten_replicate, List.rotate_rotate]

/-- A cyclic rotation occurs across the seam of two consecutive copies. -/
theorem rotate_isInfix_double {α : Type*} (L : List α) (i : ℕ) :
    L.rotate i <:+: L ++ L := by
  let P := L.take (i % L.length)
  let Q := L.drop (i % L.length)
  have hcut : P ++ Q = L := List.take_append_drop _ _
  have hrot : L.rotate i = Q ++ P := List.rotate_eq_drop_append_take_mod
  refine ⟨P, Q, ?_⟩
  rw [hrot]
  calc
    _ = (P ++ Q) ++ (P ++ Q) := by simp only [List.append_assoc]
    _ = _ := by rw [hcut]

/-- Word inversion reverses the rotation direction. The shift is reduced
modulo the original word length, including the empty-word case. -/
theorem invRev_rotate {α : Type*} (L : List (α × Bool)) (i : ℕ) :
    FreeGroup.invRev (L.rotate i) =
      (FreeGroup.invRev L).rotate (L.length - i % L.length) := by
  simp only [FreeGroup.invRev, List.map_rotate, List.reverse_rotate, List.length_map]

/-- For a cyclically reduced element, rotating its period before taking a
power agrees with rotating the literal word of that power. -/
theorem pow_mk_rotate_of_cyclicallyReduced {α : Type*} [DecidableEq α]
    (a : FreeGroup α) (ha : FreeGroup.IsCyclicallyReduced a.toWord) (N i : ℕ) :
    (FreeGroup.mk (a.toWord.rotate i)) ^ N = FreeGroup.mk ((a ^ N).toWord.rotate i) := by
  rw [FreeGroup.pow_mk, word_pow_of_cyclicallyReduced a ha N, rotate_flatten_replicate]

end ART
