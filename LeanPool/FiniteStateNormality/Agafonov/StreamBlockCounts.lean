/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.OccurrenceBound

/-!
# Stream Block Counts
-/

@[expose] public section

namespace Agafonov

@[simp] theorem prefixList_succ {α : Type u} (x : Nat → α) (n : Nat) :
    prefixList x (n + 1) = x 0 :: prefixList (fun i => x (i + 1)) n := by
  simp [prefixList, List.ofFn_succ]

/-- Splitting off the first possible starting position shifts the stream by one. -/
theorem blockCount_succ_head {b : Nat} (x : Nat → Fin b) (u : List (Fin b)) (n : Nat) :
    blockCount x u (n + 1) =
      (if prefixList x u.length == u then 1 else 0) +
        blockCount (fun i => x (i + 1)) u n := by
  simp only [blockCount, List.range_succ_eq_map, List.countP_cons, List.countP_map,
    Nat.zero_add]
  rw [Nat.add_comm]
  apply congrArg (fun a : Nat => (if prefixList x u.length == u then 1 else 0) + a)
  apply congrArg (fun p : Nat → Bool => (List.range n).countP p)
  funext i
  simp [Function.comp, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/-- A matching infinite-stream window is a prefix of every sufficiently long prefix. -/
theorem prefix_test_of_block_match {b : Nat} (x : Nat → Fin b) (u : List (Fin b))
    (h : prefixList x u.length = u) (n : Nat) :
    u.isPrefixOf (prefixList x (u.length + n)) = true := by
  apply List.isPrefixOf_iff_prefix.mpr
  refine ⟨prefixList (fun i => x (u.length + i)) n, ?_⟩
  rw [prefix_add, h]

/-- Counting `n` starting positions uses at most `n + |u|` symbols. -/
theorem blockCount_le_wordOccurrences {b : Nat} (x : Nat → Fin b)
    (u : List (Fin b)) (n : Nat) :
    blockCount x u n ≤ wordOccurrences u (prefixList x (n + u.length)) := by
  induction n generalizing x with
  | zero => simp [blockCount]
  | succ n ih =>
    have htail := ih (fun i => x (i + 1))
    have he : n + 1 + u.length = (n + u.length) + 1 := by omega
    have hind :
        (if prefixList x u.length == u then 1 else 0) ≤
        (if u.isPrefixOf (prefixList x (n + 1 + u.length)) then 1 else 0) := by
      by_cases hm : prefixList x u.length = u
      · have hp := prefix_test_of_block_match x u hm (n + 1)
        have hp' : u.isPrefixOf (prefixList x (n + 1 + u.length)) = true := by
          simpa only [Nat.add_comm] using hp
        simp [hm, hp']
      · simp [hm]
    rw [he, prefixList_succ] at hind
    rw [blockCount_succ_head, he, prefixList_succ, wordOccurrences]
    exact Nat.add_le_add hind htail

/-- The starting-position count is exactly additive across two consecutive ranges. -/
theorem blockCount_add {b : Nat} (x : Nat → Fin b) (u : List (Fin b)) (N n : Nat) :
    blockCount x u (N + n) = blockCount x u N +
      blockCount (fun i => x (N + i)) u n := by
  induction N generalizing x with
  | zero => simp [blockCount]
  | succ N ih =>
    rw [Nat.succ_add, blockCount_succ_head, blockCount_succ_head, ih]
    simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/-- There is at most one occurrence for each starting position. -/
theorem blockCount_le {b : Nat} (x : Nat → Fin b) (u : List (Fin b)) (n : Nat) :
    blockCount x u n ≤ n := by
  have h := List.countP_le_length (p := fun i => prefixList (fun j => x (i + j)) u.length == u)
    (l := List.range n)
  simpa [blockCount] using h

end Agafonov
