/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Relators.Basic
public import LeanPool.BurnsideX.ART.Word.PeriodicPrefixes

/-! # Uniqueness of aligned periods of long rank occurrences -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Sixteen periods determine the aligned rank-j root uniquely, even when the
second candidate period is longer than the occurrence. The same-rank overlap
bound is applied to a common prefix fitting into the n-th powers of both roots. -/
theorem eq_of_aligned_rank_periods_long {m : ℕ} (n j : ℕ)
    (hn : 16 ≤ n) (hj : 0 < j) (a b : FreeGroup (Fin m))
    (ha : a ^ n ∈ relators n j) (hb : b ^ n ∈ relators n j)
    (u : List (Fin m × Bool)) (K M : ℕ)
    (hua : u <+: (List.replicate K a.toWord).flatten)
    (hub : u <+: (List.replicate M b.toWord).flatten)
    (hlong : 16 * a.toWord.length ≤ u.length) : a = b := by
  by_contra hne
  have hacyc := (root_properties_of_pow_mem_relators n j (by omega) hj a ha).2
  have hbcyc := (root_properties_of_pow_mem_relators n j (by omega) hj b hb).2
  let l := 16 * min a.toWord.length b.toWord.length
  let c := u.take l
  have hlenu : l ≤ u.length :=
    (Nat.mul_le_mul_left 16 (min_le_left _ _)).trans hlong
  have hclen : c.length = l := by
    simp only [c, List.length_take, Nat.min_eq_left hlenu]
  have hcu : c <+: u := List.take_prefix l u
  have hla : c.length ≤ n * a.toWord.length := by
    rw [hclen]
    exact (Nat.mul_le_mul_left 16 (min_le_left _ _)).trans
      (Nat.mul_le_mul_right a.toWord.length hn)
  have hlb : c.length ≤ n * b.toWord.length := by
    rw [hclen]
    exact (Nat.mul_le_mul_left 16 (min_le_right _ _)).trans
      (Nat.mul_le_mul_right b.toWord.length hn)
  have hca : c <+: (a ^ n).toWord := by
    rw [word_pow_of_cyclicallyReduced a hacyc n]
    exact prefix_replicate_of_prefix_length_le a.toWord c K n (hcu.trans hua) hla
  have hcb : c <+: (b ^ n).toWord := by
    rw [word_pow_of_cyclicallyReduced b hbcyc n]
    exact prefix_replicate_of_prefix_length_le b.toWord c M n (hcu.trans hub) hlb
  by_cases hablen : a.toWord.length ≤ b.toWord.length
  · have hsmall := relators_same_rank_smallCancellation n j (by omega) hj
      a b ha hb hne hablen c hca hcb
    have hlt := (lt_min_iff.mp hsmall).1
    rw [hclen] at hlt
    dsimp only [l] at hlt
    rw [min_eq_left hablen] at hlt
    exact (Nat.lt_irrefl _) hlt
  · have hbalen : b.toWord.length ≤ a.toWord.length := by omega
    have hsmall := relators_same_rank_smallCancellation n j (by omega) hj
      b a hb ha (Ne.symm hne) hbalen c hcb hca
    have hlt := (lt_min_iff.mp hsmall).1
    rw [hclen] at hlt
    dsimp only [l] at hlt
    rw [min_eq_right hbalen] at hlt
    exact (Nat.lt_irrefl _) hlt

end BurnsideX.Proof
