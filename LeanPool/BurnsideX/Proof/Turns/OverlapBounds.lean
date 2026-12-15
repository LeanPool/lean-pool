/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.UniqueMaximal

/-!
# Same-rank overlap bounds for crossing maximal occurrences

The first occurrence is maximal in the actual ambient word. The nonempty
right tail witnesses that the second occurrence is not contained in it.
No global or current-rank canonical realization is assumed.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The same-rank relator prefix estimate also bounds common prefixes of
arbitrarily many repetitions. Truncate at the claimed bound before applying
the estimate to the two n-th powers. -/
theorem rank_period_common_prefix_length_lt {m : ℕ} (n j : ℕ)
    (hn : 16 ≤ n) (hj : 0 < j) (a b : FreeGroup (Fin m))
    (ha : a ^ n ∈ relators n j) (hb : b ^ n ∈ relators n j)
    (hne : a ≠ b) (hlen : a.toWord.length ≤ b.toWord.length)
    (c : List (Fin m × Bool)) (K M : ℕ)
    (hca : c <+: (List.replicate K a.toWord).flatten)
    (hcb : c <+: (List.replicate M b.toWord).flatten) :
    c.length < min (16 * a.toWord.length) (2 * b.toWord.length) := by
  by_contra hshort
  let l := min (16 * a.toWord.length) (2 * b.toWord.length)
  let d := c.take l
  have hlc : l ≤ c.length := by
    dsimp only [l]
    omega
  have hdlen : d.length = l := by
    simp only [d, List.length_take, Nat.min_eq_left hlc]
  have hdc : d <+: c := List.take_prefix l c
  have hacyc := (root_properties_of_pow_mem_relators n j (by omega) hj a ha).2
  have hbcyc := (root_properties_of_pow_mem_relators n j (by omega) hj b hb).2
  have hda : d <+: (a ^ n).toWord := by
    rw [word_pow_of_cyclicallyReduced a hacyc n]
    apply prefix_replicate_of_prefix_length_le a.toWord d K n (hdc.trans hca)
    rw [hdlen]
    exact (min_le_left _ _).trans (Nat.mul_le_mul_right a.toWord.length hn)
  have hdb : d <+: (b ^ n).toWord := by
    rw [word_pow_of_cyclicallyReduced b hbcyc n]
    apply prefix_replicate_of_prefix_length_le b.toWord d M n (hdc.trans hcb)
    rw [hdlen]
    exact (min_le_right _ _).trans (Nat.mul_le_mul_right b.toWord.length (by omega : 2 ≤ n))
  have hsmall := relators_same_rank_smallCancellation n j (by omega) hj
    a b ha hb hne hlen d hda hdb
  rw [hdlen] at hsmall
  exact (Nat.lt_irrefl l) hsmall

end BurnsideX.Proof
