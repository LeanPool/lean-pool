/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.PeriodicRunWindows

/-! # Literal windows avoiding a specified current-rank cyclic marker -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Every factor spanning two periods contains the same cyclic marker,
independently of its starting phase. The containing piece avoids actual
fifteenth powers, rather than merely having a small length or rank measure. -/
theorem current_relator_free_overlap_lt_two_periods {m : ℕ} (n s : ℕ)
    (a c : FreeGroup (Fin m)) (hrel : c ^ n ∈ relators n s)
    (hmarker : IsCyclicPowerSubword c a) (N : ℕ)
    (u D : List (Fin m × Bool))
    (hfree : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n s →
      ¬(List.replicate 15 b.toWord).flatten <:+: D)
    (hua : u <:+: (List.replicate N a.toWord).flatten) (huD : u <:+: D) :
    u.length < 2 * a.toWord.length := by
  by_contra hshort
  obtain ⟨P, Q, hcut, hpre⟩ := exists_cyclic_cut_of_replicate_infix a.toWord u N hua
  have hlen : (Q ++ P).length = a.toWord.length := by
    rw [hcut, List.length_append, List.length_append, Nat.add_comm]
  have hcopies : (List.replicate 2 (Q ++ P)).flatten <+: u := by
    apply List.prefix_of_prefix_length_le
      (flatten_replicate_prefix (Q ++ P) (show 2 ≤ N + 3 by omega))
      (hpre.trans (flatten_replicate_prefix (Q ++ P) (show N + 1 ≤ N + 3 by omega)))
    simpa only [List.length_flatten, List.map_replicate, List.sum_replicate,
      nsmul_eq_mul, Nat.cast_id, hlen] using le_of_not_gt hshort
  obtain ⟨i, hi⟩ := (isCyclicPowerSubword_iff c a).mp hmarker
  have hrot : List.IsRotated (Q ++ P) a.toWord := by
    rw [hcut]
    exact List.isRotated_append
  obtain ⟨j, hj⟩ := hrot.trans
    (show List.IsRotated a.toWord (a.toWord.rotate i) from ⟨i, rfl⟩)
  have hdouble : a.toWord.rotate i <:+: (Q ++ P) ++ (Q ++ P) := by
    rw [← hj]
    exact rotate_isInfix_double (Q ++ P) j
  have hdoubleu : (Q ++ P) ++ (Q ++ P) <:+: u := by
    simpa only [List.replicate_succ, List.replicate_zero, List.flatten_cons,
      List.flatten_nil, List.append_nil] using hcopies.isInfix
  exact hfree c hrel (hi.trans (hdouble.trans (hdoubleu.trans huD)))

/-- Count the actual pieces of a window made of current-rank-free words
and relator fractions, when the tested period contains a current marker. -/
theorem power_exponent_lt_twice_marker_free_block_count (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    (a c : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hcan : IsCyclicallyCanonical n (s - 1) a)
    (hnot : a ^ n ∉ (⋃ i ≤ s, relators n i))
    (hrel : c ^ n ∈ relators n s) (hmarker : IsCyclicPowerSubword c a)
    (N : ℕ) (blocks : List (List (Fin m × Bool))) (hne : blocks ≠ [])
    (hblocks : ∀ B ∈ blocks,
      (∃ b : FreeGroup (Fin m), ∃ K : ℕ, b ^ n ∈ relators n s ∧
        B <:+: (List.replicate K b.toWord).flatten) ∨
      (∀ b : FreeGroup (Fin m), b ^ n ∈ relators n s →
        ¬(List.replicate 15 b.toWord).flatten <:+: B))
    (hpower : (List.replicate N a.toWord).flatten <:+: blocks.flatten) :
    N < 2 * blocks.length := by
  apply power_exponent_lt_twice_block_count a.toWord N blocks
    (List.length_pos_iff.mpr
      (fun h => ha.ne_one (FreeGroup.toWord_eq_nil_iff.mp h))) hne _ hpower
  intro B hB u hua huB
  rcases hblocks B hB with hperiodic | hfree
  · obtain ⟨b, K, hb, hBb⟩ := hperiodic
    exact new_relator_overlap_lt_two_periods m n hm hn hbound s hs hprev
      a b ha hcan hnot hb N K u hua (huB.trans hBb)
  · exact current_relator_free_overlap_lt_two_periods n s a c hrel hmarker N u B
      hfree hua huB

end BurnsideX.Proof
