/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.PeriodicOverlap
public import LeanPool.BurnsideX.ART.Word.PowerBlockBounds

/-! # Power bounds in windows with actual periodic and two-run pieces

These conditional estimates also cover rank two. They do not infer the
displayed pieces from absence of strong separation words, and do not assert
that arbitrary canonical triangles have two-run sides.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A primitive period absent through a positive rank is nonconstant. -/
theorem primitive_word_not_constant_of_pow_absent {m : ℕ} (n s : ℕ) (hs : 1 ≤ s)
    (a : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hnot : a ^ n ∉ (⋃ i ≤ s, relators n i)) (c : Fin m × Bool) :
    a.toWord ≠ List.replicate a.toWord.length c := by
  intro hconstant
  have hroot : (FreeGroup.mk [c]) ^ a.toWord.length = a := by
    rw [FreeGroup.pow_mk, List.flatten_replicate_singleton,
      ← hconstant, FreeGroup.mk_toWord]
  have hlength : a.toWord.length = 1 := ha.exponent_eq_one hroot
  have hrel : a ^ n ∈ relators n 1 :=
    (mem_relators_one_iff n (a ^ n)).mpr ⟨a, hlength, rfl⟩
  exact hnot (Set.mem_iUnion.mpr ⟨1, Set.mem_iUnion.mpr ⟨hs, hrel⟩⟩)

/-- Count the pieces of ONE literal window. Each piece is either a factor
of a current-rank relator power or consists of at most two constant runs.
The absent tested period need not contain a current-rank marker. -/
theorem power_exponent_lt_twice_periodic_run_block_count (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    (a : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hcan : IsCyclicallyCanonical n (s - 1) a)
    (hnot : a ^ n ∉ (⋃ i ≤ s, relators n i)) (N : ℕ)
    (blocks : List (List (Fin m × Bool))) (hne : blocks ≠ [])
    (hblocks : ∀ B ∈ blocks,
      (∃ b : FreeGroup (Fin m), ∃ K : ℕ, b ^ n ∈ relators n s ∧
        B <:+: (List.replicate K b.toWord).flatten) ∨
      (∃ c d : Fin m × Bool, ∃ K L : ℕ,
        B = List.replicate K c ++ List.replicate L d))
    (hpower : (List.replicate N a.toWord).flatten <:+: blocks.flatten) :
    N < 2 * blocks.length := by
  apply power_exponent_lt_twice_block_count a.toWord N blocks
    (List.length_pos_iff.mpr
      (fun h => ha.ne_one (FreeGroup.toWord_eq_nil_iff.mp h))) hne _ hpower
  intro B hB u hua huB
  rcases hblocks B hB with hperiodic | hruns
  · obtain ⟨b, K, hb, hBb⟩ := hperiodic
    exact new_relator_overlap_lt_two_periods m n hm hn hbound s hs hprev
      a b ha hcan hnot hb N K u hua (huB.trans hBb)
  · obtain ⟨c, d, K, L, hBword⟩ := hruns
    rw [hBword] at huB
    exact two_constant_runs_overlap_lt_two_periods a.toWord u N K L c d
      (primitive_word_not_constant_of_pow_absent n s (by omega) a ha hnot) hua huB

end BurnsideX.Proof
