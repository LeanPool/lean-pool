/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.PeriodicSharpOverlap

/-! # Sixteen current periods force a cyclic marker in the tested period

The existing sum-of-periods overlap estimate is sharper than the generic
two-tested-period bound. It applies to the actual aligned current root,
including a short terminal side at an arbitrary signed mask.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

theorem isCyclicPowerSubword_of_sixteen_current_periods
    {m n s : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hs : 0 < s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    (a b : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hcyc : FreeGroup.IsCyclicallyReduced a.toWord)
    (hnot : a ^ n ∉ (⋃ i ≤ s, relators n i)) (hb : b ^ n ∈ relators n s)
    (N : ℕ)
    (hSub : (List.replicate 16 b.toWord).flatten <:+:
      (List.replicate N a.toWord).flatten) : IsCyclicPowerSubword b a := by
  have hLength := new_relator_overlap_lt_sum_of_periods m n hm hn hbound s hs hprev
    a b ha hcyc hnot hb N 16 (List.replicate 16 b.toWord).flatten hSub (List.infix_refl _)
  simp only [List.length_flatten, List.map_replicate, List.sum_replicate,
    nsmul_eq_mul, Nat.cast_id] at hLength
  apply isCyclicPowerSubword_of_infix_repetitions N
    ((flatten_replicate_prefix b.toWord (by omega : 15 ≤ 16)).isInfix.trans hSub)
  simp only [List.length_flatten, List.map_replicate, List.sum_replicate,
    nsmul_eq_mul, Nat.cast_id]
  omega

end BurnsideX.Proof
