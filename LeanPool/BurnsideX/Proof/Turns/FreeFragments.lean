/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.Alignment

/-!
# Fractional lengths of new-rank powers inside power-free sides

The bound uses the period's actual length and retains its starting phase.
It is available from previous-rank Core laws alone.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A fractional rank-r power occurring in a q-free-modulo-(r−1) word has
length less than q periods, even when the fragment starts inside its period. -/
theorem rank_fractional_infix_length_lt_of_powerFreeModulo (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (a D : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r)
    (q K : ℕ) (hfree : IsPowerFreeModulo n (r - 1) q D)
    (u : List (Fin m × Bool)) (hD : u <:+: D.toWord)
    (hperiod : u <:+: (List.replicate K a.toWord).flatten) :
    u.length < q * a.toWord.length := by
  by_contra hlong
  obtain ⟨b, N, hb, hblen, hup⟩ := exists_aligned_rank_period
    m n hm hn hbound r hr hprev a ha u K hperiod
  have hbprim := (root_properties_of_pow_mem_relators n r (by omega) hr b hb).1
  have hbnot := relator_not_mem_earlier_of_definition n r (by omega) hr (b ^ n) hb
  have hpower : (List.replicate q b.toWord).flatten <+: u := by
    apply List.prefix_of_prefix_length_le
      (flatten_replicate_prefix b.toWord (by omega : q ≤ N + q))
      (hup.trans (flatten_replicate_prefix b.toWord (by omega : N ≤ N + q)))
    simp only [List.length_flatten, List.map_replicate, List.sum_replicate,
      nsmul_eq_mul, Nat.cast_id, hblen]
    omega
  exact (isPowerFreeModulo_iff n (r - 1) q D).mp hfree b hbprim hbnot
    (hpower.isInfix.trans hD)

/-- The direct rank-r power-exclusion version. Unlike freeness modulo a rank,
this hypothesis quantifies over roots whose n-th powers belong to that rank. -/
theorem rank_fractional_infix_length_lt_of_rank_power_free (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (a : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r)
    (q K : ℕ) (Q u : List (Fin m × Bool))
    (hfree : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n r →
      ¬(List.replicate q b.toWord).flatten <:+: Q)
    (huQ : u <:+: Q) (hperiod : u <:+: (List.replicate K a.toWord).flatten) :
    u.length < q * a.toWord.length := by
  by_contra hlong
  obtain ⟨b, N, hb, hblen, hup⟩ := exists_aligned_rank_period
    m n hm hn hbound r hr hprev a ha u K hperiod
  have hpower : (List.replicate q b.toWord).flatten <+: u := by
    apply List.prefix_of_prefix_length_le
      (flatten_replicate_prefix b.toWord (by omega : q ≤ N + q))
      (hup.trans (flatten_replicate_prefix b.toWord (by omega : N ≤ N + q)))
    simp only [List.length_flatten, List.map_replicate, List.sum_replicate,
      nsmul_eq_mul, Nat.cast_id, hblen]
    omega
  exact hfree b hb (hpower.isInfix.trans huQ)

end BurnsideX.Proof
