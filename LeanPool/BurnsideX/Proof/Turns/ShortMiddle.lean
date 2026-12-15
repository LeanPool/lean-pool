/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.Alignment

/-!
# Power exclusion for short turn middles

A middle shorter than sixteen periods cannot contain sixteen copies of any
root at the same relator rank.  Fifteen-power-free triangle fragments on its
two sides therefore exclude forty-six copies in the whole concatenation.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A fractional word shorter than q periods excludes q copies of every
rank-r root when q≥16. The required period-length comparison is proved from
the contained q-copy word before using its length. -/
theorem not_rank_power_in_short_fractional (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (a : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r)
    (u : List (Fin m × Bool)) (K q : ℕ) (hq : 16 ≤ q)
    (hperiod : u <:+: (List.replicate K a.toWord).flatten)
    (hshort : u.length < q * a.toWord.length)
    (b : FreeGroup (Fin m)) (hb : b ^ n ∈ relators n r) :
    ¬(List.replicate q b.toWord).flatten <:+: u := by
  intro hsub
  have hlong : 16 * b.toWord.length ≤ (List.replicate q b.toWord).flatten.length := by
    simpa only [List.length_flatten, List.map_replicate, List.sum_replicate,
      nsmul_eq_mul, Nat.cast_id] using Nat.mul_le_mul_right b.toWord.length hq
  have hlen := rank_period_length_eq_of_long_overlap m n hm hn hbound r hr hprev b a hb ha
    (List.replicate q b.toWord).flatten q K (List.prefix_refl _) (hsub.trans hperiod) hlong
  have hsize := hsub.length_le
  simp only [List.length_flatten, List.map_replicate, List.sum_replicate,
    nsmul_eq_mul, Nat.cast_id] at hsize
  rw [hlen] at hshort
  omega

/-- A fractional rank-r word shorter than sixteen periods excludes sixteen
copies of every rank-r period.  Alignment is performed at the contained
sixteen-copy word, so no lower bound on the middle's own length is assumed. -/
theorem not_rank_power_sixteen_in_short_fractional (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (a : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r)
    (u : List (Fin m × Bool)) (K : ℕ)
    (hperiod : u <:+: (List.replicate K a.toWord).flatten)
    (hshort : u.length < 16 * a.toWord.length)
    (b : FreeGroup (Fin m)) (hb : b ^ n ∈ relators n r) :
    ¬(List.replicate 16 b.toWord).flatten <:+: u := by
  intro hsub
  have heqlen := rank_period_length_eq_of_long_overlap
    m n hm hn hbound r hr hprev b a hb ha
      (List.replicate 16 b.toWord).flatten 16 K (List.prefix_refl _)
        (hsub.trans hperiod) (by simp only [List.length_flatten, List.map_replicate,
          List.sum_replicate, nsmul_eq_mul, Nat.cast_id, le_refl])
  have hlen := hsub.length_le
  simp only [List.length_flatten, List.map_replicate, List.sum_replicate,
    nsmul_eq_mul, Nat.cast_id] at hlen
  rw [heqlen] at hshort
  omega

/-- An earlier-rank power-free word excludes the fifteenth power of every
root in the new rank.  The same is true of any literal fragment. -/
theorem not_rank_power_fifteen_in_free_fragment {m : ℕ} (n r : ℕ)
    (hn : 0 < n) (hr : 0 < r) (D : FreeGroup (Fin m))
    (hfree : IsPowerFreeModulo n (r - 1) 15 D)
    (X : List (Fin m × Bool)) (hX : X <:+: D.toWord)
    (b : FreeGroup (Fin m)) (hb : b ^ n ∈ relators n r) :
    ¬(List.replicate 15 b.toWord).flatten <:+: X := by
  intro hsub
  exact (isPowerFreeModulo_iff n (r - 1) 15 D).mp hfree b
    (root_properties_of_pow_mem_relators n r hn hr b hb).1
    (relator_not_mem_earlier_of_definition n r hn hr (b ^ n) hb)
    (hsub.trans hX)

/-- A short fractional middle between two earlier-rank triangle fragments
is forty-six-power-free at rank r.  The outer fragments need not be entire
triangle sides. -/
theorem not_rank_power_fortysix_in_short_middle (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (a D E : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r)
    (hD : IsPowerFreeModulo n (r - 1) 15 D)
    (hE : IsPowerFreeModulo n (r - 1) 15 E)
    (X u Y : List (Fin m × Bool)) (hX : X <:+: D.toWord) (hY : Y <:+: E.toWord)
    (K : ℕ) (hperiod : u <:+: (List.replicate K a.toWord).flatten)
    (hshort : u.length < 16 * a.toWord.length)
    (b : FreeGroup (Fin m)) (hb : b ^ n ∈ relators n r) :
    ¬(List.replicate 46 b.toWord).flatten <:+: X ++ u ++ Y := by
  have hleft := not_rank_power_fifteen_in_free_fragment n r (by omega) hr D hD X hX b hb
  have hmiddle := not_rank_power_sixteen_in_short_fractional
    m n hm hn hbound r hr hprev a ha u K hperiod hshort b hb
  have hright := not_rank_power_fifteen_in_free_fragment n r (by omega) hr E hE Y hY b hb
  exact not_replicate_infix_append b.toWord (X ++ u) Y (15 + 16) 15
    (not_replicate_infix_append b.toWord X u 15 16 hleft hmiddle) hright

/-- The inverse-period form used by Type 2 turns.  Inverse stability of the
new relator rank is derived from bounded earlier ranks. -/
theorem not_rank_power_fortysix_in_short_inverse_middle (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (a D E : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r)
    (hD : IsPowerFreeModulo n (r - 1) 15 D)
    (hE : IsPowerFreeModulo n (r - 1) 15 E)
    (X u Y : List (Fin m × Bool)) (hX : X <:+: D.toWord) (hY : Y <:+: E.toWord)
    (K : ℕ) (hperiod : u <:+: (List.replicate K a⁻¹.toWord).flatten)
    (hshort : u.length < 16 * a.toWord.length)
    (b : FreeGroup (Fin m)) (hb : b ^ n ∈ relators n r) :
    ¬(List.replicate 46 b.toWord).flatten <:+: X ++ u ++ Y := by
  have hainv : a⁻¹ ^ n ∈ relators n r := by
    rw [inv_pow]
    exact relators_inv_of_core n r (by omega) hr hprev (a ^ n) ha
  apply not_rank_power_fortysix_in_short_middle
    m n hm hn hbound r hr hprev a⁻¹ D E hainv hD hE X u Y hX hY K hperiod
      ?_ b hb
  simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length] using hshort

/-- Without a middle, two earlier-rank triangle fragments already exclude
thirty copies of every new-rank period. -/
theorem not_rank_power_thirty_in_two_free_fragments {m : ℕ} (n r : ℕ)
    (hn : 0 < n) (hr : 0 < r) (D E : FreeGroup (Fin m))
    (hD : IsPowerFreeModulo n (r - 1) 15 D)
    (hE : IsPowerFreeModulo n (r - 1) 15 E)
    (X Y : List (Fin m × Bool)) (hX : X <:+: D.toWord) (hY : Y <:+: E.toWord)
    (b : FreeGroup (Fin m)) (hb : b ^ n ∈ relators n r) :
    ¬(List.replicate 30 b.toWord).flatten <:+: X ++ Y := by
  exact not_replicate_infix_append b.toWord X Y 15 15
    (not_rank_power_fifteen_in_free_fragment n r hn hr D hD X hX b hb)
    (not_rank_power_fifteen_in_free_fragment n r hn hr E hE Y hY b hb)

/-- The no-middle shapes are in particular forty-six-power-free. -/
theorem not_rank_power_fortysix_in_two_free_fragments {m : ℕ} (n r : ℕ)
    (hn : 0 < n) (hr : 0 < r) (D E : FreeGroup (Fin m))
    (hD : IsPowerFreeModulo n (r - 1) 15 D)
    (hE : IsPowerFreeModulo n (r - 1) 15 E)
    (X Y : List (Fin m × Bool)) (hX : X <:+: D.toWord) (hY : Y <:+: E.toWord)
    (b : FreeGroup (Fin m)) (hb : b ^ n ∈ relators n r) :
    ¬(List.replicate 46 b.toWord).flatten <:+: X ++ Y := by
  intro hsub
  exact not_rank_power_thirty_in_two_free_fragments n r hn hr D E hD hE X Y hX hY b hb
    ((flatten_replicate_prefix b.toWord (show 30 ≤ 46 by omega)).isInfix.trans hsub)

/-- The short unchanged-middle shape also excludes forty-six copies. -/
theorem not_rank_power_fortysix_in_short_fractional (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (a : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r)
    (u : List (Fin m × Bool)) (K : ℕ)
    (hperiod : u <:+: (List.replicate K a.toWord).flatten)
    (hshort : u.length < 16 * a.toWord.length)
    (b : FreeGroup (Fin m)) (hb : b ^ n ∈ relators n r) :
    ¬(List.replicate 46 b.toWord).flatten <:+: u := by
  intro hsub
  exact not_rank_power_sixteen_in_short_fractional
    m n hm hn hbound r hr hprev a ha u K hperiod hshort b hb
    ((flatten_replicate_prefix b.toWord (show 16 ≤ 46 by omega)).isInfix.trans hsub)

end BurnsideX.Proof
