/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.Alignment
public import LeanPool.BurnsideX.ART.Word.PowerRemainder

/-! # Fractional lengths inside a fixed finite power of a same-rank root -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A literal relator fraction whose length is at most κ periods is
κ-bounded in its whole rank once κ ≥ 16. A long tested fraction identifies
the period length; short tested fractions already fit below κ. -/
theorem not_hasLargeRankPower_relator_fraction_of_length (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ) (hs : 0 < s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ j, j ≤ s - 1 → RankCoreHypotheses m n j triangles)
    (a U : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n s) (M : ℕ)
    (hU : U.toWord <:+: (List.replicate M a.toWord).flatten)
    (κ : ℚ) (hκ : 16 ≤ κ) (hlen : (U.toWord.length : ℚ) ≤ κ * a.toWord.length) :
    ¬HasLargeRankPower n s κ U := by
  intro hlarge
  obtain ⟨b, _, _, hb, K, u, hperiod, hu, hlong⟩ :=
    (hasLargeRankPower_iff n s κ U).mp hlarge
  have h16Q : (16 : ℚ) * b.toWord.length < u.length :=
    (mul_le_mul_of_nonneg_right hκ (Nat.cast_nonneg _)).trans_lt hlong
  have h16 : 16 * b.toWord.length ≤ u.length := by exact_mod_cast h16Q.le
  obtain ⟨c, J, hc, hclen, huc⟩ :=
    exists_aligned_rank_period m n hm hn hbound s hs hprev b hb u K hperiod
  have hsame := rank_period_length_eq_of_long_overlap m n hm hn hbound s hs hprev
    c a hc ha u J M huc (hu.trans hU) (by rw [hclen]; exact h16)
  have hablen : a.toWord.length = b.toWord.length := hsame.trans hclen
  have hboundU : (u.length : ℚ) ≤ κ * b.toWord.length :=
    (Nat.cast_le.mpr hu.length_le).trans (by rw [← hablen]; exact hlen)
  exact (not_lt_of_ge hboundU) hlong

end BurnsideX.Proof
