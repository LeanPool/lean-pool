/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.RankTwoFractionRuns

/-! # A balanced rank-two relator half retains its original aligned phase -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

theorem exists_rank_two_half_phased_trace {m : ℕ} (n : ℕ)
    (hn : Odd n) (hbound : 491 ≤ n) (R U V : FreeGroup (Fin m))
    (hR : R ∈ relators n 2) (hword : R.toWord = U.toWord ++ V.toWord)
    (hVhalf : 2 * V.toWord.length ≤ R.toWord.length + 1) :
    ∃ P z T : List (Fin m × Bool), ∃ a : FreeGroup (Fin m), ∃ K : ℕ,
      (rankCanonicalForm n 1 U).toWord = P ++ z ++ T ∧
      a ^ n ∈ relators n 2 ∧ z <+: (List.replicate K a.toWord).flatten ∧
      16 * a.toWord.length ≤ z.length ∧
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ j ≤ 1, relators n j))
          (FreeGroup.mk P * a ^ n * (FreeGroup.mk P)⁻¹) =
        QuotientGroup.mk' (Subgroup.normalClosure (⋃ j ≤ 1, relators n j)) R := by
  obtain ⟨a, _, hacyc, hRpow⟩ := relator_exists_primitive_root n 2 (by omega) (by omega) R hR
  have ha : a ^ n ∈ relators n 2 := by rw [← hRpow]; exact hR
  have hp : U.toWord <+: (List.replicate n a.toWord).flatten := by
    rw [← word_pow_of_cyclicallyReduced a hacyc n, ← hRpow, hword]
    exact List.prefix_append _ _
  have hRlen : R.toWord.length = n * a.toWord.length := by
    rw [hRpow, word_pow_of_cyclicallyReduced a hacyc n]
    simp only [List.length_flatten, List.map_replicate, List.sum_replicate,
      nsmul_eq_mul, Nat.cast_id]
  have htotal := congrArg List.length hword
  simp only [List.length_append, hRlen] at htotal
  have hmul := Nat.mul_le_mul_right a.toWord.length hbound
  have hlo : 16 * a.toWord.length ≤ U.toWord.length := by
    rw [hRlen] at hVhalf
    omega
  have hUcan := rankTwo_fraction_mem_canonicalWords_one n hn hbound a U ha n hp.isInfix
  refine ⟨[], U.toWord, [], a, n, ?_, ha, hp, hlo, ?_⟩
  · rw [rankOne_fixed n hn U hUcan]
    simp only [List.nil_append, List.append_nil]
  · simp only [← FreeGroup.one_eq_mk, one_mul, inv_one, mul_one, hRpow]

end BurnsideX.Proof
