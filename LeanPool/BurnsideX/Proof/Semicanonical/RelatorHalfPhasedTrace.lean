/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CurrentRelatorLongPrefixPhase

/-! # The retained original half and its actual old quotient phase -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Obtain a positioned sixteen-period trace in the normalization
of the SAME balanced raw half. Its conjugated relator must equal the ORIGINAL
R in the old quotient. Actual correcting caps and the original cyclic cut
must prove this equation; neither an equal period length nor equality after
killing R in the new quotient suffices. Maximal prolongation is separate. -/
theorem exists_current_relator_half_phased_trace (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ) (hs : 3 ≤ s)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ s - 1 → RankConstructionHypotheses m n i triangles)
    (R U V : FreeGroup (Fin m)) (hR : R ∈ relators n s) (_hne : R ≠ 1)
    (hword : R.toWord = U.toWord ++ V.toWord)
    (_hUhalf : 2 * U.toWord.length ≤ R.toWord.length + 1)
    (hVhalf : 2 * V.toWord.length ≤ R.toWord.length + 1) :
    ∃ P z T : List (Fin m × Bool), ∃ a : FreeGroup (Fin m), ∃ K : ℕ,
      (rankCanonicalForm n (s - 1) U).toWord = P ++ z ++ T ∧
      a ^ n ∈ relators n s ∧ z <+: (List.replicate K a.toWord).flatten ∧
      16 * a.toWord.length ≤ z.length ∧
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ j ≤ s - 1, relators n j))
          (FreeGroup.mk P * a ^ n * (FreeGroup.mk P)⁻¹) =
        QuotientGroup.mk' (Subgroup.normalClosure (⋃ j ≤ s - 1, relators n j)) R := by
  obtain ⟨a, haprim, hcyc, hRpow⟩ :=
    relator_exists_primitive_root n s (by omega) (by omega) R hR
  have ha : a ^ n ∈ relators n s := by rw [← hRpow]; exact hR
  have hapos : 0 < a.toWord.length := List.length_pos_iff.mpr
    (fun h => haprim.ne_one (FreeGroup.toWord_eq_nil_iff.mp h))
  have hUpre : U.toWord <+: (List.replicate n a.toWord).flatten := by
    rw [← word_pow_of_cyclicallyReduced a hcyc n, ← hRpow, hword]
    exact List.prefix_append _ _
  obtain ⟨k, b, hb, hbshort, hUword⟩ := PowerRemainder.exists_of_prefix_power
    a.toWord U.toWord (fun h => haprim.ne_one (FreeGroup.toWord_eq_nil_iff.mp h)) n hUpre
  have hRlen : R.toWord.length = n * a.toWord.length := by
    rw [hRpow, word_pow_of_cyclicallyReduced a hcyc n]
    simp only [List.length_flatten, List.map_replicate, List.sum_replicate,
      nsmul_eq_mul, Nat.cast_id]
  have hUlen : U.toWord.length = k * a.toWord.length + b.length := by
    rw [hUword, List.length_append, PowerRemainder.length_flatten_replicate]
  have htotal := congrArg List.length hword
  simp only [List.length_append, hRlen] at htotal
  have hk : 46 ≤ k := by
    by_contra hsmall
    have hkmul := Nat.mul_le_mul_right a.toWord.length (show k ≤ 45 by omega)
    have hnmul := Nat.mul_le_mul_right a.toWord.length hbound
    rw [hRlen] at hVhalf
    omega
  obtain ⟨Y, T, htrace, hphase⟩ :=
    exists_old_normalized_long_relator_prefix_phase m n hm hn hbound s (by omega)
      triangles hprev a U ha k b hb hUword hk
  refine ⟨Y.toWord, (List.replicate 16 a.toWord).flatten, T, a, 16,
    htrace, ha, List.prefix_rfl, ?_, ?_⟩
  · simp only [PowerRemainder.length_flatten_replicate, le_refl]
  · simpa only [FreeGroup.mk_toWord, hRpow] using hphase

end BurnsideX.Proof
