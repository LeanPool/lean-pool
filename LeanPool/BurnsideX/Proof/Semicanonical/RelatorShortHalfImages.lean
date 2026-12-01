/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CurrentRelatorShortFragmentFixed
public import LeanPool.BurnsideX.Proof.Semicanonical.CurrentRelatorHalfBound
public import LeanPool.BurnsideX.Proof.Semicanonical.LongFractionNormalizationCaps
public import LeanPool.BurnsideX.Proof.Semicanonical.CurrentRelatorLongPrefixPhase
public import LeanPool.BurnsideX.Proof.Semicanonical.SinglePeriodicWinnerOutput
public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerRunIngredients

/-! # The two actual own-rank images of a short relator half -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The old-normalization bound puts the half in the lambda domain. Its actual complete
winner run has at most one eligible label, whose phase identifies its
complementary output. The shorter than forty-six-period case is fixed
directly by the already constructed current immediate law. -/
theorem rank_relator_short_half_own_image_cases (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ j, j ≤ s → RankConstructionHypotheses m n j triangles)
    (R U V : FreeGroup (Fin m)) (hR : R ∈ relators n s)
    (hword : R.toWord = U.toWord ++ V.toWord)
    (hhalf : 2 * U.toWord.length ≤ R.toWord.length + 1) :
    rankCanonicalForm n s U = rankCanonicalForm n (s - 1) U ∨
      rankCanonicalForm n s U = (rankCanonicalForm n (s - 1) V)⁻¹ := by
  obtain ⟨a, haprim, hcyc, hRpow⟩ :=
    relator_exists_primitive_root n s (by omega) (by omega) R hR
  have ha : a ^ n ∈ relators n s := by rw [← hRpow]; exact hR
  have hUpre : U.toWord <+: R.toWord := ⟨V.toWord, hword.symm⟩
  have hUperiod : U.toWord <+: (List.replicate n a.toWord).flatten := by
    rw [← word_pow_of_cyclicallyReduced a hcyc n, ← hRpow]
    exact hUpre
  obtain ⟨k, b, hb, hbshort, hUword⟩ := PowerRemainder.exists_of_prefix_power
    a.toWord U.toWord (fun h => haprim.ne_one (FreeGroup.toWord_eq_nil_iff.mp h)) n hUperiod
  by_cases hk : 46 ≤ k
  · have hprevOld : ∀ j, j ≤ s - 1 → RankConstructionHypotheses m n j triangles :=
      fun j hj => hprev j (by omega)
    have hcores : ∀ j, j ≤ s - 1 → RankCoreHypotheses m n j triangles :=
      fun j hj => (hprevOld j hj).toRankCoreHypotheses
    have hcurrent := (hprev s le_rfl).toRankCoreHypotheses
    let A := rankCanonicalForm n (s - 1) U
    have hAold : A ∈ canonicalWords n (s - 1) := rankCanonicalForm_mem (hcores _ le_rfl) U
    have hlambda : ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) A :=
      not_hasLargeRankPower_old_normalized_current_relator_half m n hm hn hbound s hs
        triangles hprevOld R U hR hUpre.isInfix hhalf
    have hmu : ¬HasLargeRankPower n s ((n : ℚ) - 123) A := by
      intro h
      apply hlambda (h.mono_threshold ?_)
      have hnQ : (491 : ℚ) ≤ n := Nat.cast_le.mpr hbound
      linarith only [hnQ]
    have hlaws := rank_winner_output_laws_of_runs m n hm hn hbound s hs triangles hprevOld
    obtain ⟨B, hAB⟩ := hlaws.exists_output A hAold hmu
    have hBcanonical : B ∈ canonicalWords n s :=
      (canonicalWords_succ_iff_winner_output n s hs B).mpr ⟨A, hAold, hlambda, hAB⟩
    have hprops := hlaws.output_properties A B hAold hmu hAB
    have hAtoB : rankCanonicalForm n s A = B :=
      ((hcurrent.classify A B).mpr hprops.2.2.symm).trans (hcurrent.fixed B hBcanonical)
    have hUtoB : rankCanonicalForm n s U = B :=
      (rankCanonicalForm_comp_of_core (hcores _ le_rfl) hcurrent (Nat.sub_le s 1) U).symm.trans
          hAtoB
    obtain ⟨D, P, E, hcaps, hPU, hD, hE⟩ :=
      exists_long_current_fraction_normalized_caps m n hm hn hbound s hs hcores
        a U ha n hUperiod (by
          have hlen := congrArg List.length hUword
          rw [List.length_append, PowerRemainder.length_flatten_replicate] at hlen
          have hmul := Nat.mul_le_mul_right a.toWord.length (show 15 ≤ k by omega)
          omega)
    obtain ⟨Y, tail, htrace, hphaseRoot⟩ :=
      exists_old_normalized_long_relator_prefix_phase m n hm hn hbound s hs triangles hprevOld
        a U ha k b hb hUword hk
    have hphase : QuotientGroup.mk' (Subgroup.normalClosure (⋃ j ≤ s - 1, relators n j))
        (Y * a ^ n * Y⁻¹) =
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ j ≤ s - 1, relators n j)) R := by
      simpa only [hRpow] using hphaseRoot
    have hcases := rank_winner_output_eq_source_or_phased_complement m n hm hn hbound s hs
      hcores A B U V R D P E a Y rfl hword hcaps hD hE ha n
        (hPU.trans hUperiod.isInfix) tail htrace hphase hAB
    simpa only [A, hUtoB] using hcases
  · left
    have hUlen : U.toWord.length ≤ 46 * a.toWord.length := by
      have hlen := congrArg List.length hUword
      rw [List.length_append, PowerRemainder.length_flatten_replicate] at hlen
      have hmul := Nat.mul_le_mul_right a.toWord.length (show k ≤ 45 by omega)
      omega
    exact rankCanonicalForm_current_short_relator_fragment m n hm hn hbound s hs triangles
      hprev R U a hR hRpow hUpre.isInfix hUlen

end BurnsideX.Proof
