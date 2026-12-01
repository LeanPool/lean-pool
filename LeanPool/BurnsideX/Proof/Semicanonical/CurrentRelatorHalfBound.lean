/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CurrentRelatorFragmentBound
public import LeanPool.BurnsideX.Proof.Turns.RelatorPowerFragments

/-! # A short relator half lies in the actual lambda-input domain -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A relator half is lambda-bounded after old normalization. Fitting
corrections add thirty to its raw n/2+1 bound; covering corrections give
the stronger absolute bound60. Both are below lambda=n/2+46. -/
theorem not_hasLargeRankPower_old_normalized_current_relator_half (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ j, j ≤ s - 1 → RankConstructionHypotheses m n j triangles)
    (R U : FreeGroup (Fin m)) (hR : R ∈ relators n s)
    (hU : U.toWord <:+: R.toWord) (hhalf : 2 * U.toWord.length ≤ R.toWord.length + 1) :
    ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) (rankCanonicalForm n (s - 1) U) := by
  have hcores : ∀ j, j ≤ s - 1 → RankCoreHypotheses m n j triangles :=
    fun j hj => (hprev j hj).toRankCoreHypotheses
  obtain ⟨a, haprim, hcyc, hRpow⟩ :=
    relator_exists_primitive_root n s (by omega) (by omega) R hR
  have ha : a ^ n ∈ relators n s := by rw [← hRpow]; exact hR
  have hRlen : R.toWord.length = n * a.toWord.length := by
    rw [hRpow, word_pow_of_cyclicallyReduced a hcyc n,
      PowerRemainder.length_flatten_replicate]
  have hapos : 1 ≤ a.toWord.length := by
    have hpos := List.length_pos_iff.mpr
      (fun h => haprim.ne_one (FreeGroup.toWord_eq_nil_iff.mp h))
    omega
  have hUperiod : U.toWord <:+: (List.replicate n a.toWord).flatten := by
    rw [← word_pow_of_cyclicallyReduced a hcyc n, ← hRpow]
    exact hU
  have hnQ : (491 : ℚ) ≤ n := Nat.cast_le.mpr hbound
  have hraw : ¬HasLargeRankPower n s ((n : ℚ) / 2 + 1) U := by
    apply not_hasLargeRankPower_relator_fraction_of_length m n hm hn hbound s (by omega)
      hcores a U ha n hUperiod _ (by linarith only [hnQ])
    have hhalfQ : 2 * (U.toWord.length : ℚ) ≤ (n : ℚ) * a.toWord.length + 1 := by
      rw [hRlen] at hhalf
      exact_mod_cast hhalf
    have haposQ : (1 : ℚ) ≤ a.toWord.length := Nat.cast_le.mpr hapos
    linarith only [hhalfQ, haposQ]
  have hnorm := not_hasLargeRankPower_old_normalized_current_fragment_of_bounded
    m n hm hn hbound s hs triangles hprev R U hR hU ((n : ℚ) / 2 + 1) hraw
    (by linarith only [hnQ])
  exact fun h => hnorm (h.mono_threshold (by linarith))

end BurnsideX.Proof
