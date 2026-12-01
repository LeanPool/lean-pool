/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CurrentRelatorFragmentBound
public import LeanPool.BurnsideX.Proof.Turns.RelatorPowerFragments

/-! # Old normal forms of short relator fragments are already current canonical -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A fragment of at most forty-six periods is at most seventy-six-bounded
after old normalization. The already constructed current immediate law fixes
that old normal form. This is used only for an EARLIER completed rank. -/
theorem rankCanonicalForm_current_short_relator_fragment (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ j, j ≤ s → RankConstructionHypotheses m n j triangles)
    (R U a : FreeGroup (Fin m)) (hR : R ∈ relators n s) (hRpow : R = a ^ n)
    (hU : U.toWord <:+: R.toWord) (hshort : U.toWord.length ≤ 46 * a.toWord.length) :
    rankCanonicalForm n s U = rankCanonicalForm n (s - 1) U := by
  have hcores : ∀ j, j ≤ s - 1 → RankCoreHypotheses m n j triangles :=
    fun j hj => (hprev j (by omega)).toRankCoreHypotheses
  have hcurrent := (hprev s le_rfl).toRankCoreHypotheses
  have ha : a ^ n ∈ relators n s := by rw [← hRpow]; exact hR
  have hcyc := (root_properties_of_pow_mem_relators n s (by omega) (by omega) a ha).2
  have hUperiod : U.toWord <:+: (List.replicate n a.toWord).flatten := by
    rw [← word_pow_of_cyclicallyReduced a hcyc n, ← hRpow]
    exact hU
  have hraw : ¬HasLargeRankPower n s 46 U :=
    not_hasLargeRankPower_relator_fraction_of_length m n hm hn hbound s (by omega)
      hcores a U ha n hUperiod 46 (by norm_num) (by exact_mod_cast hshort)
  have hnorm := not_hasLargeRankPower_old_normalized_current_fragment_of_bounded
    m n hm hn hbound s hs triangles (fun j hj => hprev j (by omega)) R U hR hU 46 hraw (by norm_num)
  have hsmall : ¬HasLargeRankPower n s (rankImmediateThreshold n : ℚ)
      (rankCanonicalForm n (s - 1) U) := by
    intro h
    have h483 : 483 ≤ n := (Nat.le_add_right 483 8).trans hbound
    have hNat : 46 + 30 ≤ rankImmediateThreshold n :=
      le_rankImmediateThreshold_of_twice_add_le
        (show (46 + 30) * 2 + 153 ≤ n from (Nat.le_add_right 305 178).trans h483)
    have hThreshold : (46 : ℚ) + 30 ≤ (rankImmediateThreshold n : ℚ) := by
      simpa only [Nat.cast_add, Nat.cast_ofNat] using (Nat.cast_le (α := ℚ)).mpr hNat
    exact hnorm (h.mono_threshold hThreshold)
  have hcanonical := hcurrent.immediate (by omega) (rankCanonicalForm n (s - 1) U)
    (rankCanonicalForm_mem (hcores (s - 1) le_rfl) U) hsmall
  exact (rankCanonicalForm_comp_of_core (hcores (s - 1) le_rfl) hcurrent
    (Nat.sub_le s 1) U).symm.trans (hcurrent.fixed _ hcanonical)

end BurnsideX.Proof
