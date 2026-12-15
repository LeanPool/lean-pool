/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.ImmediatePersistence
public import LeanPool.BurnsideX.ART.Word.RotatedInfixSplit
public import LeanPool.BurnsideX.Proof.Semicanonical.RelatorHalfEarlierSeeds

/-! # Cross-rank persistence of the two actual old relator-half images -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Higher: after its own rank has been processed, a relator half remains
six-bounded at the current rank. Prove the source's two possible earlier
canonical half images, then their immediate persistence at EVERY intervening
rank using the cross-rank overlap bound. Current classification is unavailable. -/
theorem not_hasLargeRankPower_normalized_earlier_relator_half (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ) (_hs : 2 ≤ s)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ j, j ≤ s - 1 → RankConstructionHypotheses m n j triangles)
    (i : ℕ) (hi : 1 ≤ i) (his : i < s)
    (R U : FreeGroup (Fin m)) (hR : R ∈ relators n i) (_hne : R ≠ 1)
    (hU : U.toWord <:+: R.toWord)
    (_hhalf : 2 * U.toWord.length ≤ R.toWord.length + 1) :
    ¬HasLargeRankPower n s 6 (rankCanonicalForm n (s - 1) U) := by
  have hiold : i ≤ s - 1 := by omega
  have hcores : ∀ j, j ≤ s - 1 → RankCoreHypotheses m n j triangles :=
    fun j hj => (hprev j hj).toRankCoreHypotheses
  obtain ⟨a, _, hacyc, hRa⟩ := (hcores i hiold).rel_power (by omega) R hR
  have hRcyc : FreeGroup.IsCyclicallyReduced R.toWord := by
    rw [hRa, word_pow_of_cyclicallyReduced a hacyc n]
    exact hacyc.flatten_replicate n
  obtain ⟨k, V, hsplit⟩ := exists_rotated_infix_split R U hRcyc hU
  let R' := FreeGroup.mk (R.toWord.rotate k)
  have hR' : R' ∈ relators n i := (hcores i hiold).rel_rotate R hR k
  have hU' : U.toWord <:+: R'.toWord := by
    rw [hsplit]
    exact List.infix_append_left
  have hV' : V.toWord <:+: R'.toWord := by
    rw [hsplit]
    exact List.infix_append_right
  have hcases := rank_relator_prefix_own_image_cases m n hm hn hbound i hi
    triangles (fun j hj => hprev j (hj.trans hiold)) R' U V hR' hsplit
  have hsmall : ∀ j, i < j → j ≤ s →
      ¬HasLargeRankPower n j 6 (rankCanonicalForm n i U) := by
    intro j hij hjs
    have hprevious : ∀ l, l ≤ j - 1 → RankConstructionHypotheses m n l triangles :=
      fun l hl => hprev l (by omega)
    rcases hcases with hleft | hright
    · rw [hleft]
      exact not_hasLargeRankPower_old_normalized_relator_fragment m n hm hn hbound
        i j hi hij triangles hprevious R' U hR' hU'
    · rw [hright]
      have hVsmall := not_hasLargeRankPower_old_normalized_relator_fragment
        m n hm hn hbound i j hi hij triangles hprevious R' V hR' hV'
      intro hlarge
      have hinv := hlarge.inv_of_core n j (by omega) (by omega)
        (fun l hl => (hprevious l hl).toRankCoreHypotheses)
      rw [inv_inv] at hinv
      exact hVsmall hinv
  have heq := rankCanonicalForm_eq_of_persistent_own_image hbound hcores hiold U
    (fun j hij hj => hsmall j hij (by omega))
  rw [heq]
  exact hsmall s his le_rfl

end BurnsideX.Proof
