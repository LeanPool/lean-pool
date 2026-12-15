/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.RelatorHalfBound
public import LeanPool.BurnsideX.Proof.Semicanonical.RelatorHalfTurn
import LeanPool.BurnsideX.Proof.Semicanonical.AuxiliaryBandArithmetic

/-! # Quantitative normalized relator fragments and the current-rank half turn -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Higher: normalize a literal fragment of an earlier or current
relator of length at most half rounded up. Prove both the terminal lambda
bound and the kappa bound for EVERY normalized raw prefix. Earlier relators
use the source's cross-rank bound; current ones use the two correcting caps. -/
theorem rank_normalized_relator_half_fragment_bounds (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ s - 1 → RankConstructionHypotheses m n i triangles)
    (i : ℕ) (hi : i ≤ s) (R : FreeGroup (Fin m)) (hR : R ∈ relators n i) (hne : R ≠ 1)
    (U : FreeGroup (Fin m)) (hU : U.toWord <:+: R.toWord)
    (hhalf : 2 * U.toWord.length ≤ R.toWord.length + 1) :
    ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) (rankCanonicalForm n (s - 1) U) ∧
      (∀ j, j ≤ U.toWord.length → ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46)
        (rankCanonicalForm n (s - 1) (FreeGroup.mk (U.toWord.take j)))) := by
  refine ⟨not_hasLargeRankPower_normalized_relator_half
    m n hm hn hbound s hs triangles hprev i hi R hR hne U hU hhalf, ?_⟩
  intro j hj
  have hred : FreeGroup.IsReduced (U.toWord.take j ++ U.toWord.drop j) := by
    rw [List.take_append_drop]
    exact FreeGroup.isReduced_toWord
  have hword : (FreeGroup.mk (U.toWord.take j)).toWord = U.toWord.take j := by
    rw [FreeGroup.toWord_mk, FreeGroup.IsReduced.reduce_eq hred.left_of_append]
  have hsub : (FreeGroup.mk (U.toWord.take j)).toWord <:+: R.toWord := by
    rw [hword]
    exact (List.take_prefix j U.toWord).isInfix.trans hU
  have hhalf' : 2 * (FreeGroup.mk (U.toWord.take j)).toWord.length ≤ R.toWord.length + 1 := by
    rw [hword, List.length_take, min_eq_left hj]
    omega
  have hsmall := not_hasLargeRankPower_normalized_relator_half
    m n hm hn hbound s hs triangles hprev i hi R hR hne
      (FreeGroup.mk (U.toWord.take j)) hsub hhalf'
  exact fun h => hsmall (h.mono_threshold (auxiliary_half_add_le le_rfl))

/-- Higher: in the CURRENT relator case, the two normalized balanced
halves are related by actual bounded measured turns. Use the raw complement
and the old correcting triangles; current-rank quotient classification and
the auxiliary kernel are unavailable. -/
theorem rank_current_relator_normalized_halves_equivalent (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ s - 1 → RankConstructionHypotheses m n i triangles)
    (R U V : FreeGroup (Fin m)) (hR : R ∈ relators n s) (hne : R ≠ 1)
    (hword : R.toWord = U.toWord ++ V.toWord)
    (hUhalf : 2 * U.toWord.length ≤ R.toWord.length + 1)
    (hVhalf : 2 * V.toWord.length ≤ R.toWord.length + 1) :
    IsSemicanonicalTurnEquivalent n s (rankCanonicalForm n (s - 1) U)
      (rankCanonicalForm n (s - 1) V)⁻¹ := by
  have hprevCore : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles :=
    fun i hi => (hprev i hi).toRankCoreHypotheses
  have hcore := hprevCore (s - 1) le_rfl
  have hU : U.toWord <:+: R.toWord := by
    rw [hword]
    exact List.infix_append_left
  have hV : V.toWord <:+: R.toWord := by
    rw [hword]
    exact List.infix_append_right
  have hUsmall := not_hasLargeRankPower_normalized_relator_half
    m n hm hn hbound s hs triangles hprev s le_rfl R hR hne U hU hUhalf
  have hVsmall := not_hasLargeRankPower_normalized_relator_half
    m n hm hn hbound s hs triangles hprev s le_rfl R hR hne V hV hVhalf
  have hVinv : ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46)
      (rankCanonicalForm n (s - 1) V)⁻¹ := by
    intro h
    have h' := h.inv_of_core n s (by omega) (by omega) hprevCore
    rw [inv_inv] at h'
    exact hVsmall h'
  apply IsSemicanonicalTurnEquivalent.of_measured_turn n s
    (rankCanonicalForm n (s - 1) U) (rankCanonicalForm n (s - 1) V)⁻¹
    (rankCanonicalForm_mem hcore U)
    (fun h => hUsmall (h.mono_threshold (auxiliary_half_add_le (Nat.le_add_right 46 31))))
    (canonicalWords_inv hcore _ (rankCanonicalForm_mem hcore V))
    (fun h => hVinv (h.mono_threshold (auxiliary_half_add_le (Nat.le_add_right 46 31))))
  exact rank_current_relator_normalized_halves_measured_turn
    m n hm hn hbound s hs triangles hprev R U V hR hne hword hUhalf hVhalf

end BurnsideX.Proof
