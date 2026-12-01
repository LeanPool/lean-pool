/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CurrentRelatorFragmentBound
public import LeanPool.BurnsideX.Proof.Turns.RelatorPowerFragments
public import LeanPool.BurnsideX.Proof.Turns.PositiveComplementWords

/-! # The bounded fractional greedy branch on both sides of the relator length -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A fractional prefix between n-139 and n+139 periods has a raw
complement of at most 139 periods. Fitting old caps add thirty; covering
corrections give the absolute bound60. All complementary cases are 169-bounded. -/
theorem not_hasLargeRankPower_normalized_near_relator_complement (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ j, j ≤ s - 1 → RankConstructionHypotheses m n j triangles)
    (a D : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n s) (K : ℕ)
    (hD : D.toWord <+: (List.replicate K a.toWord).flatten)
    (hlower : ((n : ℚ) - 139) * a.toWord.length < (D.toWord.length : ℚ))
    (hupper : D.toWord.length ≤ (n + 139) * a.toWord.length) :
    ¬HasLargeRankPower n s 169 (rankCanonicalForm n (s - 1) ((a ^ n)⁻¹ * D)) := by
  have hcores : ∀ j, j ≤ s - 1 → RankCoreHypotheses m n j triangles :=
    fun j hj => (hprev j hj).toRankCoreHypotheses
  have hroot := root_properties_of_pow_mem_relators n s (by omega) (by omega) a ha
  have hane : a.toWord ≠ [] := fun h => hroot.1.ne_one (FreeGroup.toWord_eq_nil_iff.mp h)
  let v := (a ^ n)⁻¹ * D
  have hv : v = (a ^ n)⁻¹ * FreeGroup.mk D.toWord := by
    simp only [FreeGroup.mk_toWord, v]
  have finish (c : FreeGroup (Fin m)) (hc : c ^ n ∈ relators n s)
      (hvc : v.toWord <+: (List.replicate n c.toWord).flatten)
      (hlen : v.toWord.length ≤ 139 * c.toWord.length) :
      ¬HasLargeRankPower n s 169 (rankCanonicalForm n (s - 1) v) := by
    have hcprops := root_properties_of_pow_mem_relators n s (by omega) (by omega) c hc
    have hsub : v.toWord <:+: (c ^ n).toWord := by
      rw [word_pow_of_cyclicallyReduced c hcprops.2 n]
      exact hvc.isInfix
    have hraw := not_hasLargeRankPower_relator_fraction_of_length m n hm hn hbound
      s (by omega) hcores c v hc n hvc.isInfix 139 (by norm_num)
        (by exact_mod_cast hlen)
    simpa only [show (139 : ℚ) + 30 = 169 by norm_num] using
      not_hasLargeRankPower_old_normalized_current_fragment_of_bounded m n hm hn hbound
        s hs triangles hprev (c ^ n) v hc hsub 139 hraw (by norm_num)
  by_cases hnegative : D.toWord.length ≤ n * a.toWord.length
  · obtain ⟨hvpre, hsum⟩ := complement_prefix_and_length a hroot.2 n D.toWord K
      hD hnegative v hv
    have hainv : a⁻¹ ^ n ∈ relators n s := by
      simpa only [inv_pow] using relators_inv_of_core n s (by omega) (by omega)
        hcores (a ^ n) ha
    have hsumQ : (D.toWord.length : ℚ) + v.toWord.length =
        (n : ℚ) * a.toWord.length := by exact_mod_cast hsum
    have hlenQ : (v.toWord.length : ℚ) ≤ 139 * a.toWord.length := by
      have hnonneg : (0 : ℚ) ≤ a.toWord.length := Nat.cast_nonneg _
      linarith only [hlower, hsumQ, hnonneg]
    exact finish a⁻¹ hainv hvpre (by
      simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length] using
        (show v.toWord.length ≤ 139 * a.toWord.length by exact_mod_cast hlenQ))
  · obtain ⟨J, hvpre, hdelete, _⟩ := positive_complement_word_prefix_and_deletion
      a hroot.2 hane n K D.toWord hD (by omega) v hv
    have hsum := congrArg List.length hdelete
    rw [List.length_append, PowerRemainder.length_flatten_replicate] at hsum
    have hlen : v.toWord.length ≤ 139 * a.toWord.length := by
      rw [Nat.add_mul] at hupper
      omega
    exact finish a ha (prefix_replicate_of_prefix_length_le a.toWord v.toWord J n hvpre
      (hlen.trans (Nat.mul_le_mul_right a.toWord.length (by omega : 139 ≤ n)))) hlen

end BurnsideX.Proof
