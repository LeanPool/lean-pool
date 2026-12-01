/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.PositiveComplementTarget
public import LeanPool.BurnsideX.Proof.Turns.ContractionMaximality
public import LeanPool.BurnsideX.Proof.Semicanonical.RetainedBound
public import LeanPool.BurnsideX.Proof.Turns.ShortMiddle

/-! # A long positive preparation remainder cannot be a continuing target -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

theorem not_hasLargeRankPower_positive_preparation_target (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ) (hs : 0 < s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    (κ : ℚ) (hκ : 0 ≤ κ) (hbudget : κ + 46 ≤ n)
    (A a B v : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n (s - 1))
    (L u R : List (Fin m × Bool)) (hmax : IsMaximalRankOccurrence n s A L u R)
    (ha : a ^ n ∈ relators n s) (K : ℕ)
    (hu : u <+: (List.replicate K a.toWord).flatten)
    (hpositive : n * a.toWord.length ≤ u.length)
    (hv : v = (a ^ n)⁻¹ * FreeGroup.mk u)
    (hlong : 16 * a.toWord.length ≤ v.toWord.length)
    (hupper : (u.length : ℚ) < (2 * κ + 46) * a.toWord.length)
    (hL : ¬HasLargeRankPower n s κ (FreeGroup.mk L))
    (hR : ¬HasLargeRankPower n s κ (FreeGroup.mk R))
    (hB : B = rankCanonicalForm n (s - 1)
      (FreeGroup.mk L * (a ^ n)⁻¹ * FreeGroup.mk u * FreeGroup.mk R)) :
    ¬HasLargeRankPower n s (κ + 31) B := by
  have hroot := root_properties_of_pow_mem_relators n s (by omega) hs a ha
  have hane : a.toWord ≠ [] := fun hz => hroot.1.ne_one (FreeGroup.toWord_eq_nil_iff.mp hz)
  obtain ⟨J, hvpre, hdelete, hvu⟩ := positive_complement_word_prefix_and_deletion
    a hroot.2 hane n K u hu hpositive v hv
  have hwordB := toWord_normalized_turn_of_long_positive_complement
    (by omega : 0 < n) hs (hprev (s - 1) le_rfl) A a B v hA L u R hmax ha K
      hu hpositive hv hlong hB
  have hmaxB := hmax.of_periodic_prefix_contraction m n hm hn hbound s hs hprev
    A B L u v.toWord R hwordB a ha J n hvpre hvu hdelete hlong
  have hsum : (n : ℚ) * a.toWord.length + v.toWord.length = u.length := by
    have h := congrArg List.length hdelete
    simp only [List.length_append, PowerRemainder.length_flatten_replicate] at h
    exact_mod_cast h.symm
  have hnum := mul_le_mul_of_nonneg_right hbudget
    (Nat.cast_nonneg a.toWord.length : (0 : ℚ) ≤ (a.toWord.length : ℚ))
  have hcentral : (v.toWord.length : ℚ) ≤ κ * a.toWord.length := by
    nlinarith only [hsum, hupper, hnum]
  have hLword : (FreeGroup.mk L).toWord = L := by
    rw [FreeGroup.toWord_mk, FreeGroup.IsReduced.reduce_eq hmax.reduced_parts.1]
  have hRword : (FreeGroup.mk R).toWord = R := by
    rw [FreeGroup.toWord_mk, FreeGroup.IsReduced.reduce_eq hmax.reduced_parts.2.2]
  have hnil : ∀ c : FreeGroup (Fin m), c ^ n ∈ relators n s →
      ¬(List.replicate 15 c.toWord).flatten <:+: ([] : List (Fin m × Bool)) := by
    intro c hc
    exact not_rank_power_fifteen_in_free_fragment n s (by omega) hs 1
      (isPowerFreeModulo_one n (s - 1) 15 (by omega)) []
      (by rw [FreeGroup.toWord_one]) c hc
  exact not_hasLargeRankPower_of_bounded_retained_middle m n hm hn hbound s hs hprev
    κ hκ B (FreeGroup.mk L) (FreeGroup.mk R) a a [] v.toWord [] L v.toWord R
      (by simpa only [hLword, hRword, List.nil_append, List.append_nil] using hwordB)
      hL hR ha ha J J hvpre hvpre hlong hmaxB
      (by simp only [hLword, List.length_nil, Nat.add_zero]; exact le_rfl)
      (by simp only [hLword, List.length_nil, Nat.add_zero]; exact le_rfl) hcentral hnil hnil

end BurnsideX.Proof
