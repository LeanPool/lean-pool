/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.RankTwoFractionRuns
public import LeanPool.BurnsideX.Proof.Semicanonical.LaterRelatorFragmentBounds
public import LeanPool.BurnsideX.Proof.Semicanonical.RankOneRelatorFragments
public import LeanPool.BurnsideX.Proof.Semicanonical.RelatorShortHalfImages

/-! # The own-rank switch and the cross-rank bound before persistence -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The own-rank normalization of a relator prefix selects one of
the TWO actual old-normalized sides. The marked complement turn and the
absence of any other eligible occurrence must prove this selection; equality
of quotient classes alone does not select an old representative. -/
theorem rank_relator_prefix_own_image_cases (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (i : ℕ) (hi : 1 ≤ i)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ j, j ≤ i → RankConstructionHypotheses m n j triangles)
    (R U V : FreeGroup (Fin m)) (hR : R ∈ relators n i)
    (hword : R.toWord = U.toWord ++ V.toWord) :
    rankCanonicalForm n i U = rankCanonicalForm n (i - 1) U ∨
      rankCanonicalForm n i U = (rankCanonicalForm n (i - 1) V)⁻¹ := by
  by_cases hi1 : i = 1
  · subst i
    simpa only [Nat.sub_self, rankCanonicalForm_zero] using
      rankOne_relator_prefix_image_cases n hn R U V hR hword
  have hi2 : 2 ≤ i := by omega
  by_cases hhalf : 2 * U.toWord.length ≤ R.toWord.length + 1
  · exact rank_relator_short_half_own_image_cases m n hm hn hbound i hi2 triangles
      hprev R U V hR hword hhalf
  have hcurrent := (hprev i le_rfl).toRankCoreHypotheses
  have hold := (hprev (i - 1) (Nat.sub_le i 1)).toRankCoreHypotheses
  have hRinv : R⁻¹ ∈ relators n i := hcurrent.rel_inv R hR
  have hinvword : R⁻¹.toWord = V⁻¹.toWord ++ U⁻¹.toWord := by
    simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_append] using
      congrArg FreeGroup.invRev hword
  have hVhalf : 2 * V⁻¹.toWord.length ≤ R⁻¹.toWord.length + 1 := by
    have hlen := congrArg List.length hword
    simp only [List.length_append] at hlen
    simp only [FreeGroup.toWord_inv, FreeGroup.invRev_length]
    omega
  have hRgroup : R = U * V := by
    simpa only [← FreeGroup.mul_mk, FreeGroup.mk_toWord] using congrArg FreeGroup.mk hword
  let f := QuotientGroup.mk' (Subgroup.normalClosure (⋃ j ≤ i, relators (m := m) n j))
  have hmem : R ∈ Subgroup.normalClosure (⋃ j ≤ i, relators n j) :=
    Subgroup.subset_normalClosure (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨le_rfl, hR⟩⟩)
  have hprod : f U * f V = 1 := by
    rw [← map_mul, ← hRgroup]
    exact (QuotientGroup.eq_one_iff R).mpr hmem
  have hquot : f U = f V⁻¹ := by
    have h := congrArg (fun z => z * (f V)⁻¹) hprod
    rw [map_inv]
    simpa only [mul_assoc, mul_inv_cancel, mul_one, one_mul] using h
  have hcan : rankCanonicalForm n i U = rankCanonicalForm n i V⁻¹ :=
    (hcurrent.classify U V⁻¹).mpr hquot
  obtain hleft | hright := rank_relator_short_half_own_image_cases m n hm hn hbound
    i hi2 triangles hprev R⁻¹ V⁻¹ U⁻¹ hRinv hinvword hVhalf
  · right
    exact hcan.trans (hleft.trans (hold.inv V))
  · left
    exact hcan.trans (hright.trans (by rw [hold.inv U, inv_inv]))

/-- A literal earlier relator fragment, normalized just before its own
rank, is six-bounded at every later rank. Fitting corrections use two old
caps and the retained trace; covering corrections use four free pieces and
one fixed cyclic marker phase. No later canonicality or classification is used. -/
theorem not_hasLargeRankPower_old_normalized_relator_fragment (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (i s : ℕ)
    (hi : 1 ≤ i) (his : i < s)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ j, j ≤ s - 1 → RankConstructionHypotheses m n j triangles)
    (R U : FreeGroup (Fin m)) (hR : R ∈ relators n i)
    (hU : U.toWord <:+: R.toWord) :
    ¬HasLargeRankPower n s 6 (rankCanonicalForm n (i - 1) U) := by
  have hcores : ∀ j, j ≤ s - 1 → RankCoreHypotheses m n j triangles :=
    fun j hj => (hprev j hj).toRankCoreHypotheses
  by_cases hi1 : i = 1
  · subst i
    rw [show 1 - 1 = 0 by omega, rankCanonicalForm_zero]
    have hsmall := not_hasLargeRankPower_rankOne_relator_fragment n s (by omega)
      (by omega) R U hR hU
    intro h
    exact hsmall (h.mono_threshold (by norm_num))
  obtain ⟨a, _, hcyc, hRpow⟩ :=
    relator_exists_primitive_root n i (by omega) (by omega) R hR
  have ha : a ^ n ∈ relators n i := by rw [← hRpow]; exact hR
  have hUperiod : U.toWord <:+: (List.replicate n a.toWord).flatten := by
    rw [← word_pow_of_cyclicallyReduced a hcyc n, ← hRpow]
    exact hU
  by_cases hi2 : i = 2
  · subst i
    have hUcan := rankTwo_fraction_mem_canonicalWords_one n hn hbound a U ha n hUperiod
    rw [show 2 - 1 = 1 by omega, rankOne_fixed n hn U hUcan]
    intro hlarge
    obtain ⟨b, _, _, hb, K, u, hperiod, hu, hlong⟩ :=
      (hasLargeRankPower_iff n s 6 U).mp hlarge
    have hlen := different_rank_relator_fraction_length_lt_two m n hm hn hbound 2 s
      le_rfl his hcores a b ha hb n K u (hu.trans hUperiod) hperiod
    have hlenQ : (u.length : ℚ) < 2 * (b.toWord.length : ℚ) := by exact_mod_cast hlen
    have hnonneg : (0 : ℚ) ≤ b.toWord.length := Nat.cast_nonneg _
    linarith only [hlenQ, hlong, hnonneg]
  have hi3 : 3 ≤ i := by omega
  obtain hCaps | hFour := exists_current_relator_fraction_caps_or_four_free_pieces
    n i (by omega) (by omega) (fun j hj => hcores j (by omega)) R U hR hU
  · obtain ⟨D, P, E, hword, hPU, hD, hE⟩ := hCaps
    intro hlarge
    obtain ⟨b, _, _, hb, K, u, hperiod, hu, hlong⟩ :=
      (hasLargeRankPower_iff n s 6 (rankCanonicalForm n (i - 1) U)).mp hlarge
    have hDfrag (v : List (Fin m × Bool)) (hv : v <:+: D.toWord)
        (hper : v <:+: (List.replicate K b.toWord).flatten) : v.length < 2 * b.toWord.length :=
      old_free_cap_later_relator_fraction_length_lt_two m n hm hn hbound i s hi3 his
        hcores D b hD hb K v hv hper
    have hEfrag (v : List (Fin m × Bool)) (hv : v <:+: E.toWord)
        (hper : v <:+: (List.replicate K b.toWord).flatten) : v.length < 2 * b.toWord.length :=
      old_free_cap_later_relator_fraction_length_lt_two m n hm hn hbound i s hi3 his
        hcores E b hE hb K v hv hper
    have hPfrag (v : List (Fin m × Bool)) (hv : v <:+: P.toWord)
        (hper : v <:+: (List.replicate K b.toWord).flatten) : v.length < 2 * b.toWord.length :=
      different_rank_relator_fraction_length_lt_two m n hm hn hbound i s (by omega) his
        hcores a b ha hb n K v ((hv.trans hPU).trans hUperiod) hper
    have hleft (v : List (Fin m × Bool)) (hv : v <:+: D.toWord ++ P.toWord)
        (hper : v <:+: (List.replicate K b.toWord).flatten) :
        v.length < 2 * b.toWord.length + 2 * b.toWord.length :=
      infix_length_lt_append D.toWord P.toWord (List.replicate K b.toWord).flatten
        (2 * b.toWord.length) (2 * b.toWord.length) hDfrag hPfrag v hv hper
    have hlen := infix_length_lt_append (D.toWord ++ P.toWord) E.toWord
      (List.replicate K b.toWord).flatten
        (2 * b.toWord.length + 2 * b.toWord.length) (2 * b.toWord.length) hleft hEfrag u
          (by rwa [hword] at hu) hperiod
    have hlenQ : (u.length : ℚ) < 6 * (b.toWord.length : ℚ) := by
      exact_mod_cast (show u.length < 6 * b.toWord.length by omega)
    exact lt_asymm hlong hlenQ
  · obtain ⟨D₀, D₁, D₂, D₃, hword, h₀, h₁, h₂, h₃⟩ := hFour
    exact not_hasLargeRankPower_later_of_four_old_free_pieces m n hm hn hbound i s
      hi3 his hcores (rankCanonicalForm n (i - 1) U) D₀ D₁ D₂ D₃ hword h₀ h₁ h₂ h₃

end BurnsideX.Proof
