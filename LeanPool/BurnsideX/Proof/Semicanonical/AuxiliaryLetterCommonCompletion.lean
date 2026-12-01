/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.AuxiliaryProductInterface
public import LeanPool.BurnsideX.Proof.Semicanonical.PreparationHighHistoryFork
public import LeanPool.BurnsideX.Proof.Semicanonical.AuxiliaryLetterProduct
public import LeanPool.BurnsideX.Proof.Semicanonical.Refinement
public import LeanPool.BurnsideX.Proof.Semicanonical.HighChainCompletion
public import LeanPool.BurnsideX.Proof.Semicanonical.ChosenWinnerEndpoint
public import LeanPool.BurnsideX.Proof.Turns.AppendLetterTransport
import LeanPool.BurnsideX.Proof.Semicanonical.AuxiliaryBandArithmetic

/-! # The bounded fork where the two actual letter seam histories separate -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Higher: complete the two actual appended-letter seam histories to
one small old-canonical endpoint. This chooses one controlled completion;
it makes no claim about arbitrary prescribed refinement endpoints or bands
along the unbounded prefixes of the selected histories. -/
theorem exists_rank_appended_preparations_small_common_completion (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ s - 1 → RankConstructionHypotheses m n i triangles)
    (A B : {X : FreeGroup (Fin m) // X ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) X})
    (hA : ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) A.val)
    (hB : ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) B.val)
    (x : Fin m × Bool) (hx : FreeGroup.mk [x] ∈ canonicalWords n (s - 1))
    (p q X C L Q R U V p' q' X' C' L' Q' R' U' V' : FreeGroup (Fin m))
    (hprepared : RankPreparedProductHypotheses m n s ((n : ℚ) / 2 + 47)
      A.val B.val p q X C L Q R U V)
    (hprepared' : RankPreparedProductHypotheses m n s ((n : ℚ) / 2 + 77)
      A.val (rankCanonicalForm n (s - 1) (B.val * FreeGroup.mk [x]))
      p' q' X' C' L' Q' R' U' V') :
    ∃ H : FreeGroup (Fin m), H ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower n s (((n / 2 : ℕ) : ℚ) + 46) H ∧
      Relation.ReflTransGen (IsRankTurnAtLeast n s 139)
        (rankCanonicalForm n (s - 1) (C * FreeGroup.mk [x])) H ∧
      Relation.ReflTransGen (IsRankTurnAtLeast n s 139) C' H := by
  have hcores : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles :=
    fun i hi => (hprev i hi).toRankCoreHypotheses
  have hnQ : (491 : ℚ) ≤ n := Nat.cast_le.mpr hbound
  have hodd := hn
  obtain ⟨k, hk⟩ := hodd
  have hWideEnd : (n : ℚ) / 2 + 77 + 46 ≤ (n : ℚ) - 122 :=
    auxiliary_preparation_wide_source_terminal_le ((Nat.le_add_right 491 0).trans hbound) le_rfl
  have hNarrowEnd : (n : ℚ) / 2 + 47 + 46 + 15 ≤ (n : ℚ) - 122 := by
    rw [show (n : ℚ) / 2 + 47 + 46 = (n : ℚ) / 2 + 93 from
          auxiliary_half_add_add n 47 46, show (n : ℚ) / 2 + 93 + 15 = (n : ℚ) / 2 + 108 from
          auxiliary_half_add_add n 93 15]
    exact auxiliary_half_add_le_sub (a := 108) (b := 122)
      ((Nat.le_add_right 460 31).trans hbound)
  have hkHalf : (k : ℚ) ≤ (n : ℚ) / 2 := by
    apply auxiliary_nat_le_half
    rw [hk, Nat.mul_comm k 2]
    exact Nat.le_add_right _ _
  have hHalfUpper : (n : ℚ) / 2 ≤ ((k + 1 : ℕ) : ℚ) := by
    apply (div_le_iff₀ zero_lt_two).mpr
    have hNat : n ≤ (k + 1) * 2 := by
      rw [hk, Nat.add_mul, Nat.one_mul, Nat.mul_comm k 2]
      exact Nat.add_le_add_left (Nat.le_succ 1) _
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using (Nat.cast_le (α := ℚ)).mpr hNat
  have hHistoryAboveLower : (n : ℚ) / 2 + 61 + 15 ≤ ((k + 77 : ℕ) : ℚ) := by
    calc
      _ = (n : ℚ) / 2 + 76 := auxiliary_half_add_add n 61 15
      _ ≤ ((k + 1 : ℕ) : ℚ) + 76 := add_le_add hHalfUpper le_rfl
      _ = ((k + 1 + 76 : ℕ) : ℚ) := (Nat.cast_add (R := ℚ) (k + 1) 76).symm
      _ = _ := by rw [Nat.add_assoc]
  have hHistoryBelowTerminal : ((k + 77 : ℕ) : ℚ) ≤ (n : ℚ) / 2 + 77 + 46 := by
    rw [Nat.cast_add, show (n : ℚ) / 2 + 77 + 46 = (n : ℚ) / 2 + 123 from
          auxiliary_half_add_add n 77 46]
    exact (add_le_add hkHalf le_rfl).trans (auxiliary_half_add_le (Nat.le_add_right 77 46))
  have hLeftFork : (n : ℚ) / 2 + 61 + 46 + 1 / 2 ≤ (n : ℚ) - 122 := by
    exact preparation_wide_band_add_le hbound
      (auxiliary_half_add_le (Nat.le_add_right 61 16))
  have hkQ := congrArg (fun v : ℕ => (v : ℚ)) hk
  norm_num only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hkQ
  obtain ⟨N, F, _P, _M, _S, hF₀, _hP₀, _hS₀, hFN, _hPN, _hMN, _hSN,
    _hstates, _hfree, hsteps⟩ := hprepared.selected_run
  let G : ℕ → FreeGroup (Fin m) := fun i =>
    rankCanonicalForm n (s - 1) (F i * FreeGroup.mk [x])
  have hstart : rankCanonicalForm n (s - 1)
      (A.val * rankCanonicalForm n (s - 1) (B.val * FreeGroup.mk [x])) = G 0 := by
    dsimp only [G]
    rw [hF₀]
    calc
      _ = rankCanonicalForm n (s - 1) (A.val * (B.val * FreeGroup.mk [x])) :=
        rankCanonicalForm_mul_right (hcores (s - 1) le_rfl) _ _
      _ = rankCanonicalForm n (s - 1) ((A.val * B.val) * FreeGroup.mk [x]) :=
        congrArg (rankCanonicalForm n (s - 1)) (mul_assoc _ _ _).symm
      _ = _ := (rankCanonicalForm_mul_left (hcores (s - 1) le_rfl) _ _).symm
  have hGend : G N = rankCanonicalForm n (s - 1) (C * FreeGroup.mk [x]) := by
    dsimp only [G]
    rw [hFN]
  have hGbound : ¬HasLargeRankPower n s ((n : ℚ) - 122) (G N) := by
    rw [hGend]
    have hboundCx := not_hasLargeRankPower_normalized_mul_letter m n hm hn hbound s
      ((Nat.succ_pos 1).trans_le hs) hcores ((n : ℚ) / 2 + 47 + 46)
      (add_nonneg (auxiliary_half_add_nonneg n 47) (Nat.cast_nonneg 46 : (0 : ℚ) ≤ 46))
      C hprepared.canonical hprepared.bounded x hx
    exact fun hlarge => hboundCx (hlarge.mono_threshold hNarrowEnd)
  have hstepG (i : ℕ) (hi : i < N) :
      IsRankTurnAtLeast n s (k + 77 : ℕ) (G i) (G (i + 1)) := by
    apply rank_turn_append_letter_of_measure m n hm hn hbound s (by omega) hcores
      (k + 77) (by omega) (F i) (F (i + 1))
    · apply (hsteps i hi).measured.mono_threshold
      norm_num only [Nat.cast_add, Nat.cast_ofNat]
      split_ifs <;> linarith only [hnQ, hkQ]
    · exact hx
  have hAsmall : ¬HasLargeRankPower n s ((n : ℚ) / 2 + 61) A.val :=
    fun hlarge => hA (hlarge.mono_threshold (auxiliary_half_add_le (Nat.le_add_right 46 15)))
  have hBxsmall : ¬HasLargeRankPower n s ((n : ℚ) / 2 + 61)
      (rankCanonicalForm n (s - 1) (B.val * FreeGroup.mk [x])) := by
    have hthreshold : (n : ℚ) / 2 + 46 + 15 = (n : ℚ) / 2 + 61 := auxiliary_half_add_add n 46 15
    simpa only [hthreshold] using not_hasLargeRankPower_normalized_mul_letter
      m n hm hn hbound s ((Nat.succ_pos 1).trans_le hs) hcores ((n : ℚ) / 2 + 46)
      (auxiliary_half_add_nonneg n 46) B.val B.property.1 hB x hx
  obtain ⟨Z, hZ, hsmallZ, hZC', hZG⟩ :=
    exists_bounded_fork_of_preparation_and_high_history hm hn hbound ((Nat.succ_pos 1).trans_le
        hs) hcores
      ((n : ℚ) / 2 + 61) ((n : ℚ) / 2 + 77) ((n : ℚ) - 122) (k + 77 : ℕ)
      (auxiliary_nat_le_half_add (a := 125) ((Nat.le_add_right 250 241).trans hbound) 61)
          hLeftFork hWideEnd
      hHistoryAboveLower hHistoryBelowTerminal
      (hWideEnd.trans (sub_le_sub_left (Nat.cast_le.mpr (Nat.le_add_right 46 76)) _))
      (auxiliary_half_add_le (Nat.le_add_right 61 16)) hAsmall hBxsmall hprepared' G N hstart
          hGbound hstepG
  obtain ⟨H, hH, hsmallH, hCH⟩ := exists_semicanonical_refinement_chain
    m n hm hn hbound s ((Nat.succ_pos 1).trans_le hs) hcores
    ((n : ℚ) / 2 + 15) ((n : ℚ) / 2 + 77 + 46)
    (auxiliary_half_add_le le_rfl)
    (by rw [show (n : ℚ) / 2 + 15 + 31 = (n : ℚ) / 2 + 46 from
          auxiliary_half_add_add n 15 31, show (n : ℚ) / 2 + 77 + 46 = (n : ℚ) / 2 + 123 from
          auxiliary_half_add_add n 77 46]
        exact auxiliary_half_add_le (Nat.le_add_right 46 77))
    (hWideEnd.trans (sub_le_sub_left (Nat.cast_le.mpr (Nat.le_add_right 108 14)) _))
    C' hprepared'.canonical hprepared'.bounded
  have hHbound : ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) H := by
    have hthreshold : (n : ℚ) / 2 + 15 + 31 = (n : ℚ) / 2 + 46 := auxiliary_half_add_add n 15 31
    simpa only [hthreshold] using hsmallH
  have hCH' : Relation.ReflTransGen (IsRankTurnAtLeast n s 139) C' H :=
    Relation.ReflTransGen.mono (fun _ _ ht =>
      ht.2.2.mono_threshold (auxiliary_nat_le_half_add (a := 139) ((Nat.le_add_right 278
          213).trans hbound) 15)) _ _ hCH
  obtain ⟨Hbar, hHbar, hSmallHbar, _hWinnerH, hHHbar⟩ :=
    exists_rank_chosen_natural_half_endpoint m n hm hn hbound s hs triangles hprev H hH hHbound
  have hCHbar := hCH'.trans hHHbar
  have hGH := high_turn_chain_of_two_high_chains_to_integral_small_endpoint
    m n hm hn hbound s ((Nat.succ_pos 1).trans_le hs) hcores Z (G N) Hbar hZ
      hsmallZ hSmallHbar hZG (hZC'.trans hCHbar)
  exact ⟨Hbar, hHbar, hSmallHbar, by simpa only [hGend] using hGH, hCHbar⟩

end BurnsideX.Proof
