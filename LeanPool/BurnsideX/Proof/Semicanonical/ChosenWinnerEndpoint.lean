/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerRunIngredients
public import LeanPool.BurnsideX.Proof.Semicanonical.SignedDirectedMaskPath

/-! # An actual chosen endpoint and its directed high path -/

@[expose] public section

namespace BurnsideX.Proof

open ART

/-- Follow the same certified run that proves the endpoint's natural-half
bound. The input retains the wider existing band; only the chosen output
is required to satisfy the smaller directed-path budget. -/
theorem exists_rank_chosen_natural_half_endpoint (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ s - 1 → RankConstructionHypotheses m n i triangles)
    (A : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n (s - 1))
    (hsmall : ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) A) :
    ∃ B : FreeGroup (Fin m), B ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower n s (((n / 2 : ℕ) : ℚ) + 46) B ∧
      IsRankWinnerOutput n s A B ∧
      Relation.ReflTransGen (IsRankTurnAtLeast n s 139) A B := by
  classical
  have hhalf : (169 : ℚ) ≤ (n : ℚ) / 2 := by
    apply (le_div_iff₀ zero_lt_two).mpr
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      (Nat.cast_le (α := ℚ)).mpr (show 169 * 2 ≤ n from
        (Nat.le_add_right 338 153).trans hbound)
  have hband : (n : ℚ) / 2 + 46 ≤ (n : ℚ) - 123 := by
    apply (le_sub_iff_add_le).mpr
    rw [add_assoc, show (46 : ℚ) + 123 = 169 from (Nat.cast_add 46 123).symm]
    exact (add_le_add le_rfl hhalf).trans_eq (add_halves _)
  have hmu : ¬HasLargeRankPower n s ((n : ℚ) - 123) A :=
    fun hlarge => hsmall (hlarge.mono_threshold hband)
  obtain ⟨N, lengths, cores, coreRoots, words, familyOcc, familyRoots, familyLeft,
    familyRight, sideOcc, sideRoots, signedOcc, signedRoots, signedLeft, signedRight,
    sideCores, sideCoreRoots, cost, interacts, allowedLeft, allowedRight, minimum,
    corners, choice, hRun⟩ :=
    exists_rank_winner_run_succ m n hm hn hbound s hs triangles hprev A hA hmu
  obtain ⟨compareLeft, compareRight, hcompare⟩ :=
    exists_rank_winner_comparison_policies_succ m n hm hn hbound s hs triangles hprev
      A hA hmu N lengths cores coreRoots words familyOcc familyRoots familyLeft familyRight
      sideOcc sideRoots signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots
      cost interacts allowedLeft allowedRight minimum corners choice hRun
  let T := Finset.univ.filter (fun i : Fin N => choice i.val = true)
  have hprevCore : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles :=
    fun i hi => (hprev i hi).toRankCoreHypotheses
  have hT : ¬HasLargeRankPower n s (((n / 2 : ℕ) : ℚ) + 46) (words T) :=
    not_hasLargeRankPower_of_winner_mask hRun.family hRun.signed hm hn hbound
      ((Nat.le_succ 1).trans hs) hprevCore hRun.tables compareLeft compareRight
      hcompare.left hcompare.right hcompare.left_boundary hcompare.right_boundary
      minimum hcompare.minimum_le choice hRun.winner
  have hE : ∀ i j : Fin N,
      (i.val + 1 = j.val ∨ j.val + 1 = i.val) ↔ i ⋖ j ∨ j ⋖ i := by
    intro i j
    simp only [Fin.covBy_iff, Nat.covBy_iff_add_one_eq]
  have hpath := rank_signed_masks_high_chain_to_integral_small_endpoint hRun.signed
    ((Nat.le_add_right 491 0).trans hbound) ((Nat.le_succ 1).trans hs) hE ∅ T hT
  rw [hRun.family.source] at hpath
  refine ⟨words T, (hRun.family.stage T).canonical, hT, ?_, hpath⟩
  exact (isRankWinnerOutput_iff n s A (words T)).mpr
    ⟨hA, hmu, N, lengths, cores, coreRoots, words, familyOcc, familyRoots, familyLeft,
      familyRight, sideOcc, sideRoots, signedOcc, signedRoots, signedLeft, signedRight,
      sideCores, sideCoreRoots, cost, interacts, allowedLeft, allowedRight, minimum,
      corners, choice, hRun, rfl⟩

end BurnsideX.Proof
