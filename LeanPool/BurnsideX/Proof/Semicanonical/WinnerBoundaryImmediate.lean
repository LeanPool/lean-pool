/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerBoundaryBounds
public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerRunIngredients

/-! # Boundary immediate canonicality of an actual winner source -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- At a higher rank, the boundary mark bounds force the actual winner mask
to be empty. Only the preceding rank construction is needed. -/
theorem canonicalWords_succ_of_boundary_bounds (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ s - 1 → RankConstructionHypotheses m n i triangles)
    (A : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n (s - 1))
    (hBounds : RankPowerBoundaryBounds n s (rankImmediateThreshold n) A) :
    A ∈ canonicalWords n s := by
  have h483 : 483 ≤ n := (Nat.le_add_right 483 8).trans hbound
  have hMuThreshold : (180 : ℚ) ≤ (n : ℚ) - 123 := by
    apply (le_sub_iff_add_le).mpr
    have h303 : 180 + 123 ≤ n := (Nat.le_add_right 303 180).trans h483
    simpa only [Nat.cast_add, Nat.cast_ofNat] using (Nat.cast_le (α := ℚ)).mpr h303
  have hHalf : (180 : ℚ) ≤ (n : ℚ) / 2 := by
    apply (le_div_iff₀ zero_lt_two).mpr
    have h360 : 180 * 2 ≤ n := (Nat.le_add_right 360 123).trans h483
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using (Nat.cast_le (α := ℚ)).mpr h360
  have hMu : ¬HasLargeRankPower n s ((n : ℚ) - 123) A :=
    fun h => hBounds.1 (h.mono_threshold hMuThreshold)
  have hWide : ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) A :=
    fun h => hBounds.1 (h.mono_threshold
      (hHalf.trans (le_add_of_nonneg_right (Nat.cast_nonneg (α := ℚ) 46))))
  obtain ⟨N, lengths, cores, coreRoots, words, familyOcc, familyRoots, familyLeft, familyRight,
      sideOcc, sideRoots, signedOcc, signedRoots, signedLeft, signedRight, sideCores,
      sideCoreRoots, cost, interacts, allowedLeft, allowedRight, minimum, corners, choice, hRun⟩ :=
    exists_rank_winner_run_succ m n hm hn hbound s hs triangles hprev A hA hMu
  have hfalse := rank_winner_run_choice_false_of_boundary_bounds h483
    ((Nat.succ_pos 1).trans_le hs) hBounds hRun
  have hmask : Finset.univ.filter (fun i : Fin N => choice i.val = true) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro j _ hj
    exact Bool.false_ne_true ((hfalse j).symm.trans hj)
  apply (canonicalWords_succ_iff_winner_output n s hs A).mpr
  refine ⟨A, hA, hWide, (isRankWinnerOutput_iff n s A A).mpr ?_⟩
  refine ⟨hA, hMu, N, lengths, cores, coreRoots, words, familyOcc, familyRoots, familyLeft,
    familyRight, sideOcc, sideRoots, signedOcc, signedRoots, signedLeft, signedRight, sideCores,
    sideCoreRoots, cost, interacts, allowedLeft, allowedRight, minimum, corners, choice, hRun, ?_⟩
  rw [hmask, hRun.family.source]

end BurnsideX.Proof
