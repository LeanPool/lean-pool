/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerSmallProfileDecision
public import LeanPool.BurnsideX.Proof.Rank.GeometryMixedTallDecision

/-! # Canonical end-window policies in an actual mixed-period run -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Higher, periodic certification contexts inherit the decisions of the
original canonical end windows. For the actual selected finite run every
original side wins. Run existence and the empty-mask output are separate. -/
theorem rank_mixed_period_run_choice_false (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ s - 1 → RankConstructionHypotheses m n i triangles)
    (A : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n (s - 1))
    (hsmall : ¬HasLargeRankPower n s ((n : ℚ) - 154) A)
    (hnormal : RankNormalizationHypotheses m n s)
    (a L₁ R₁ L₂ R₂ : FreeGroup (Fin m)) (Npow : ℕ) (hNpow : 15 ≤ Npow)
    (ha : IsPrimitive a) (hnot : a ^ n ∉ (⋃ i ≤ s, relators n i))
    (hred₁ : FreeGroup.IsReduced (L₁.toWord ++ (List.replicate 15 a.toWord).flatten ++ R₁.toWord))
    (hred₂ : FreeGroup.IsReduced (L₂.toWord ++ (List.replicate 15 a.toWord).flatten ++ R₂.toWord))
    (hcan₁ : L₁ * a ^ 15 * R₁ ∈ canonicalWords n s)
    (hcan₂ : L₂ * a ^ 15 * R₂ ∈ canonicalWords n s)
    (hAword : A = L₁ * a ^ Npow * R₂)
    (hred : FreeGroup.IsReduced (L₁.toWord ++ (List.replicate Npow a.toWord).flatten ++ R₂.toWord))
    (N : ℕ)
    (lengths : Fin N → ℕ)
    (cores : Fin N → List (Fin m × Bool)) (coreRoots : Fin N → FreeGroup (Fin m))
    (words : Finset (Fin N) → FreeGroup (Fin m))
    (familyOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (familyRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m))
    (familyLeft familyRight : Finset (Fin N) → Fin N → List (Fin m × Bool))
    (sideOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (sideRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m))
    (signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m))
    (signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool))
    (sideCores : Fin N → Bool → List (Fin m × Bool))
    (sideCoreRoots : Fin N → Bool → FreeGroup (Fin m))
    (cost : Fin N → Bool → Bool → Bool → ℚ)
    (interacts : Fin N → Fin N → Prop)
    (allowedLeft allowedRight : Fin N → Bool → Prop)
    (minimum : Fin N → Bool → Bool × Bool)
    (corners : Fin N → Bool → Finset (Fin N)) (choice : ℕ → Bool)
    (hRun : RankWinnerRunHypotheses m n s N A lengths cores coreRoots words familyOcc familyRoots
      familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft signedRight
      sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum corners choice) :
    ∀ j : Fin N, choice j.val = false := by
  intro j
  by_cases hsmallRow : cost j false false false ≤ (n : ℚ) / 2 - 77
  · exact winner_choice_false_of_small_profile hRun.tables (minimum j) (choice j.val)
      j false false hsmallRow (hRun.winner j)
  · exact rank_mixed_period_tall_label_choice_false m n hm hn hbound s hs triangles hprev
      A hA hsmall hnormal a L₁ R₁ L₂ R₂ Npow hNpow ha hnot hred₁ hred₂ hcan₁ hcan₂ hAword hred
      N lengths cores coreRoots words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots cost interacts
      allowedLeft allowedRight minimum corners choice hRun j (lt_of_not_ge hsmallRow)

end BurnsideX.Proof
