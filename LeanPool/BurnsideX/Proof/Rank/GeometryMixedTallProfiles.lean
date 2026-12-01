/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.GeometryMixedTallLocalPreferences

/-! # Actual minimum and six-word preferences inherited from canonical windows -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

open scoped symmDiff

/-- Inheritance of the actual scalar minimum preference from the
canonical end windows for this tall label. The tied physical preference is
proved separately, retaining its actual positioned frame. -/
theorem rank_mixed_period_tall_original_minimum_le (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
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
      sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum corners choice)
    (j : Fin N) (htall : (n : ℚ) / 2 - 77 < cost j false false false) :
    cost j (minimum j false).1 false (minimum j false).2 ≤ cost j (minimum j true).1 true
        (minimum j true).2 := by
  obtain ⟨p, hpLeft, hpRight, hcomp⟩ :=
    exists_rank_mixed_period_tall_admissible_original_competitor
      m n hm hn hbound s hs triangles hprev A hA hsmall hnormal
      a L₁ R₁ L₂ R₂ Npow hNpow ha hnot hred₁ hred₂ hcan₁ hcan₂ hAword hred
      N lengths cores coreRoots words familyOcc familyRoots familyLeft familyRight
      sideOcc sideRoots signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots
      cost interacts allowedLeft allowedRight minimum corners
          hRun.toRankWinnerComparisonDataHypotheses j htall
  exact (hRun.minimum_le j false p ⟨hpLeft, hpRight⟩).trans hcomp

/-- Transport the actual positioned tied midpoint frame from the
canonical end window and prove that its least six-word symmetric-difference
key belongs to the original side. Every complement cut, phase lift and cap is
explicit. The choice/side-membership equivalence is NOT a premise of this
geometric statement; it is used only by the parent after this proof. -/
theorem rank_mixed_period_tall_tied_key_mem_original (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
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
      sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum corners choice)
    (j : Fin N) (htall : (n : ℚ) / 2 - 77 < cost j false false false)
    (htie : cost j (minimum j false).1 false (minimum j false).2 = cost j (minimum j true).1 true
        (minimum j true).2)
    (removedLeft removedRight capLeft capRight middle : List (Fin m × Bool))
    (cycles Iu Iv Fu Fv : ℕ) (shifted : FreeGroup (Fin m))
    (u₀ v₀ c d : List (Fin m × Bool))
    (p d₁ d₂ d₃ e : FreeGroup (Fin m)) (tail : List (Fin m × Bool))
    (hdata :
      RankComplementDiagramHypotheses m n s (familyOcc (corners j true) j).1
        ((familyRoots (corners j true) j ^ n)⁻¹ * FreeGroup.mk (familyOcc (corners j true)
            j).2.1).toWord
        (words (insert j (corners j true))) p d₁ d₂ d₃ e (signedRoots (insert j (corners j true))
            j) middle tail
        (signedOcc (insert j (corners j true)) j) (lengths j) ∧
      removedLeft = d₂.toWord ∧ removedRight = e.toWord ∧
      (signedOcc (insert j (corners j true)) j).1 ++ capLeft = p.toWord ++ d₃.toWord ∧
      ((familyRoots (corners j true) j ^ n)⁻¹ * FreeGroup.mk (familyOcc (corners j true)
          j).2.1).toWord =
        removedLeft ++ middle ++ removedRight ∧
      (signedOcc (insert j (corners j true)) j).2.1 = capLeft ++ middle ++ capRight ∧
      16 * lengths j ≤ middle.length ∧
      removedLeft.length < 15 * lengths j ∧ removedRight.length < 15 * lengths j ∧
      capLeft.length < 15 * lengths j ∧ capRight.length < 15 * lengths j ∧
      Iu + (signedLeft (corners j false) j).length = cycles * (familyRoots (corners j true) j ^
          n).toWord.length +
        (signedLeft (corners j true) j).length ∧
      Iv + removedLeft.length = cycles * (familyRoots (corners j true) j ^ n).toWord.length +
        capLeft.length ∧
      RankWinnerProfileFrameHypotheses m n s (familyRoots (corners j true) j) shifted
        (signedOcc (corners j false) j).2.1 (signedOcc (insert j (corners j true)) j).2.1 Iu Iv Fu
            Fv u₀ v₀ c d) :
    let leftWords : Finset (List (Fin m × Bool)) :=
      {u₀, FreeGroup.invRev u₀, c ++ u₀, u₀ ++ d,
        FreeGroup.invRev u₀ ++ FreeGroup.invRev c,
        FreeGroup.invRev d ++ FreeGroup.invRev u₀}
    let rightWords : Finset (List (Fin m × Bool)) :=
      {v₀, FreeGroup.invRev v₀, FreeGroup.invRev c ++ v₀, v₀ ++ FreeGroup.invRev d,
        FreeGroup.invRev v₀ ++ c, d ++ FreeGroup.invRev v₀}
    let leftKeys : Finset (ℕ ×ₗ List (Fin m ×ₗ Bool)) :=
      leftWords.image (fun w => toLex (w.length, w.map toLex))
    let rightKeys : Finset (ℕ ×ₗ List (Fin m ×ₗ Bool)) :=
      rightWords.image (fun w => toLex (w.length, w.map toLex))
    ∀ key : ℕ ×ₗ List (Fin m ×ₗ Bool),
      IsLeast (↑(leftKeys ∆ rightKeys) : Set (ℕ ×ₗ List (Fin m ×ₗ Bool))) key →
        key ∈ leftKeys := by
  intro leftWords rightWords leftKeys rightKeys key hleast
  apply least_symmDiff_mem_left_of_strict_witness leftKeys rightKeys key hleast
  exact exists_rank_mixed_period_tall_strict_original_key
      m n hm hn hbound s hs triangles hprev A hA hsmall hnormal
      a L₁ R₁ L₂ R₂ Npow hNpow ha hnot hred₁ hred₂ hcan₁ hcan₂ hAword hred
      N lengths cores coreRoots words familyOcc familyRoots familyLeft familyRight
      sideOcc sideRoots signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots
      cost interacts allowedLeft allowedRight minimum corners
          hRun.toRankWinnerComparisonDataHypotheses j htall htie
      removedLeft removedRight capLeft capRight middle cycles Iu Iv Fu Fv shifted
      u₀ v₀ c d p d₁ d₂ d₃ e tail hdata
      leftWords rightWords leftKeys rightKeys rfl rfl rfl rfl

end BurnsideX.Proof
