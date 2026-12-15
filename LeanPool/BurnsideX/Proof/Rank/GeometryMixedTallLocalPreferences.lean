/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module


public import LeanPool.BurnsideX.Proof.Rank.GeometryMixedCanonicalEndTransport

/-! # Actual competitors and physical key witnesses inherited from end windows -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

open scoped symmDiff

/-- Higher: local certification transport from the canonical end windows must
provide one admissible original competitor for the actual turned minimum.
Feasibility is retained explicitly; the parent applies original minimality. -/
theorem exists_rank_mixed_period_tall_admissible_original_competitor (m n : ℕ) (hm : 2 ≤ m)
    (hn : Odd n)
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
    (corners : Fin N → Bool → Finset (Fin N))
    (hData : RankWinnerComparisonDataHypotheses m n s N A lengths cores coreRoots words familyOcc
        familyRoots
      familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft signedRight
      sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum corners)
    (j : Fin N) (htall : (n : ℚ) / 2 - 77 < cost j false false false) :
    ∃ p : Bool × Bool, allowedLeft j p.1 ∧ allowedRight j p.2 ∧
      cost j p.1 false p.2 ≤ cost j (minimum j true).1 true (minimum j true).2 := by
  obtain ⟨endWord, x, y, bit, hend, hlabel, p, hpL, hpR, hfirst, hlast⟩ :=
    exists_rank_mixed_period_tall_canonical_end_minimum_transport
      m n hm hn hbound s hs triangles hprev A hA hsmall hnormal a L₁ R₁ L₂ R₂ Npow hNpow
      ha hnot hred₁ hred₂ hcan₁ hcan₂ hAword hred N lengths cores coreRoots words
      familyOcc familyRoots familyLeft familyRight sideOcc sideRoots signedOcc signedRoots
      signedLeft signedRight sideCores sideCoreRoots cost interacts allowedLeft allowedRight
      minimum corners hData j htall
  have hcanEnd : endWord ∈ canonicalWords n s := by
    rcases hend with rfl | rfl
    · exact hcan₁
    · exact hcan₂
  have hpref := hlabel.original_choice m n hm hn hbound s hs triangles hprev endWord hcanEnd
  exact ⟨p, hpL, hpR, hfirst.trans (hpref.2.trans hlast)⟩

/-- Higher: transport the supplied ACTUAL positioned tied frame to the canonical
end window and exhibit a distinguishing original key smaller than every
opposite distinguishing key. No least-key or choice-side certificate is assumed
for this frame. All complement cuts, phase lifts and original contexts remain. -/
theorem exists_rank_mixed_period_tall_strict_original_key (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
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
    (corners : Fin N → Bool → Finset (Fin N))
    (hData : RankWinnerComparisonDataHypotheses m n s N A lengths cores coreRoots words familyOcc
        familyRoots
      familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft signedRight
      sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum corners)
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
            Fv u₀ v₀ c d)
    (leftWords rightWords : Finset (List (Fin m × Bool)))
    (leftKeys rightKeys : Finset (ℕ ×ₗ List (Fin m ×ₗ Bool)))
    (hLeftWords : leftWords =
      {u₀, FreeGroup.invRev u₀, c ++ u₀, u₀ ++ d,
        FreeGroup.invRev u₀ ++ FreeGroup.invRev c,
        FreeGroup.invRev d ++ FreeGroup.invRev u₀})
    (hRightWords : rightWords =
      {v₀, FreeGroup.invRev v₀, FreeGroup.invRev c ++ v₀, v₀ ++ FreeGroup.invRev d,
        FreeGroup.invRev v₀ ++ c, d ++ FreeGroup.invRev v₀})
    (hLeftKeys : leftKeys = leftWords.image (fun w => toLex (w.length, w.map toLex)))
    (hRightKeys : rightKeys = rightWords.image (fun w => toLex (w.length, w.map toLex))) :
    ∃ w : ℕ ×ₗ List (Fin m ×ₗ Bool),
      w ∈ leftKeys ∧ w ∉ rightKeys ∧
        ∀ v, v ∈ rightKeys → v ∉ leftKeys → w < v := by
  obtain ⟨endWord, x, y, bit, hend, hlabel, _, _, key, hleast, hside⟩ :=
    exists_rank_mixed_period_tall_canonical_end_tie_transport
      m n hm hn hbound s hs triangles hprev A hA hsmall hnormal a L₁ R₁ L₂ R₂ Npow hNpow
      ha hnot hred₁ hred₂ hcan₁ hcan₂ hAword hred N lengths cores coreRoots words
      familyOcc familyRoots familyLeft familyRight sideOcc sideRoots signedOcc signedRoots
      signedLeft signedRight sideCores sideCoreRoots cost interacts allowedLeft allowedRight
      minimum corners hData j htall htie removedLeft removedRight capLeft capRight middle
      cycles Iu Iv Fu Fv shifted u₀ v₀ c d p d₁ d₂ d₃ e tail hdata
      leftWords rightWords leftKeys rightKeys hLeftWords hRightWords hLeftKeys hRightKeys
  have hcanEnd : endWord ∈ canonicalWords n s := by
    rcases hend with rfl | rfl
    · exact hcan₁
    · exact hcan₂
  have hpref := hlabel.original_choice m n hm hn hbound s hs triangles hprev endWord hcanEnd
  have hkeyLeft : key ∈ leftKeys := hside.mpr hpref.1
  have hkeyDiff : key ∈ leftKeys ∆ rightKeys := hleast.1
  have hkeyNotRight : key ∉ rightKeys := by
    rcases Finset.mem_symmDiff.mp hkeyDiff with hleft | hright
    · exact hleft.2
    · exact False.elim (hright.2 hkeyLeft)
  refine ⟨key, hkeyLeft, hkeyNotRight, ?_⟩
  intro v hvRight hvNotLeft
  have hvDiff : v ∈ leftKeys ∆ rightKeys := Finset.mem_symmDiff.mpr (Or.inr ⟨hvRight, hvNotLeft⟩)
  exact lt_of_le_of_ne (hleast.2 hvDiff) (fun heq => hvNotLeft (heq ▸ hkeyLeft))

end BurnsideX.Proof
