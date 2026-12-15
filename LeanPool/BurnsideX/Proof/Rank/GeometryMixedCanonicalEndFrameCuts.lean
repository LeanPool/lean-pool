/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.GeometryMixedCanonicalEndPhase

/-! # Canonical-end physical circles and midpoint cut sums

Keep one actual observed end run and its chosen tied frame together.
The geometric transport supplies the circle rotation and the exact sum
of start lifts. Equality of the four midpoint words is a proved consequence.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Higher: locate the actual tied comparison in one supplied canonical
end window. Match its two scalar minima, its physical relator circle and
the exact sum of midpoint start lifts. The actual end run retains its own
chosen frame and key; no original-side choice is asserted by this lemma. -/
theorem exists_rank_mixed_period_tall_canonical_end_frame_cuts (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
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
            Fv u₀ v₀ c d) :
    ∃ (endWord : FreeGroup (Fin m)) (x y : ℚ) (bit : Bool),
      (endWord = L₁ * a ^ 15 * R₁ ∨ endWord = L₂ * a ^ 15 * R₂) ∧
      x = cost j (minimum j false).1 false (minimum j false).2 ∧
      y = cost j (minimum j true).1 true (minimum j true).2 ∧
      ∃ a' shifted' : FreeGroup (Fin m), ∃ positive' negative' : List (Fin m × Bool),
      ∃ Iu' Iv' Fu' Fv' : ℕ, ∃ u' v' c' d' : List (Fin m × Bool),
      ∃ origin lift : ℕ,
        RankWinnerObservedTieFrameHypotheses m n s endWord x y bit
          a' shifted' positive' negative' Iu' Iv' Fu' Fv' u' v' c' d' ∧
        (a' ^ n).toWord = ((familyRoots (corners j true) j) ^ n).toWord.rotate origin ∧
        Iu' + Iv' + 2 * origin = Iu + Iv + 2 * (((familyRoots (corners j true) j) ^
            n).toWord.length * lift) := by
  obtain ⟨endWord, x, y, bit, hend, hx, hy, a', shifted', positive', negative',
    Iu', Iv', Fu', Fv', u', v', c', d', origin, hObserved, hcircle, hphase⟩ :=
    exists_rank_mixed_period_tall_canonical_end_phase_congruence
      m n hm hn hbound s hs triangles hprev A hA hsmall hnormal
      a L₁ R₁ L₂ R₂ Npow hNpow ha hnot hred₁ hred₂ hcan₁ hcan₂ hAword hred
      N lengths cores coreRoots words familyOcc familyRoots familyLeft familyRight
      sideOcc sideRoots signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots
      cost interacts allowedLeft allowedRight minimum corners hData j htall htie
      removedLeft removedRight capLeft capRight middle cycles Iu Iv Fu Fv shifted
      u₀ v₀ c d p d₁ d₂ d₃ e tail hdata
  let circle := ((familyRoots (corners j true) j) ^ n).toWord
  obtain ⟨k, lift, hlift⟩ := exists_nonnegative_even_cut_lift circle.length
    (Iu + Iv) (Iu' + Iv') origin hphase
  have hrotation : circle.rotate (origin + circle.length * k) = circle.rotate origin := by
    calc
      _ = circle.rotate (circle.length * k + origin) := congrArg circle.rotate (Nat.add_comm _ _)
      _ = (circle.rotate (circle.length * k)).rotate origin := (List.rotate_rotate _ _ _).symm
      _ = _ := by rw [List.rotate_length_mul]
  refine ⟨endWord, x, y, bit, hend, hx, hy, a', shifted', positive', negative',
    Iu', Iv', Fu', Fv', u', v', c', d', origin + circle.length * k, lift,
    hObserved, ?_, ?_⟩
  · change (a' ^ n).toWord = circle.rotate (origin + circle.length * k)
    rw [hrotation]
    exact hcircle
  · simpa only [circle, Nat.mul_assoc] using hlift

end BurnsideX.Proof
