/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerProfileFrame
public import LeanPool.BurnsideX.ART.Semicanonical.WinnerSetOrder

/-! # The positioned geometric part of an actual tied decision -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Proof data only: the exact marked complement, cap cuts and midpoint
phase used by one actual tied comparison. All candidate objects are parameters.
The winning bit and least-key side equivalence are deliberately separate. -/
structure RankWinnerTiedFrameHypotheses (m n s N : ℕ)
    (lengths : Fin N → ℕ)
    (words : Finset (Fin N) → FreeGroup (Fin m))
    (familyOcc signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (familyRoots signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m))
    (signedLeft : Finset (Fin N) → Fin N → List (Fin m × Bool))
    (corners : Fin N → Bool → Finset (Fin N)) (j : Fin N)
    (removedLeft removedRight capLeft capRight middle : List (Fin m × Bool))
    (cycles Iu Iv Fu Fv : ℕ) (shifted : FreeGroup (Fin m))
    (u₀ v₀ c d : List (Fin m × Bool))
    (p d₁ d₂ d₃ e : FreeGroup (Fin m)) (tail : List (Fin m × Bool)) : Prop where
  geometry :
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
            Fv u₀ v₀ c d

end BurnsideX.Proof
