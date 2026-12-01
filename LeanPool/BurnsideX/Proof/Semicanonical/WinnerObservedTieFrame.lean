/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerObservedLabelInterface
public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerTiedFrameInterface

/-! # One actual observed run and its chosen physical tied frame

The complete run, both row values, the bit, the actual diagram cuts and
its least-key certificate are existential witnesses of one joint bundle.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

open scoped symmDiff

/-- An observed label with one of its actual tied comparison frames.
The bit and least key belong to the SAME full run and the displayed frame. -/
structure RankWinnerObservedTieFrameHypotheses (m n s : ℕ) (A : FreeGroup (Fin m))
    (falseCost trueCost : ℚ) (bit : Bool)
    (a shifted : FreeGroup (Fin m)) (positive negative : List (Fin m × Bool))
    (Iu Iv Fu Fv : ℕ) (u₀ v₀ c d : List (Fin m × Bool)) : Prop where
  realizes :
    ∃ (M : ℕ) (lengths : Fin M → ℕ),
    ∃ cores : Fin M → List (Fin m × Bool), ∃ coreRoots : Fin M → FreeGroup (Fin m),
    ∃ words : Finset (Fin M) → FreeGroup (Fin m),
    ∃ familyOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool),
    ∃ familyRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m),
    ∃ familyLeft familyRight : Finset (Fin M) → Fin M → List (Fin m × Bool),
    ∃ sideOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool),
    ∃ sideRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m),
    ∃ signedOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool),
    ∃ signedRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m),
    ∃ signedLeft signedRight : Finset (Fin M) → Fin M → List (Fin m × Bool),
    ∃ sideCores : Fin M → Bool → List (Fin m × Bool),
    ∃ sideCoreRoots : Fin M → Bool → FreeGroup (Fin m),
    ∃ cost : Fin M → Bool → Bool → Bool → ℚ,
    ∃ interacts : Fin M → Fin M → Prop,
    ∃ allowedLeft allowedRight : Fin M → Bool → Prop,
    ∃ minimum : Fin M → Bool → Bool × Bool,
    ∃ corners : Fin M → Bool → Finset (Fin M), ∃ choice : ℕ → Bool, ∃ j : Fin M,
      RankWinnerRunHypotheses m n s M A lengths cores coreRoots words familyOcc familyRoots
        familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft signedRight
        sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum corners choice ∧
      falseCost = cost j (minimum j false).1 false (minimum j false).2 ∧
      trueCost = cost j (minimum j true).1 true (minimum j true).2 ∧ bit = choice j.val ∧
      a = familyRoots (corners j true) j ∧
      positive = (signedOcc (corners j false) j).2.1 ∧
      negative = (signedOcc (insert j (corners j true)) j).2.1 ∧
      ∃ removedLeft removedRight capLeft capRight middle : List (Fin m × Bool),
      ∃ cycles : ℕ, ∃ p d₁ d₂ d₃ e : FreeGroup (Fin m), ∃ tail : List (Fin m × Bool),
        RankWinnerTiedFrameHypotheses m n s M lengths words familyOcc signedOcc
          familyRoots signedRoots signedLeft corners j
          removedLeft removedRight capLeft capRight middle cycles Iu Iv Fu Fv shifted
          u₀ v₀ c d p d₁ d₂ d₃ e tail ∧
        (let leftWords : Finset (List (Fin m × Bool)) :=
          {u₀, FreeGroup.invRev u₀, c ++ u₀, u₀ ++ d,
            FreeGroup.invRev u₀ ++ FreeGroup.invRev c,
            FreeGroup.invRev d ++ FreeGroup.invRev u₀}
         let rightWords : Finset (List (Fin m × Bool)) :=
          {v₀, FreeGroup.invRev v₀, FreeGroup.invRev c ++ v₀, v₀ ++ FreeGroup.invRev d,
            FreeGroup.invRev v₀ ++ c, d ++ FreeGroup.invRev v₀}
         ∃ key : ℕ ×ₗ List (Fin m ×ₗ Bool),
           IsLeast (↑(leftWords.image (fun w => toLex (w.length, w.map toLex)) ∆
             rightWords.image (fun w => toLex (w.length, w.map toLex))) : Set _) key ∧
           (choice j.val = false ↔ key ∈ leftWords.image (fun w => toLex (w.length, w.map toLex))))

/-- Retain the actual row/bit observation and its same displayed physical
frame and key. All three conclusions share the parameters chosen above. -/
theorem RankWinnerObservedTieFrameHypotheses.projections {m n s : ℕ}
    {A : FreeGroup (Fin m)} {falseCost trueCost : ℚ} {bit : Bool}
    {a shifted : FreeGroup (Fin m)} {positive negative : List (Fin m × Bool)}
    {Iu Iv Fu Fv : ℕ} {u₀ v₀ c d : List (Fin m × Bool)}
    (h : RankWinnerObservedTieFrameHypotheses m n s A falseCost trueCost bit
      a shifted positive negative Iu Iv Fu Fv u₀ v₀ c d) :
    RankWinnerObservedLabelHypotheses m n s A falseCost trueCost bit ∧
    RankWinnerProfileFrameHypotheses m n s a shifted positive negative Iu Iv Fu Fv u₀ v₀ c d ∧
    a ^ n ∈ relators n s ∧
    (let leftWords : Finset (List (Fin m × Bool)) :=
      {u₀, FreeGroup.invRev u₀, c ++ u₀, u₀ ++ d,
        FreeGroup.invRev u₀ ++ FreeGroup.invRev c,
        FreeGroup.invRev d ++ FreeGroup.invRev u₀}
     let rightWords : Finset (List (Fin m × Bool)) :=
      {v₀, FreeGroup.invRev v₀, FreeGroup.invRev c ++ v₀, v₀ ++ FreeGroup.invRev d,
        FreeGroup.invRev v₀ ++ c, d ++ FreeGroup.invRev v₀}
     ∃ key : ℕ ×ₗ List (Fin m ×ₗ Bool),
       IsLeast (↑(leftWords.image (fun w => toLex (w.length, w.map toLex)) ∆
         rightWords.image (fun w => toLex (w.length, w.map toLex))) : Set _) key ∧
       (key ∈ leftWords.image (fun w => toLex (w.length, w.map toLex)) ↔ bit = false)) := by
  obtain ⟨M, lengths, cores, coreRoots, words, familyOcc, familyRoots,
    familyLeft, familyRight, sideOcc, sideRoots, signedOcc, signedRoots,
    signedLeft, signedRight, sideCores, sideCoreRoots, cost, interacts,
    allowedLeft, allowedRight, minimum, corners, choice, j, hRun, hx, hy, hbit,
    ha, hpositive, hnegative, removedLeft, removedRight, capLeft, capRight, middle,
    cycles, p, d₁, d₂, d₃, e, tail, hframe, key, hleast, hside⟩ := h.realizes
  refine ⟨⟨⟨M, lengths, cores, coreRoots, words, familyOcc, familyRoots,
    familyLeft, familyRight, sideOcc, sideRoots, signedOcc, signedRoots,
    signedLeft, signedRight, sideCores, sideCoreRoots, cost, interacts,
    allowedLeft, allowedRight, minimum, corners, choice, j, hRun, hx, hy, hbit⟩⟩,
    ?_, ?_, key, hleast, ?_⟩
  · simpa only [ha, hpositive, hnegative] using hframe.geometry.2.2.2.2.2.2.2.2.2.2.2.2.2
  · rw [ha]
    exact (hRun.family.stage (corners j true)).relator j (by
      apply Finset.mem_sdiff.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      intro hj
      rcases (hRun.corner j true j).mp hj with ⟨hjj, _⟩ | ⟨hjj, _⟩
      · exact (lt_irrefl j) hjj.lt
      · exact (lt_irrefl j) hjj.lt)
  · simpa only [hbit] using hside.symm

end BurnsideX.Proof
