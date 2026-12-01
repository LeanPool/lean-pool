/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerObservedTieFrame
public import LeanPool.BurnsideX.ART.Word.BoundaryLiftCongruence

/-! # An actual observed frame with its transported physical boundary cuts -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

open scoped symmDiff

/-- One full observed run supplies the cuts, cycle counts, frame and least
key simultaneously. The boundary balance uses those same actual witnesses. -/
structure RankWinnerObservedBoundaryFrameHypotheses (m n s : ℕ) (A : FreeGroup (Fin m))
    (falseCost trueCost : ℚ) (bit : Bool)
    (oldCircle : List (Fin m × Bool)) (oldIn oldOut origin : ℕ)
    (a shifted : FreeGroup (Fin m)) (positive negative : List (Fin m × Bool))
    (Iu Iv Fu Fv : ℕ) (u₀ v₀ c d : List (Fin m × Bool)) : Prop where
  circle : (a ^ n).toWord = oldCircle.rotate origin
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
        Nat.ModEq (2 * oldCircle.length)
          (((signedLeft (corners j true) j).length + capLeft.length) + oldIn + 2 * origin)
          (oldOut + ((signedLeft (corners j false) j).length + removedLeft.length)) ∧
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

/-- Recover the actual observed frame and its doubled midpoint phase
from the literal boundary balance in that same realizing run. -/
theorem RankWinnerObservedBoundaryFrameHypotheses.to_observed_phase {m n s : ℕ}
    {A : FreeGroup (Fin m)} {falseCost trueCost : ℚ} {bit : Bool}
    {oldCircle : List (Fin m × Bool)} {oldIn oldOut origin : ℕ}
    {a shifted : FreeGroup (Fin m)} {positive negative : List (Fin m × Bool)}
    {Iu Iv Fu Fv : ℕ} {u₀ v₀ c d : List (Fin m × Bool)}
    (h : RankWinnerObservedBoundaryFrameHypotheses m n s A falseCost trueCost bit
      oldCircle oldIn oldOut origin a shifted positive negative Iu Iv Fu Fv u₀ v₀ c d)
    (oldLift : ℕ) (hold : Nat.ModEq (2 * oldCircle.length) (oldLift + oldIn) oldOut) :
    RankWinnerObservedTieFrameHypotheses m n s A falseCost trueCost bit
      a shifted positive negative Iu Iv Fu Fv u₀ v₀ c d ∧
      Nat.ModEq (2 * oldCircle.length) (Iu + Iv + 2 * origin) oldLift := by
  obtain ⟨M, lengths, cores, coreRoots, words, familyOcc, familyRoots,
    familyLeft, familyRight, sideOcc, sideRoots, signedOcc, signedRoots,
    signedLeft, signedRight, sideCores, sideCoreRoots, cost, interacts,
    allowedLeft, allowedRight, minimum, corners, choice, j, hRun, hx, hy, hbit,
    ha, hpositive, hnegative, removedLeft, removedRight, capLeft, capRight, middle,
    cycles, p, d₁, d₂, d₃, e, tail, hframe, hboundary, hkey⟩ := h.realizes
  refine ⟨⟨⟨M, lengths, cores, coreRoots, words, familyOcc, familyRoots,
    familyLeft, familyRight, sideOcc, sideRoots, signedOcc, signedRoots,
    signedLeft, signedRight, sideCores, sideCoreRoots, cost, interacts,
    allowedLeft, allowedRight, minimum, corners, choice, j, hRun, hx, hy, hbit,
    ha, hpositive, hnegative, removedLeft, removedRight, capLeft, capRight, middle,
    cycles, p, d₁, d₂, d₃, e, tail, hframe, hkey⟩⟩, ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hu, hv, _⟩ := hframe.geometry
  have hnew := boundary_lift_sum_modEq
    (familyRoots (corners j true) j ^ n).toWord.length cycles Iu Iv _ _
      removedLeft.length capLeft.length hu hv
  rw [← ha] at hnew
  have hlength : (a ^ n).toWord.length = oldCircle.length := by
    simpa only [List.length_rotate] using congrArg List.length h.circle
  rw [hlength] at hnew
  exact boundary_lift_direct_congruence _ oldLift (Iu + Iv) _ _ _ _ origin hold hnew hboundary

end BurnsideX.Proof
