/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationMeasureInterface
public import LeanPool.BurnsideX.Proof.Semicanonical.MeasureTableMasks
public import LeanPool.BurnsideX.Proof.Turns.FamilySideBounds
public import Mathlib.Order.SuccPred.Nat
public import Mathlib.Logic.Function.Basic

/-! # Realizing certification bit histories as actual finite-family words -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Updating a single history bit is the actual turn of its prescribed
maximal occurrence in the corresponding whole word. The exact output
formula retains that same occurrence and its aligned period. -/
theorem rank_certification_choice_update_is_turn {m n r N : ℕ}
    {E : Fin N → Fin N → Prop} {lengths : Fin N → ℕ}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    (hSigned : RankCertificationSignedFamilyHypotheses m n r N E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
    (choice : ℕ → Bool) (i : Fin N) :
    let mask := Finset.univ.filter (fun k : Fin N => choice k.val = true)
    let nextMask := Finset.univ.filter (fun k : Fin N =>
      Function.update choice i.val (!(choice i.val)) k.val = true)
    IsRankTurn n r (words mask) (words nextMask) ∧
      words nextMask = rankCanonicalForm n (r - 1)
        (FreeGroup.mk (signedOcc mask i).1 * (signedRoots mask i ^ n)⁻¹ *
          FreeGroup.mk (signedOcc mask i).2.1 * FreeGroup.mk (signedOcc mask i).2.2) := by
  dsimp only
  rw [choice_mask_update_toggle choice i]
  exact ⟨(hSigned.side _ i).isRankTurn, (hSigned.side _ i).output⟩

end BurnsideX.Proof
