/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerRunInversion

/-! # The same actual finite winner run under inverse reversal

Assemble the existing comparison and physical-decision reflection proofs.
The original index set is retained via Fin.rev; no new family is chosen.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

theorem rank_winner_run_inv_of_previous (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ s - 1 → RankConstructionHypotheses m n i triangles)
    (A : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n (s - 1))
    (hsmall : ¬HasLargeRankPower n s ((n : ℚ) - 123) A) (N : ℕ)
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
  let inverseOcc := fun x : List (Fin m × Bool) × List (Fin m × Bool) ×
      List (Fin m × Bool) =>
    (FreeGroup.invRev x.2.2, FreeGroup.invRev x.2.1, FreeGroup.invRev x.1)
  let inverseRoot := fun (u : List (Fin m × Bool)) (a : FreeGroup (Fin m)) =>
    (FreeGroup.mk u)⁻¹ * a⁻¹ * FreeGroup.mk u
  let mirror := fun T : Finset (Fin N) => T.image Fin.rev
  let inverseChoice := fun k : ℕ => if k < N then choice (N - (k + 1)) else false
  RankWinnerRunHypotheses m n s N A⁻¹
    (fun j : Fin N => lengths j.rev)
    (fun j : Fin N => FreeGroup.invRev (cores j.rev))
    (fun j : Fin N => inverseRoot (cores j.rev) (coreRoots j.rev))
    (fun T : Finset (Fin N) => (words (mirror T))⁻¹)
    (fun (T : Finset (Fin N)) (j : Fin N) => inverseOcc (familyOcc (mirror T) j.rev))
    (fun (T : Finset (Fin N)) (j : Fin N) => inverseRoot (familyOcc (mirror T) j.rev).2.1
        (familyRoots (mirror T) j.rev))
    (fun (T : Finset (Fin N)) (j : Fin N) => FreeGroup.invRev (familyRight (mirror T) j.rev))
    (fun (T : Finset (Fin N)) (j : Fin N) => FreeGroup.invRev (familyLeft (mirror T) j.rev))
    (fun (T : Finset (Fin N)) (j : Fin N) => inverseOcc (sideOcc (mirror T) j.rev))
    (fun (T : Finset (Fin N)) (j : Fin N) => inverseRoot (sideOcc (mirror T) j.rev).2.1 (sideRoots
        (mirror T) j.rev))
    (fun (T : Finset (Fin N)) (j : Fin N) => inverseOcc (signedOcc (mirror T) j.rev))
    (fun (T : Finset (Fin N)) (j : Fin N) => inverseRoot (signedOcc (mirror T) j.rev).2.1
        (signedRoots (mirror T) j.rev))
    (fun (T : Finset (Fin N)) (j : Fin N) => FreeGroup.invRev (signedRight (mirror T) j.rev))
    (fun (T : Finset (Fin N)) (j : Fin N) => FreeGroup.invRev (signedLeft (mirror T) j.rev))
    (fun (j : Fin N) (b : Bool) => FreeGroup.invRev (sideCores j.rev b))
    (fun (j : Fin N) (b : Bool) => inverseRoot (sideCores j.rev b) (sideCoreRoots j.rev b))
    (fun (j : Fin N) (l own q : Bool) => cost j.rev q own l)
    (fun i j : Fin N => interacts i.rev j.rev)
    (fun (j : Fin N) (own : Bool) => allowedRight j.rev own)
    (fun (j : Fin N) (own : Bool) => allowedLeft j.rev own)
    (fun (j : Fin N) (own : Bool) => ((minimum j.rev own).2, (minimum j.rev own).1))
    (fun (j : Fin N) (own : Bool) => (corners j.rev own).image Fin.rev)
    inverseChoice := by
  classical
  dsimp only
  have hData := rank_winner_comparison_data_inv m n hm hn hbound s hs triangles hprev
    A hA hsmall N lengths cores coreRoots words familyOcc familyRoots familyLeft familyRight
        sideOcc sideRoots signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots
        cost interacts allowedLeft allowedRight minimum corners
        hRun.toRankWinnerComparisonDataHypotheses
  dsimp only at hData
  have hDecision := rank_winner_profile_decision_inv m n hm hn hbound s hs triangles hprev
    A hA hsmall N lengths cores coreRoots words familyOcc familyRoots familyLeft familyRight
        sideOcc sideRoots signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots
        cost interacts allowedLeft allowedRight minimum corners choice hRun
  dsimp only at hDecision
  exact RankWinnerRunHypotheses.mk hData hDecision

end BurnsideX.Proof
