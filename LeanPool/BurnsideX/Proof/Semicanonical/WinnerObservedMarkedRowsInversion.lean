/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerObservedMarkedRows
public import LeanPool.BurnsideX.Proof.Semicanonical.CanonicalSourceBounds
public import LeanPool.BurnsideX.ART.Word.FiniteNeighborMasks

/-! # Reflection of an actual canonical-end marked-row certificate -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Reflect the realizing run using the already proved comparison and
decision reflection laws. The same physical rows are inverted and the two
neighbor bits are swapped; no new end run is chosen. -/
theorem RankWinnerObservedMarkedRowsHypotheses.inv
    {m n s : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hs : 2 ≤ s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankConstructionHypotheses m n i triangles)
    {A : FreeGroup (Fin m)} (hA : A ∈ canonicalWords n s)
    {period : ℕ} {rowWord : Bool → Bool × Bool → List (Fin m × Bool)}
    {allowed : Bool × Bool → Prop}
    (h : RankWinnerObservedMarkedRowsHypotheses m n s A period rowWord allowed) :
    RankWinnerObservedMarkedRowsHypotheses m n s A⁻¹ period
      (fun own p => FreeGroup.invRev (rowWord own (p.2, p.1)))
      (fun p => allowed (p.2, p.1)) := by
  classical
  obtain ⟨hOld, hsmall⟩ := canonical_source_in_winner_run_domain m n hm hn hbound s hs triangles
      hprev A hA
  obtain ⟨N, lengths, cores, coreRoots, words, familyOcc, familyRoots,
    familyLeft, familyRight, sideOcc, sideRoots, signedOcc, signedRoots,
    signedLeft, signedRight, sideCores, sideCoreRoots, cost, interacts,
    allowedLeft, allowedRight, minimum, corners, choice, j, hRun, hperiod, hwords⟩ := h.realizes
  let inverseOcc := fun x : List (Fin m × Bool) × List (Fin m × Bool) ×
      List (Fin m × Bool) =>
    (FreeGroup.invRev x.2.2, FreeGroup.invRev x.2.1, FreeGroup.invRev x.1)
  let inverseRoot := fun (u : List (Fin m × Bool)) (a : FreeGroup (Fin m)) =>
    (FreeGroup.mk u)⁻¹ * a⁻¹ * FreeGroup.mk u
  let mirror := fun T : Finset (Fin N) => T.image Fin.rev
  let inverseChoice := fun k : ℕ => if k < N then choice (N - (k + 1)) else false
  have hData := rank_winner_comparison_data_inv m n hm hn hbound s hs triangles hprev
    A hOld hsmall N lengths cores coreRoots words familyOcc familyRoots familyLeft familyRight
        sideOcc sideRoots signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots
        cost interacts allowedLeft allowedRight minimum corners
        hRun.toRankWinnerComparisonDataHypotheses
  dsimp only at hData
  have hDecision := rank_winner_profile_decision_inv m n hm hn hbound s hs triangles hprev
    A hOld hsmall N lengths cores coreRoots words familyOcc familyRoots familyLeft familyRight
        sideOcc sideRoots signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots
        cost interacts allowedLeft allowedRight minimum corners choice hRun
  dsimp only at hDecision
  have hRunInv : RankWinnerRunHypotheses m n s N A⁻¹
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
    inverseChoice :=
    { toRankWinnerComparisonDataHypotheses := hData
      toRankWinnerProfileDecisionHypotheses := hDecision }
  let mask := fun (i : Fin N) (p : Bool × Bool) => Finset.univ.filter (fun k : Fin N =>
    (k ⋖ i ∧ p.1 = true) ∨ (i ⋖ k ∧ p.2 = true))
  have hFullMask (own : Bool) (p : Bool × Bool) :
      mirror (if own then insert j.rev (mask j.rev p) else mask j.rev p) =
        if own then insert j (mask j (p.2, p.1)) else mask j (p.2, p.1) := by
    exact neighbor_full_mask_image_rev j own p
  have hRow (own : Bool) (p : Bool × Bool) :
      (inverseOcc (signedOcc (mirror (if own then insert j.rev (mask j.rev p) else mask j.rev p))
        j.rev.rev)).2.1 =
      FreeGroup.invRev ((signedOcc (if own then insert j (mask j (p.2, p.1))
        else mask j (p.2, p.1)) j).2.1) := by
    rw [hFullMask, Fin.rev_rev]
  refine ⟨⟨N,
    (fun j : Fin N => lengths j.rev),
    (fun j : Fin N => FreeGroup.invRev (cores j.rev)),
    (fun j : Fin N => inverseRoot (cores j.rev) (coreRoots j.rev)),
    (fun T : Finset (Fin N) => (words (mirror T))⁻¹),
    (fun (T : Finset (Fin N)) (j : Fin N) => inverseOcc (familyOcc (mirror T) j.rev)),
    (fun (T : Finset (Fin N)) (j : Fin N) => inverseRoot (familyOcc (mirror T) j.rev).2.1
        (familyRoots (mirror T) j.rev)),
    (fun (T : Finset (Fin N)) (j : Fin N) => FreeGroup.invRev (familyRight (mirror T) j.rev)),
    (fun (T : Finset (Fin N)) (j : Fin N) => FreeGroup.invRev (familyLeft (mirror T) j.rev)),
    (fun (T : Finset (Fin N)) (j : Fin N) => inverseOcc (sideOcc (mirror T) j.rev)),
    (fun (T : Finset (Fin N)) (j : Fin N) => inverseRoot (sideOcc (mirror T) j.rev).2.1 (sideRoots
        (mirror T) j.rev)),
    (fun (T : Finset (Fin N)) (j : Fin N) => inverseOcc (signedOcc (mirror T) j.rev)),
    (fun (T : Finset (Fin N)) (j : Fin N) => inverseRoot (signedOcc (mirror T) j.rev).2.1
        (signedRoots (mirror T) j.rev)),
    (fun (T : Finset (Fin N)) (j : Fin N) => FreeGroup.invRev (signedRight (mirror T) j.rev)),
    (fun (T : Finset (Fin N)) (j : Fin N) => FreeGroup.invRev (signedLeft (mirror T) j.rev)),
    (fun (j : Fin N) (b : Bool) => FreeGroup.invRev (sideCores j.rev b)),
    (fun (j : Fin N) (b : Bool) => inverseRoot (sideCores j.rev b) (sideCoreRoots j.rev b)),
    (fun (j : Fin N) (l own q : Bool) => cost j.rev q own l),
    (fun i j : Fin N => interacts i.rev j.rev),
    (fun (j : Fin N) (own : Bool) => allowedRight j.rev own),
    (fun (j : Fin N) (own : Bool) => allowedLeft j.rev own),
    (fun (j : Fin N) (own : Bool) => ((minimum j.rev own).2, (minimum j.rev own).1)),
    (fun (j : Fin N) (own : Bool) => (corners j.rev own).image Fin.rev),
    inverseChoice, j.rev, hRunInv, ?_, ?_⟩⟩
  · simpa only [Fin.rev_rev] using hperiod
  · intro own
    constructor
    · intro p hp
      obtain ⟨q, hqL, hqR, hword⟩ := (hwords own).1 (p.2, p.1) hp
      refine ⟨(q.2, q.1), ?_, ?_, ?_⟩
      · simpa only [Fin.rev_rev] using hqR
      · simpa only [Fin.rev_rev] using hqL
      change (inverseOcc (signedOcc (mirror (if own then insert j.rev (mask j.rev (q.2, q.1))
        else mask j.rev (q.2, q.1))) j.rev.rev)).2.1 = _
      rw [hRow]
      exact congrArg FreeGroup.invRev hword
    · intro q hq
      obtain ⟨p, hp, hword⟩ := (hwords own).2 (q.2, q.1)
        ⟨by simpa only [Fin.rev_rev] using hq.2, by simpa only [Fin.rev_rev] using hq.1⟩
      refine ⟨(p.2, p.1), hp, ?_⟩
      change FreeGroup.invRev (rowWord own p) =
        (inverseOcc (signedOcc (mirror (if own then insert j.rev (mask j.rev q)
          else mask j.rev q)) j.rev.rev)).2.1
      rw [hRow]
      exact congrArg FreeGroup.invRev hword

end BurnsideX.Proof
