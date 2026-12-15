/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.GeometryLeftPeriodicCanonicalEndMarkedRows
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationPrefixBoundaryRows
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationLocalizedPolicyChains
public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerLocalTiedFrameBoundaryCongruence

/-! # Actual admissible row words across a closed common prefix -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

section ClosedPrefixRows

variable {m n s N : ℕ} {A : FreeGroup (Fin m)}
    {lengths : Fin N → ℕ}
    {cores : Fin N → List (Fin m × Bool)} {coreRoots : Fin N → FreeGroup (Fin m)}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc sideOcc signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots sideRoots signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {familyLeft familyRight signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    {cost : Fin N → Bool → Bool → Bool → ℚ} {interacts : Fin N → Fin N → Prop}
    {allowedLeft allowedRight : Fin N → Bool → Prop}
    {minimum : Fin N → Bool → Bool × Bool} {corners : Fin N → Bool → Finset (Fin N)}
    (hData : RankWinnerComparisonDataHypotheses m n s N A lengths cores coreRoots words
      familyOcc familyRoots familyLeft familyRight sideOcc sideRoots signedOcc signedRoots
      signedLeft signedRight sideCores sideCoreRoots cost interacts allowedLeft allowedRight
          minimum corners)

include hData in
/-- Construct the certificate from the same actual target run and cube.
A missing boundary bit is normalized using its proved flat literal axis. -/
theorem rank_winner_observed_marked_rows_and_minima_of_matching_closed_prefix
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hs : 0 < s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    {M : ℕ} {B : FreeGroup (Fin m)}
    {otherLengths : Fin M → ℕ}
    {otherCores : Fin M → List (Fin m × Bool)} {otherCoreRoots : Fin M → FreeGroup (Fin m)}
    {otherWords : Finset (Fin M) → FreeGroup (Fin m)}
    {otherOcc otherSideOcc otherSignedOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {otherRoots otherSideRoots otherSignedRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m)}
    {otherLeft otherRight otherSignedLeft otherSignedRight : Finset (Fin M) → Fin M → List
        (Fin m × Bool)}
    {otherSideCores : Fin M → Bool → List (Fin m × Bool)}
    {otherSideCoreRoots : Fin M → Bool → FreeGroup (Fin m)}
    {otherCost : Fin M → Bool → Bool → Bool → ℚ} {otherInteracts : Fin M → Fin M → Prop}
    {otherAllowedLeft otherAllowedRight : Fin M → Bool → Prop}
    {otherMinimum : Fin M → Bool → Bool × Bool} {otherCorners : Fin M → Bool → Finset (Fin M)}
    (otherChoice : ℕ → Bool)
    (hOtherRun : RankWinnerRunHypotheses m n s M B otherLengths otherCores otherCoreRoots otherWords
      otherOcc otherRoots otherLeft otherRight otherSideOcc otherSideRoots otherSignedOcc
          otherSignedRoots
      otherSignedLeft otherSignedRight otherSideCores otherSideCoreRoots otherCost otherInteracts
          otherAllowedLeft otherAllowedRight otherMinimum otherCorners otherChoice)
    {K : ℕ} (hKN : K ≤ N) (hKM : K ≤ M)
    (hCube : ∀ T : Finset (Fin K), ∀ i : Fin K,
      (signedOcc (T.image (Fin.castLE hKN)) (Fin.castLE hKN i)).2.1 =
        (otherSignedOcc (T.image (Fin.castLE hKM)) (Fin.castLE hKM i)).2.1 ∧
      signedRoots (T.image (Fin.castLE hKN)) (Fin.castLE hKN i) =
        otherSignedRoots (T.image (Fin.castLE hKM)) (Fin.castLE hKM i))
    (j : Fin K)
    (hClosedOld : ∀ i k : Fin N, i ⋖ k → i.val < K → K ≤ k.val → ¬interacts i k)
    (hClosedNew : ∀ i k : Fin M, i ⋖ k → i.val < K → K ≤ k.val → ¬otherInteracts i k) :
    (RankWinnerObservedMarkedRowsHypotheses m n s B (lengths (Fin.castLE hKN j))
      (fun own p => (signedOcc (if own then insert (Fin.castLE hKN j)
        (Finset.univ.filter (fun i : Fin N =>
          (i ⋖ Fin.castLE hKN j ∧ p.1 = true) ∨ (Fin.castLE hKN j ⋖ i ∧ p.2 = true)))
        else Finset.univ.filter (fun i : Fin N =>
          (i ⋖ Fin.castLE hKN j ∧ p.1 = true) ∨ (Fin.castLE hKN j ⋖ i ∧ p.2 = true)))
        (Fin.castLE hKN j)).2.1)
      (fun p => allowedLeft (Fin.castLE hKN j) p.1 ∧ allowedRight (Fin.castLE hKN j) p.2)) ∧
    (∀ own, cost (Fin.castLE hKN j) (minimum (Fin.castLE hKN j) own).1 own
      (minimum (Fin.castLE hKN j) own).2 =
        otherCost (Fin.castLE hKM j) (otherMinimum (Fin.castLE hKM j) own).1 own
          (otherMinimum (Fin.castLE hKM j) own).2) ∧
    ∀ own, otherCost (Fin.castLE hKM j) (otherMinimum (Fin.castLE hKM j) own).1 own false -
        otherCost (Fin.castLE hKM j) false own false =
      cost (Fin.castLE hKN j) (minimum (Fin.castLE hKN j) own).1 own false -
        cost (Fin.castLE hKN j) false own false := by
  classical
  let f : Fin K → Fin N := Fin.castLE hKN
  let g : Fin K → Fin M := Fin.castLE hKM
  let oldRow := fun (k : Fin K) (own : Bool) (p : Bool × Bool) =>
    (signedOcc (if own then insert (f k) (Finset.univ.filter (fun i : Fin N =>
        (i ⋖ f k ∧ p.1 = true) ∨ (f k ⋖ i ∧ p.2 = true)))
      else Finset.univ.filter (fun i : Fin N =>
        (i ⋖ f k ∧ p.1 = true) ∨ (f k ⋖ i ∧ p.2 = true))) (f k)).2.1
  let newRow := fun (k : Fin K) (own : Bool) (p : Bool × Bool) =>
    (otherSignedOcc (if own then insert (g k) (Finset.univ.filter (fun i : Fin M =>
        (i ⋖ g k ∧ p.1 = true) ∨ (g k ⋖ i ∧ p.2 = true)))
      else Finset.univ.filter (fun i : Fin M =>
        (i ⋖ g k ∧ p.1 = true) ∨ (g k ⋖ i ∧ p.2 = true))) (g k)).2.1
  have hOtherData := hOtherRun.toRankWinnerComparisonDataHypotheses
  have hBase (k : Fin K) := rank_neighbor_rows_eq_of_signed_prefix_cube_with_original_right_bit
    hData.signed hOtherData.signed hData.tables hOtherData.tables hKN hKM hCube k
  have hFlatOld (k : Fin K) (hLast : k.val + 1 = K) (l own q : Bool) :
      cost (f k) l own q = cost (f k) l own false := by
    apply (rank_winner_certified_irrelevant_rows hData.signed hData.tables hData.policy).2 (f k)
    intro next hNext
    have hStep := Nat.covBy_iff_add_one_eq.mp (Fin.covBy_iff.mp hNext)
    change k.val + 1 = next.val at hStep
    exact hClosedOld (f k) next hNext k.isLt (by omega)
  have hFlatNew (k : Fin K) (hLast : k.val + 1 = K) (l own q : Bool) :
      otherCost (g k) l own q = otherCost (g k) l own false := by
    apply (rank_winner_certified_irrelevant_rows hOtherData.signed hOtherData.tables
        hOtherData.policy).2 (g k)
    intro next hNext
    have hStep := Nat.covBy_iff_add_one_eq.mp (Fin.covBy_iff.mp hNext)
    change k.val + 1 = next.val at hStep
    exact hClosedNew (g k) next hNext k.isLt (by omega)
  have hOldFlatWords (k : Fin K) (hLast : k.val + 1 = K) (own : Bool) (p : Bool × Bool) :
      oldRow k own p = oldRow k own (p.1, false) :=
    rank_signed_right_rows_eq_of_flat_measures hData.signed hData.tables (by omega) hs
      (f k) (hFlatOld k hLast) p.1 own p.2
  have hNewFlatWords (k : Fin K) (hLast : k.val + 1 = K) (own : Bool) (p : Bool × Bool) :
      newRow k own p = newRow k own (p.1, false) :=
    rank_signed_right_rows_eq_of_flat_measures hOtherData.signed hOtherData.tables (by omega) hs
      (g k) (hFlatNew k hLast) p.1 own p.2
  have hWordRows (k : Fin K) (own : Bool) (p : Bool × Bool) : oldRow k own p = newRow k own p := by
    by_cases hNext : k.val + 1 < K
    · exact ((rank_neighbor_rows_eq_of_signed_prefix_cube hData.signed hOtherData.signed
        hData.tables hOtherData.tables hKN hKM hCube k hNext).2 own p).1
    · have hLast : k.val + 1 = K := by have := k.isLt; omega
      exact (hOldFlatWords k hLast own p).trans
        (((hBase k).2 own p.1).1.trans (hNewFlatWords k hLast own p).symm)
  have hRowCosts (k : Fin K) (l own q : Bool) : otherCost (g k) l own q = cost (f k) l own q := by
    have hOld := rank_certification_measure_at_neighbor_mask hData.tables (f k) own (l, q)
    have hNew := rank_certification_measure_at_neighbor_mask hOtherData.tables (g k) own (l, q)
    change ((oldRow k own (l, q)).length : ℚ) / (lengths (f k) : ℚ) = cost (f k) l own q at hOld
    change ((newRow k own (l, q)).length : ℚ) / (otherLengths (g k) : ℚ) = otherCost (g k) l own q
        at hNew
    rw [← hNew, ← hOld, hWordRows k own (l, q), (hBase k).1]
  have hEdges := rank_interactions_eq_of_signed_prefix_cube hData.signed hOtherData.signed
    rankCertificationSequence interacts otherInteracts allowedLeft allowedRight otherAllowedLeft
        otherAllowedRight
    hData.policy hOtherData.policy hKN hKM (fun T k => (hCube T k).1)
  have hLeft (k : Fin K) (bit : Bool) : allowedLeft (f k) bit ↔ otherAllowedLeft (g k) bit := by
    constructor
    · exact rank_left_allowed_of_matching_complete_prefix_at_any_label hOtherData.signed
        hData.tables hOtherData.tables
        hm hn hbound hs hprev hOtherData.family rankCertificationSequence
        interacts otherInteracts allowedLeft allowedRight otherAllowedLeft otherAllowedRight
        hData.policy hOtherData.policy hKN hKM (fun k _ => hRowCosts k) hEdges k bit
    · exact rank_left_allowed_of_matching_complete_prefix_at_any_label hData.signed
        hOtherData.tables hData.tables
        hm hn hbound hs hprev hData.family rankCertificationSequence
        otherInteracts interacts otherAllowedLeft otherAllowedRight allowedLeft allowedRight
        hOtherData.policy hData.policy hKM hKN (fun k _ l own q => (hRowCosts k l own q).symm)
        (fun i k => (hEdges i k).symm) k bit
  have hRight (hNext : j.val + 1 < K) (bit : Bool) : allowedRight (f j) bit ↔ otherAllowedRight
      (g j) bit := by
    constructor
    · exact rank_right_allowed_of_matching_prefix_with_closed_boundary hOtherData.signed
        hData.tables hOtherData.tables
        rankCertificationSequence interacts otherInteracts allowedLeft allowedRight
            otherAllowedLeft otherAllowedRight
        hData.policy hOtherData.policy hKN hKM hRowCosts hEdges j hNext bit hClosedOld
    · exact rank_right_allowed_of_matching_prefix_with_closed_boundary hData.signed
        hOtherData.tables hData.tables
        rankCertificationSequence otherInteracts interacts otherAllowedLeft otherAllowedRight
            allowedLeft allowedRight
        hOtherData.policy hData.policy hKM hKN (fun k l own q => (hRowCosts k l own q).symm)
        (fun i k => (hEdges i k).symm) j hNext bit hClosedNew
  have hOldFalse (hLast : j.val + 1 = K) : allowedRight (f j) false := by
    apply (hData.policy.right (f j) false).mpr
    refine Or.inr (Or.inl ⟨rfl, ?_⟩)
    intro next hNext
    have hStep := Nat.covBy_iff_add_one_eq.mp (Fin.covBy_iff.mp hNext)
    change j.val + 1 = next.val at hStep
    exact hClosedOld (f j) next hNext j.isLt (by omega)
  have hNewFalse (hLast : j.val + 1 = K) : otherAllowedRight (g j) false := by
    apply (hOtherData.policy.right (g j) false).mpr
    refine Or.inr (Or.inl ⟨rfl, ?_⟩)
    intro next hNext
    have hStep := Nat.covBy_iff_add_one_eq.mp (Fin.covBy_iff.mp hNext)
    change j.val + 1 = next.val at hStep
    exact hClosedNew (g j) next hNext j.isLt (by omega)
  have hMinimumData :
      (∀ own, cost (f j) (minimum (f j) own).1 own (minimum (f j) own).2 =
        otherCost (g j) (otherMinimum (g j) own).1 own (otherMinimum (g j) own).2) ∧
      ∀ own, otherCost (g j) (otherMinimum (g j) own).1 own false - otherCost (g j) false own
          false =
        cost (f j) (minimum (f j) own).1 own false - cost (f j) false own false := by
    by_cases hNext : j.val + 1 < K
    · exact minimum_profiles_and_left_differences_eq_of_matching_rows
        (cost (f j)) (otherCost (g j))
        (allowedLeft (f j)) (allowedRight (f j)) (otherAllowedLeft (g j)) (otherAllowedRight (g j))
        (minimum (f j)) (otherMinimum (g j))
        (hData.tables.rectangle (f j)) (hOtherData.tables.rectangle (g j))
        (hData.minimum_le (f j)) (hOtherData.minimum_le (g j))
        (hOtherData.minimum_allowed (g j))
        (fun l own q => (hRowCosts j l own q).symm)
        (fun own => ⟨(hLeft j _).mp (hData.minimum_allowed (f j) own).1,
          (hRight hNext _).mp (hData.minimum_allowed (f j) own).2⟩)
        (fun own => ⟨(hLeft j _).mpr (hOtherData.minimum_allowed (g j) own).1,
          (hRight hNext _).mpr (hOtherData.minimum_allowed (g j) own).2⟩)
    · have hLast : j.val + 1 = K := by have := j.isLt; omega
      exact minimum_profiles_and_left_differences_eq_of_flat_right_rows
        (cost (f j)) (otherCost (g j))
        (allowedLeft (f j)) (allowedRight (f j)) (otherAllowedLeft (g j)) (otherAllowedRight (g j))
        (minimum (f j)) (otherMinimum (g j))
        (hData.minimum_le (f j)) (hOtherData.minimum_le (g j))
        (fun own => (hData.minimum_allowed (f j) own).1)
        (fun own => (hOtherData.minimum_allowed (g j) own).1) (hLeft j)
        (hOldFalse hLast) (hNewFalse hLast)
        (fun l own => (hRowCosts j l own false).symm) (hFlatOld j hLast) (hFlatNew j hLast)
  refine ⟨?_, hMinimumData⟩
  refine ⟨⟨M, otherLengths, otherCores, otherCoreRoots, otherWords, otherOcc, otherRoots,
    otherLeft, otherRight, otherSideOcc, otherSideRoots, otherSignedOcc, otherSignedRoots,
    otherSignedLeft, otherSignedRight, otherSideCores, otherSideCoreRoots, otherCost,
    otherInteracts, otherAllowedLeft, otherAllowedRight, otherMinimum, otherCorners, otherChoice,
    g j, hOtherRun, (hBase j).1, ?_⟩⟩
  intro own
  by_cases hNext : j.val + 1 < K
  · constructor
    · intro p hp
      exact ⟨p, (hLeft j p.1).mp hp.1, (hRight hNext p.2).mp hp.2, (hWordRows j own p).symm⟩
    · intro p hp
      exact ⟨p, ⟨(hLeft j p.1).mpr hp.1, (hRight hNext p.2).mpr hp.2⟩, hWordRows j own p⟩
  · have hLast : j.val + 1 = K := by have := j.isLt; omega
    constructor
    · intro p hp
      refine ⟨(p.1, false), (hLeft j p.1).mp hp.1, hNewFalse hLast, ?_⟩
      exact (hWordRows j own (p.1, false)).symm.trans (hOldFlatWords j hLast own p).symm
    · intro p hp
      refine ⟨(p.1, false), ⟨(hLeft j p.1).mpr hp.1, hOldFalse hLast⟩, ?_⟩
      exact (hWordRows j own (p.1, false)).trans (hNewFlatWords j hLast own p).symm

end ClosedPrefixRows

end BurnsideX.Proof
