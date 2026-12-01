/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.MarginalClosedPrefixMinima
public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerLocalTiedFrameBoundaryCongruence

/-! # Actual attained profiles across a deleted marginal neighbour -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

section ClosedPrefixPolicy

variable {m n r N M K : ℕ}
    {E : Fin N → Fin N → Prop} {F : Fin M → Fin M → Prop}
    {lengths : Fin N → ℕ} {otherLengths : Fin M → ℕ}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {otherWords : Finset (Fin M) → FreeGroup (Fin m)}
    {familyOcc signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {otherFamilyOcc otherSignedOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {otherFamilyRoots otherSignedRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m)}
    {signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {otherSignedLeft otherSignedRight : Finset (Fin M) → Fin M → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {otherSideCores : Fin M → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    {otherSideCoreRoots : Fin M → Bool → FreeGroup (Fin m)}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    {otherCost : Fin M → Bool → Bool → Bool → ℚ}
    (hSigned : RankCertificationSignedFamilyHypotheses m n r N E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
    (hOtherSigned : RankCertificationSignedFamilyHypotheses m n r M F otherLengths otherWords
      otherFamilyOcc otherFamilyRoots otherSignedOcc otherSignedRoots otherSignedLeft
          otherSignedRight
      otherSideCores otherSideCoreRoots)
    (hTables : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)
    (hOtherTables : RankCertificationMeasureTablesHypotheses m n M otherLengths otherSignedOcc
        otherCost)

include hSigned hOtherSigned hTables hOtherTables in
theorem rank_minimum_profiles_eq_before_marginal_deleted_terminal
    (sequence : ℕ → Bool) (interacts : Fin N → Fin N → Prop)
    (otherInteracts : Fin M → Fin M → Prop)
    (allowedLeft allowedRight : Fin N → Bool → Prop)
    (otherAllowedLeft otherAllowedRight : Fin M → Bool → Prop)
    (hPolicy : RankWinnerCertifiedPolicyHypotheses m n r N sequence lengths words signedOcc
        signedRoots
      signedLeft signedRight interacts allowedLeft allowedRight)
    (hOtherPolicy : RankWinnerCertifiedPolicyHypotheses m n r M sequence otherLengths otherWords
      otherSignedOcc otherSignedRoots otherSignedLeft otherSignedRight otherInteracts
      otherAllowedLeft otherAllowedRight)
    (hbound : 491 ≤ n) (hKN : K ≤ N) (hKM : K ≤ M) (hGhost : K < N)
    (hMarginal : ∃ l q, cost ⟨K, hGhost⟩ l false q < 78)
    (hRows : ∀ k : Fin K, k.val + 1 < K → ∀ l own q,
      otherCost (Fin.castLE hKM k) l own q = cost (Fin.castLE hKN k) l own q)
    (hFalseRows : ∀ k : Fin K, ∀ l own,
      otherCost (Fin.castLE hKM k) l own false = cost (Fin.castLE hKN k) l own false)
    (hLastFlat : ∀ k : Fin K, k.val + 1 = K → ∀ l own q,
      otherCost (Fin.castLE hKM k) l own q = otherCost (Fin.castLE hKM k) l own false)
    (hEdges : ∀ i k : Fin K, interacts (Fin.castLE hKN i) (Fin.castLE hKN k) ↔
      otherInteracts (Fin.castLE hKM i) (Fin.castLE hKM k))
    (hLeft : ∀ (j : Fin K) bit,
      allowedLeft (Fin.castLE hKN j) bit ↔ otherAllowedLeft (Fin.castLE hKM j) bit)
    (minimum : Fin N → Bool → Bool × Bool) (otherMinimum : Fin M → Bool → Bool × Bool)
    (hMin : ∀ (j : Fin N) (own : Bool) (p : Bool × Bool),
      allowedLeft j p.1 ∧ allowedRight j p.2 →
        cost j (minimum j own).1 own (minimum j own).2 ≤ cost j p.1 own p.2)
    (hOtherMin : ∀ (j : Fin M) (own : Bool) (p : Bool × Bool),
      otherAllowedLeft j p.1 ∧ otherAllowedRight j p.2 →
        otherCost j (otherMinimum j own).1 own (otherMinimum j own).2 ≤ otherCost j p.1 own p.2)
    (hAllowed : ∀ (j : Fin N) own,
      allowedLeft j (minimum j own).1 ∧ allowedRight j (minimum j own).2)
    (hOtherAllowed : ∀ (j : Fin M) own,
      otherAllowedLeft j (otherMinimum j own).1 ∧ otherAllowedRight j (otherMinimum j own).2)
    (j : Fin K) :
    (∀ own, cost (Fin.castLE hKN j) (minimum (Fin.castLE hKN j) own).1 own
        (minimum (Fin.castLE hKN j) own).2 =
      otherCost (Fin.castLE hKM j) (otherMinimum (Fin.castLE hKM j) own).1 own
        (otherMinimum (Fin.castLE hKM j) own).2) ∧
    ∀ own, otherCost (Fin.castLE hKM j) (otherMinimum (Fin.castLE hKM j) own).1 own false -
        otherCost (Fin.castLE hKM j) false own false =
      cost (Fin.castLE hKN j) (minimum (Fin.castLE hKN j) own).1 own false -
        cost (Fin.castLE hKN j) false own false := by
  by_cases hNext : j.val + 1 < K
  · have hRight := rank_right_policies_eq_before_marginal_deleted_terminal
      hSigned hOtherSigned hTables hOtherTables sequence interacts otherInteracts
      allowedLeft allowedRight otherAllowedLeft otherAllowedRight hPolicy hOtherPolicy
      hbound hKN hKM hGhost hMarginal hRows hFalseRows hLastFlat hEdges j hNext
    exact minimum_profiles_and_left_differences_eq_of_matching_rows
      (cost (Fin.castLE hKN j)) (otherCost (Fin.castLE hKM j))
      (allowedLeft (Fin.castLE hKN j)) (allowedRight (Fin.castLE hKN j))
      (otherAllowedLeft (Fin.castLE hKM j)) (otherAllowedRight (Fin.castLE hKM j))
      (minimum (Fin.castLE hKN j)) (otherMinimum (Fin.castLE hKM j))
      (hTables.rectangle _) (hOtherTables.rectangle _) (hMin _) (hOtherMin _) (hOtherAllowed _)
      (fun l own q => (hRows j hNext l own q).symm)
      (fun own => ⟨(hLeft j _).mp (hAllowed _ own).1, (hRight _).mp (hAllowed _ own).2⟩)
      (fun own => ⟨(hLeft j _).mpr (hOtherAllowed _ own).1, (hRight _).mpr (hOtherAllowed _ own).2⟩)
  · have hLast : j.val + 1 = K := by omega
    obtain ⟨l, q, hSmall⟩ := hMarginal
    have hCover : (Fin.castLE hKN j) ⋖ (⟨K, hGhost⟩ : Fin N) := by
      rw [Fin.covBy_iff, Nat.covBy_iff_add_one_eq]
      exact hLast
    exact minimum_profiles_and_left_differences_eq_of_forced_original_right
      (cost (Fin.castLE hKN j)) (otherCost (Fin.castLE hKM j))
      (allowedLeft (Fin.castLE hKN j)) (allowedRight (Fin.castLE hKN j))
      (otherAllowedLeft (Fin.castLE hKM j)) (otherAllowedRight (Fin.castLE hKM j))
      (minimum (Fin.castLE hKN j)) (otherMinimum (Fin.castLE hKM j))
      (hMin _) (hOtherMin _) (hAllowed _) (hOtherAllowed _) (hLeft j)
      (fun bit hAllowed => rank_winner_right_policy_false_of_marginal_neighbor
        hTables hPolicy hbound _ _ hCover l q hSmall bit hAllowed)
      (fun l own => (hFalseRows j l own).symm) (hLastFlat j hLast)

end ClosedPrefixPolicy

end BurnsideX.Proof
