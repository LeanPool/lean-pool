/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationSetup
public import LeanPool.BurnsideX.Proof.Semicanonical.HighTurnFamilyMasks
public import LeanPool.BurnsideX.Proof.Semicanonical.SignedDirectedMaskPath

/-! # Complete a bounded high-turn fork toward its small endpoint -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Two high chains from one mu-bounded source admit an actual directed
high connection from the first endpoint to the second when only the second
endpoint is kappa-small. The first endpoint and the original histories need
no auxiliary-band bound. -/
theorem high_turn_chain_of_two_high_chains_to_endpoint_of_budget (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A B C : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n (r - 1))
    (hsmallA : ¬HasLargeRankPower n r ((n : ℚ) - 122) A)
    (κ : ℚ) (hbudget : (139 : ℚ) + κ + 61 ≤ n)
    (hsmallC : ¬HasLargeRankPower n r κ C)
    (hAB : Relation.ReflTransGen (IsRankTurnAtLeast n r 139) A B)
    (hAC : Relation.ReflTransGen (IsRankTurnAtLeast n r 139) A C) :
    Relation.ReflTransGen (IsRankTurnAtLeast n r 139) B C := by
  obtain ⟨N, lengths, cores, coreRoots, words, familyOcc, familyRoots,
    familyLeft, familyRight, sideOcc, sideRoots, signedOcc, signedRoots,
    signedLeft, signedRight, sideCores, sideCoreRoots, _cost, hCert, hSigned, _hTables⟩ :=
    exists_rank_certification_setup m n hm hn hbound r hr hprev A hA hsmallA
  have hE : ∀ i j : Fin N,
      (i.val + 1 = j.val ∨ j.val + 1 = i.val) ↔ i ⋖ j ∨ j ⋖ i := by
    intro i j
    simp only [Fin.covBy_iff, Nat.covBy_iff_add_one_eq]
  obtain ⟨S, hB⟩ := rank_high_turn_chain_has_family_mask hCert hSigned hm hn hbound hr hprev hAB
  obtain ⟨T, hC⟩ := rank_high_turn_chain_has_family_mask hCert hSigned hm hn hbound hr hprev hAC
  have hT : ¬HasLargeRankPower n r κ (words T) := by
    simpa only [hC] using hsmallC
  rw [hB, hC]
  exact rank_signed_masks_high_chain_to_endpoint_of_budget hSigned
    ((Nat.le_add_right 30 461).trans hbound) hr hE κ 139 hbudget S T hT

/-- Compatibility at the rational short-side band. -/
theorem high_turn_chain_of_two_high_chains_to_small_endpoint (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hstrong : 493 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A B C : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n (r - 1))
    (hsmallA : ¬HasLargeRankPower n r ((n : ℚ) - 122) A)
    (hsmallC : ¬HasLargeRankPower n r ((n : ℚ) / 2 + 46) C)
    (hAB : Relation.ReflTransGen (IsRankTurnAtLeast n r 139) A B)
    (hAC : Relation.ReflTransGen (IsRankTurnAtLeast n r 139) A C) :
    Relation.ReflTransGen (IsRankTurnAtLeast n r 139) B C := by
  have hbound : 491 ≤ n := (Nat.le_add_right 491 2).trans hstrong
  exact high_turn_chain_of_two_high_chains_to_endpoint_of_budget m n hm hn hbound r hr hprev
    A B C hA hsmallA ((n : ℚ) / 2 + 46)
    (rational_half_directed_endpoint_budget ((Nat.le_succ 492).trans hstrong))
    hsmallC hAB hAC

/-- A selected natural-half endpoint uses the sharper interpolation budget. -/
theorem high_turn_chain_of_two_high_chains_to_integral_small_endpoint (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A B C : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n (r - 1))
    (hsmallA : ¬HasLargeRankPower n r ((n : ℚ) - 122) A)
    (hsmallC : ¬HasLargeRankPower n r (((n / 2 : ℕ) : ℚ) + 46) C)
    (hAB : Relation.ReflTransGen (IsRankTurnAtLeast n r 139) A B)
    (hAC : Relation.ReflTransGen (IsRankTurnAtLeast n r 139) A C) :
    Relation.ReflTransGen (IsRankTurnAtLeast n r 139) B C := by
  exact high_turn_chain_of_two_high_chains_to_endpoint_of_budget m n hm hn hbound r hr hprev
    A B C hA hsmallA (((n / 2 : ℕ) : ℚ) + 46)
    (natural_half_directed_endpoint_budget ((Nat.le_add_right 491 0).trans hbound))
    hsmallC hAB hAC

end BurnsideX.Proof
