/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationSetup
public import LeanPool.BurnsideX.Proof.Semicanonical.HighTurnFamilyMasks
public import LeanPool.BurnsideX.Proof.Semicanonical.SignedMaskBoundedChain
public import LeanPool.BurnsideX.Proof.Semicanonical.AuxiliaryBandArithmetic

/-! # A bounded connection between two high-turn endpoints

This is the supplied stable-family argument for the paper's lemma
`two_sequences_to_consecutive_turns`. The original high paths have no
assumed common intermediate band. The new ordered mask path has a proved one.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Two kappa-small endpoints reached by high measured chains from the SAME
mu-small canonical source are related by actual bounded measured turns. -/
theorem semicanonical_equivalent_of_two_high_turn_chains (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A B C : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n (r - 1))
    (hsmallA : ¬HasLargeRankPower n r ((n : ℚ) - 122) A)
    (hsmallB : ¬HasLargeRankPower n r ((n : ℚ) / 2 + 46) B)
    (hsmallC : ¬HasLargeRankPower n r ((n : ℚ) / 2 + 46) C)
    (hAB : Relation.ReflTransGen (IsRankTurnAtLeast n r 139) A B)
    (hAC : Relation.ReflTransGen (IsRankTurnAtLeast n r 139) A C) :
    IsSemicanonicalTurnEquivalent n r B C := by
  obtain ⟨N, lengths, cores, coreRoots, words, familyOcc, familyRoots,
    familyLeft, familyRight, sideOcc, sideRoots, signedOcc, signedRoots,
    signedLeft, signedRight, sideCores, sideCoreRoots, cost, hCert, hSigned, _⟩ :=
    exists_rank_certification_setup m n hm hn hbound r hr hprev A hA
      hsmallA
  have hE : ∀ i j : Fin N,
      (i.val + 1 = j.val ∨ j.val + 1 = i.val) ↔ i ⋖ j ∨ j ⋖ i := by
    intro i j
    simp only [Fin.covBy_iff, Nat.covBy_iff_add_one_eq]
  obtain ⟨S, hBword⟩ := rank_high_turn_chain_has_family_mask hCert hSigned hm hn hbound hr hprev hAB
  obtain ⟨T, hCword⟩ := rank_high_turn_chain_has_family_mask hCert hSigned hm hn hbound hr hprev hAC
  have hSB : ¬HasLargeRankPower n r ((n : ℚ) / 2 + 46) (words S) := by
    simpa only [hBword] using hsmallB
  have hTC : ¬HasLargeRankPower n r ((n : ℚ) / 2 + 46) (words T) := by
    simpa only [hCword] using hsmallC
  rw [hBword, hCword]
  exact rank_signed_masks_equivalent_of_kappa_bounds hCert hSigned hm hn hbound hr hprev hE S T
      hSB hTC

/-- Two small endpoints that reach a common high-turn target are compared
through bounded mask paths. Only the bounded equivalence path is reversed;
the two supplied high-turn histories retain their forward orientation. -/
theorem semicanonical_equivalent_of_small_endpoints_with_common_high_target (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (D E H : FreeGroup (Fin m))
    (hD : D ∈ canonicalWords n (r - 1)) (hE : E ∈ canonicalWords n (r - 1))
    (hsmallD : ¬HasLargeRankPower n r ((n : ℚ) / 2 + 46) D)
    (hsmallE : ¬HasLargeRankPower n r ((n : ℚ) / 2 + 46) E)
    (hsmallH : ¬HasLargeRankPower n r ((n : ℚ) / 2 + 46) H)
    (hDH : Relation.ReflTransGen (IsRankTurnAtLeast n r 139) D H)
    (hEH : Relation.ReflTransGen (IsRankTurnAtLeast n r 139) E H) :
    IsSemicanonicalTurnEquivalent n r D E := by
  have hband : (n : ℚ) / 2 + 46 ≤ (n : ℚ) - 122 :=
    auxiliary_half_add_le_sub (a := 46) (b := 122)
      ((Nat.le_add_right 336 155).trans hbound)
  have hSourceD : ¬HasLargeRankPower n r ((n : ℚ) - 122) D :=
    fun hlarge => hsmallD (hlarge.mono_threshold hband)
  have hSourceE : ¬HasLargeRankPower n r ((n : ℚ) - 122) E :=
    fun hlarge => hsmallE (hlarge.mono_threshold hband)
  have hDEquivH := semicanonical_equivalent_of_two_high_turn_chains
    m n hm hn hbound r hr hprev D D H hD hSourceD hsmallD hsmallH .refl hDH
  have hEEquivH := semicanonical_equivalent_of_two_high_turn_chains
    m n hm hn hbound r hr hprev E E H hE hSourceE hsmallE hsmallH .refl hEH
  exact hDEquivH.trans (hEEquivH.symm m n hm hn hbound r hr hprev)

end BurnsideX.Proof
