/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationCoverage

/-! # High measured chains are actual masks of one coherent finite family

The source's stable-set induction is expressed using the already constructed
full signed cube and its proved 139-period coverage. No common intermediate
semicanonical band is assumed for the high chain.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

section

variable {m n r N : ℕ} {A : FreeGroup (Fin m)}
  {E : Fin N → Fin N → Prop} [DecidableRel E] {lengths : Fin N → ℕ}
  {cores : Fin N → List (Fin m × Bool)} {coreRoots : Fin N → FreeGroup (Fin m)}
  {words : Finset (Fin N) → FreeGroup (Fin m)}
  {familyOcc signedOcc : Finset (Fin N) → Fin N →
    List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
  {familyRoots signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
  {familyLeft familyRight signedLeft signedRight :
    Finset (Fin N) → Fin N → List (Fin m × Bool)}
  {sideOcc : Finset (Fin N) → Fin N →
    List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
  {sideRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
  {sideCores : Fin N → Bool → List (Fin m × Bool)}
  {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
  (hCert : RankCertificationFamilyHypotheses m n r N A E lengths cores coreRoots
    words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots)
  (hSigned : RankCertificationSignedFamilyHypotheses m n r N E lengths words familyOcc familyRoots
    signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)

variable (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)

include hCert hSigned hm hn hbound hr hprev

/-- A designated turn of at least 139 periods flips exactly one stored
signed label, with the SAME aligned root and actual literal occurrence. -/
theorem rank_high_turn_is_family_toggle (T : Finset (Fin N)) (B : FreeGroup (Fin m))
    (hturn : IsRankTurnAtLeast n r 139 (words T) B) :
    ∃ j : Fin N, B = words (if j ∈ T then T.erase j else insert j T) := by
  obtain ⟨_, L, u, R, c, J, hmax, hrel, hperiod, hmeasure, hB⟩ :=
    (isRankTurnAtLeast_iff n r 139 (words T) B).mp hturn
  have hlong : 139 * c.toWord.length ≤ u.length := by exact_mod_cast hmeasure
  obtain ⟨j, hocc, hroot⟩ := exists_rank_certification_label_of_large_output
    hCert hSigned hm hn hbound hr hprev T c hrel L u R J hmax hperiod hlong
  have hout := (hSigned.side T j).output
  rw [hocc, hroot] at hout
  exact ⟨j, hB.trans hout.symm⟩

/-- The actual induction converting a high chain into one finite-family
mask. The chain's intermediate words need no invented auxiliary band. -/
theorem rank_high_turn_chain_has_family_mask {B : FreeGroup (Fin m)}
    (hpath : Relation.ReflTransGen (IsRankTurnAtLeast n r 139) A B) :
    ∃ T : Finset (Fin N), B = words T := by
  induction hpath with
  | refl => exact ⟨∅, hCert.source.symm⟩
  | @tail B C _ hstep ih =>
    obtain ⟨T, hB⟩ := ih
    have hturn : IsRankTurnAtLeast n r 139 (words T) C := by
      simpa only [hB] using hstep
    obtain ⟨j, hC⟩ := rank_high_turn_is_family_toggle hCert hSigned hm hn hbound hr hprev T C hturn
    exact ⟨if j ∈ T then T.erase j else insert j T, hC⟩

end

end BurnsideX.Proof
