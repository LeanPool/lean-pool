/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.ComplementProfiles
public import LeanPool.BurnsideX.Proof.Turns.PassiveInverseRecovery

/-! # Exact inverse recovery throughout a complementary observer profile -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The actual initial inverse side continues to recover the corresponding
word at every corner. Only the constructed observer invariants and face
contracts are used; no inverse formula is assumed away from the initial
corner. -/
theorem rank_certification_complement_profile_recovers (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ k, k ≤ r - 1 → RankCoreHypotheses m n k triangles)
    {N : ℕ} {A : FreeGroup (Fin m)} {E : Fin N → Fin N → Prop} [DecidableRel E]
    {lengths : Fin N → ℕ} {cores : Fin N → List (Fin m × Bool)}
    {coreRoots : Fin N → FreeGroup (Fin m)}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {familyLeft familyRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {sideRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    (hCert : RankCertificationFamilyHypotheses m n r N A E lengths cores coreRoots
      words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots) (j : Fin N)
    (core : List (Fin m × Bool)) (coreRoot : FreeGroup (Fin m))
    (observerOcc : Finset (Fin N) → List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (observerRoots : Finset (Fin N) → FreeGroup (Fin m))
    (observerLeft observerRight : Finset (Fin N) → List (Fin m × Bool))
    (hinitial : A = rankCanonicalForm n (r - 1)
      (FreeGroup.mk (observerOcc ∅).1 * (observerRoots ∅ ^ n)⁻¹ *
        FreeGroup.mk (observerOcc ∅).2.1 * FreeGroup.mk (observerOcc ∅).2.2))
    (hobserver : ∀ T ⊆ Finset.univ.erase j, RankTurnObserverHypotheses m n r E
      (Finset.univ \ insert j T) (lengths j) core coreRoot
      (words (insert j T)) (familyOcc (insert j T)) j
      (observerOcc T) (observerRoots T) (observerLeft T) (observerRight T))
    (htransport : ∀ T ⊆ Finset.univ.erase j, ∀ i ∈ (Finset.univ.erase j) \ T,
      RankTurnOccurrenceTransportHypotheses m n r E i j (lengths j)
        (words (insert j (insert i T))) (observerOcc T) (observerRoots T)
        core (observerLeft T) (observerRight T)
        (observerOcc (insert i T)) (observerRoots (insert i T))
        (observerLeft (insert i T)) (observerRight (insert i T))) :
    ∀ T ⊆ Finset.univ.erase j,
      words T = rankCanonicalForm n (r - 1)
        (FreeGroup.mk (observerOcc T).1 * (observerRoots T ^ n)⁻¹ *
          FreeGroup.mk (observerOcc T).2.1 * FreeGroup.mk (observerOcc T).2.2) ∧
      IsRankTurn n r (words (insert j T)) (words T) := by
  classical
  have hrecovery : ∀ T ⊆ Finset.univ.erase j,
      words T = rankCanonicalForm n (r - 1)
        (FreeGroup.mk (observerOcc T).1 * (observerRoots T ^ n)⁻¹ *
          FreeGroup.mk (observerOcc T).2.1 * FreeGroup.mk (observerOcc T).2.2) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      exact hCert.source.trans hinitial
    | @insert i T hinot ih =>
      intro hsub
      have hT : T ⊆ Finset.univ.erase j := fun k hk =>
        hsub (Finset.mem_insert.mpr (Or.inr hk))
      have hiErase : i ∈ Finset.univ.erase j := hsub (Finset.mem_insert_self i T)
      have hne : j ≠ i := (Finset.ne_of_mem_erase hiErase).symm
      have hi : i ∈ Finset.univ \ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hinot⟩
      have hj : j ∈ Finset.univ \ T := Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ j, fun hjT => Finset.notMem_erase j Finset.univ (hT hjT)⟩
      have hiAfter : i ∈ (Finset.univ \ T).erase j := Finset.mem_erase.mpr ⟨hne.symm, hi⟩
      have hiAfter' : i ∈ Finset.univ \ insert j T := by
        simpa only [Finset.sdiff_insert] using hiAfter
      have hiProfile : i ∈ (Finset.univ.erase j) \ T :=
        Finset.mem_sdiff.mpr ⟨hiErase, hinot⟩
      have hO := hobserver T hT
      have htarget := (hCert.face T j hj).2.2 i hiAfter
      have hC := (hCert.face (insert j T) i hiAfter').2.1
      have hD := (hCert.face T i hi).2.1
      have hstep := passive_inverse_recovery_after_turn m n hm hn hbound r hr hprev
        (hCert.stage T) i j hi hne
        (words (insert j T)) (words (insert j (insert i T))) (words (insert i T))
        (familyOcc (insert j T) i) (familyRoots (insert j T) i)
        (familyLeft (insert j T) i) (familyRight (insert j T) i) htarget
        (observerOcc T) (observerRoots T) core (observerLeft T) (observerRight T) (lengths j)
        hO.maximal hO.relator hO.fractional hO.period_length hO.core_decomposition hO.core_long
        (observerOcc (insert i T)) (observerRoots (insert i T))
        (observerLeft (insert i T)) (observerRight (insert i T))
        (htransport T hT i hiProfile) (ih hT)
        (by simpa only [Finset.insert_comm] using hC) hD
      exact hstep.1
  intro T hT
  have hrec := hrecovery T hT
  have hO := hobserver T hT
  obtain ⟨K, hperiod⟩ := hO.fractional
  refine ⟨hrec, (isRankTurn_iff n r (words (insert j T)) (words T)).mpr ?_⟩
  exact ⟨(hCert.stage (insert j T)).canonical, (observerOcc T).1, (observerOcc T).2.1,
    (observerOcc T).2.2, observerRoots T, K, hO.maximal, hO.relator, hperiod, hrec⟩

end BurnsideX.Proof
