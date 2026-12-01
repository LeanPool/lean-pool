/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.FamilySides
public import LeanPool.BurnsideX.Proof.Turns.FamilyOccurrenceStep
public import Mathlib.Order.Cover
public import LeanPool.BurnsideX.Proof.Semicanonical.TurnRestrictions

/-! # A bounded actual turn is a base face of the complete certification family -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A measured turn between two words in the winner domain is one of the
original one-label faces of the complete certification family. Boundedness
raises its designated occurrence to at least 93 periods; completeness finds
its actual marked position, and long-period uniqueness identifies the root. -/
theorem exists_rank_certification_base_face_of_bounded_turn (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ k, k ≤ r - 1 → RankCoreHypotheses m n k triangles)
    {N : ℕ} {A B : FreeGroup (Fin m)} {E : Fin N → Fin N → Prop} [DecidableRel E]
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
      words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots)
    (hturn : IsRankTurnAtLeast n r 15 A B)
    (hsmallA : ¬HasLargeRankPower n r ((n : ℚ) - 123) A)
    (hsmallB : ¬HasLargeRankPower n r ((n : ℚ) - 123) B) :
    ∃ i : Fin N, words {i} = B ∧ 93 * lengths i ≤ (familyOcc ∅ i).2.1.length := by
  have hstrong := IsRankTurnAtLeast.ninetythree_of_winner_domain_bounds
    m n hm hn hbound r hr hprev A B hturn hsmallA hsmallB
  obtain ⟨_, L, u, R, a, K, hmax, ha, hu, hmeasure, hB⟩ :=
    (isRankTurnAtLeast_iff n r 93 A B).mp hstrong
  have hlo : 93 * a.toWord.length ≤ u.length := by exact_mod_cast hmeasure
  have hcounted : 78 * a.toWord.length ≤ u.length :=
    (Nat.mul_le_mul_right a.toWord.length (by omega : 78 ≤ 93)).trans hlo
  have hmem : (L, u, R) ∈ Set.range (familyOcc ∅) := by
    rw [hCert.complete]
    exact ⟨hmax, a, ha, K, hu, hcounted⟩
  obtain ⟨i, hi⟩ := hmem
  have hiActive : i ∈ Finset.univ \ (∅ : Finset (Fin N)) := by
    simp only [Finset.sdiff_empty, Finset.mem_univ]
  have hstage := hCert.stage ∅
  obtain ⟨J, hperiod⟩ := hstage.fractional i hiActive
  have hroot : familyRoots ∅ i = a := eq_of_aligned_rank_periods_long n r (by omega) hr
    (familyRoots ∅ i) a (hstage.relator i hiActive) ha (familyOcc ∅ i).2.1 J K hperiod
      (by simpa only [hi] using hu) (hstage.sixteen_periods hiActive)
  have hface : words {i} = rankCanonicalForm n (r - 1)
      (FreeGroup.mk (familyOcc ∅ i).1 * (familyRoots ∅ i ^ n)⁻¹ *
        FreeGroup.mk (familyOcc ∅ i).2.1 * FreeGroup.mk (familyOcc ∅ i).2.2) := by
    simpa only [Finset.insert_empty] using (hCert.face ∅ i hiActive).2.1
  refine ⟨i, hface.trans (by simpa only [hi, hroot] using hB.symm), ?_⟩
  rw [← hstage.period_length i hiActive, hroot, hi]
  exact hlo

end BurnsideX.Proof
