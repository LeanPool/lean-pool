/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.HighChainCompletion

/-! # An actual counted first turn before two high histories -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A counted original occurrence determines one actual family mask.
Only the original source is mu-bounded; the other initial word and both
later histories need no extra bound. -/
theorem high_turn_chains_join_after_counted_rank_turn_to_endpoint_of_budget (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A B D E : FreeGroup (Fin m))
    (hturn : IsRankTurnAtLeast n r 78 A B)
    (hsmallA : ¬HasLargeRankPower n r ((n : ℚ) - 122) A)
    (κ : ℚ) (hbudget : (139 : ℚ) + κ + 61 ≤ n)
    (hsmallE : ¬HasLargeRankPower n r κ E)
    (hAD : Relation.ReflTransGen (IsRankTurnAtLeast n r 139) A D)
    (hBE : Relation.ReflTransGen (IsRankTurnAtLeast n r 139) B E) :
    Relation.ReflTransGen (IsRankTurnAtLeast n r 139) D E := by
  classical
  obtain ⟨hA, L, u, R, a, K, hmax, ha, hu, hmeasure, hB⟩ :=
    (isRankTurnAtLeast_iff n r 78 A B).mp hturn
  have h78 : 78 * a.toWord.length ≤ u.length := Nat.cast_le.mp (show
      ((78 * a.toWord.length : ℕ) : ℚ) ≤ (u.length : ℚ) from by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hmeasure)
  obtain ⟨N, lengths, cores, coreRoots, words, familyOcc, familyRoots,
      familyLeft, familyRight, sideOcc, sideRoots, signedOcc, signedRoots,
      signedLeft, signedRight, sideCores, sideCoreRoots, _cost, hCert, hSigned, _hTables⟩ :=
    exists_rank_certification_setup m n hm hn hbound r hr hprev A hA hsmallA
  have hEgraph : ∀ i j : Fin N,
      (i.val + 1 = j.val ∨ j.val + 1 = i.val) ↔ i ⋖ j ∨ j ⋖ i := by
    intro i j
    simp only [Fin.covBy_iff, Nat.covBy_iff_add_one_eq]
  have hmem : (L, u, R) ∈ Set.range (familyOcc ∅) := by
    rw [hCert.complete]
    exact ⟨hmax, a, ha, K, hu, h78⟩
  obtain ⟨j, hOcc⟩ := hmem
  have hj : j ∈ Finset.univ \ (∅ : Finset (Fin N)) :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, Finset.notMem_empty j⟩
  obtain ⟨I, hPeriod⟩ := (hCert.stage ∅).fractional j hj
  have hRel := (hCert.stage ∅).relator j hj
  rw [hOcc] at hPeriod
  have hRoot := eq_of_aligned_rank_periods_long n r
    ((Nat.le_add_right 16 475).trans hbound) hr
    a (familyRoots ∅ j) ha hRel u K I hu hPeriod
    ((Nat.mul_le_mul_right a.toWord.length (Nat.le_add_right 16 62)).trans h78)
  have hBmask : B = words {j} := by
    have hFace := (hCert.face ∅ j hj).2.1
    rw [hOcc, ← hRoot] at hFace
    simpa only [Finset.insert_empty] using hB.trans hFace.symm
  obtain ⟨S, hDmask⟩ := rank_high_turn_chain_has_family_mask hCert hSigned
    hm hn hbound hr hprev hAD
  have hEmask : ∃ T : Finset (Fin N), E = words T := by
    clear hsmallE
    induction hBE with
    | refl => exact ⟨{j}, hBmask⟩
    | @tail V W _ hStep ih =>
      obtain ⟨T, hV⟩ := ih
      obtain ⟨k, hW⟩ := rank_high_turn_is_family_toggle hCert hSigned
        hm hn hbound hr hprev T W (by simpa only [hV] using hStep)
      exact ⟨if k ∈ T then T.erase k else insert k T, hW⟩
  obtain ⟨T, hEmask⟩ := hEmask
  rw [hDmask, hEmask]
  exact rank_signed_masks_high_chain_to_endpoint_of_budget hSigned
    ((Nat.le_add_right 30 461).trans hbound) hr hEgraph κ 139 hbudget S T
    (by simpa only [hEmask] using hsmallE)

/-- Compatibility at the rational short-side band. -/
theorem high_turn_chains_join_after_counted_rank_turn (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hstrong : 493 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A B D E : FreeGroup (Fin m))
    (hturn : IsRankTurnAtLeast n r 78 A B)
    (hsmallA : ¬HasLargeRankPower n r ((n : ℚ) - 122) A)
    (hsmallE : ¬HasLargeRankPower n r ((n : ℚ) / 2 + 46) E)
    (hAD : Relation.ReflTransGen (IsRankTurnAtLeast n r 139) A D)
    (hBE : Relation.ReflTransGen (IsRankTurnAtLeast n r 139) B E) :
    Relation.ReflTransGen (IsRankTurnAtLeast n r 139) D E := by
  have hbound : 491 ≤ n := (Nat.le_add_right 491 2).trans hstrong
  exact high_turn_chains_join_after_counted_rank_turn_to_endpoint_of_budget
    m n hm hn hbound r hr hprev A B D E hturn hsmallA ((n : ℚ) / 2 + 46)
    (rational_half_directed_endpoint_budget ((Nat.le_succ 492).trans hstrong))
    hsmallE hAD hBE

/-- Counted-turn completion toward a selected natural-half endpoint. -/
theorem high_turn_chains_join_after_counted_rank_turn_to_integral_small_endpoint (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A B D E : FreeGroup (Fin m))
    (hturn : IsRankTurnAtLeast n r 78 A B)
    (hsmallA : ¬HasLargeRankPower n r ((n : ℚ) - 122) A)
    (hsmallE : ¬HasLargeRankPower n r (((n / 2 : ℕ) : ℚ) + 46) E)
    (hAD : Relation.ReflTransGen (IsRankTurnAtLeast n r 139) A D)
    (hBE : Relation.ReflTransGen (IsRankTurnAtLeast n r 139) B E) :
    Relation.ReflTransGen (IsRankTurnAtLeast n r 139) D E := by
  exact high_turn_chains_join_after_counted_rank_turn_to_endpoint_of_budget
    m n hm hn hbound r hr hprev A B D E hturn hsmallA (((n / 2 : ℕ) : ℚ) + 46)
    (natural_half_directed_endpoint_budget ((Nat.le_add_right 491 0).trans hbound))
    hsmallE hAD hBE

end BurnsideX.Proof
