/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module
public import LeanPool.BurnsideX.Proof.Turns.FamilyInterface

public import LeanPool.BurnsideX.Proof.Turns.FamilyInterface
public import LeanPool.BurnsideX.Proof.Turns.MaximalOrder

/-! # The transported active family retains its label order -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Unchanged start contexts on the left, unchanged end contexts on the
right, and the proved nonedge separation preserve the complete family order. -/
theorem family_order_preserved_after_turn {ι : Type*} [LinearOrder ι]
    {m n r : ℕ} {E : ι → ι → Prop} [DecidableRel E] {S : Finset ι} {lengths : ι → ℕ}
    {cores : ι → List (Fin m × Bool)} {coreRoots : ι → FreeGroup (Fin m)}
    {A : FreeGroup (Fin m)}
    {occ : ι → List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {roots : ι → FreeGroup (Fin m)} {leftCaps rightCaps : ι → List (Fin m × Bool)}
    (h : RankTurnFamilyHypotheses m n r E S lengths cores coreRoots A occ roots leftCaps rightCaps)
    (hn : 0 < n) (i : ι) (hi : i ∈ S) (B : FreeGroup (Fin m))
    (nextOcc : ι → List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (hmax : ∀ j ∈ S.erase i, IsMaximalRankOccurrence n r B (nextOcc j).1 (nextOcc j).2.1
        (nextOcc j).2.2)
    (hcontext : ∀ j ∈ S.erase i,
      (j < i → (nextOcc j).1 = (occ j).1) ∧ (i < j → (nextOcc j).2.2 = (occ j).2.2))
    (hseparated : ∀ j ∈ S.erase i, ∀ k ∈ S.erase i, j < k → ¬E j k →
      IsRankIsolatedToRight n r B (nextOcc j) (nextOcc k)) :
    ∀ j ∈ S.erase i, ∀ k ∈ S.erase i, j < k → (nextOcc j).1.length < (nextOcc k).1.length := by
  intro j hj k hk hjk
  have hjS := Finset.mem_of_mem_erase hj
  have hkS := Finset.mem_of_mem_erase hk
  rcases lt_trichotomy i j with hij | hij | hji
  · have hik := lt_trans hij hjk
    have hOldMax : IsMaximalRankOccurrence n r A (occ j).1 (occ j).2.1 (occ j).2.2 := h.maximal j
        hjS
    have hOldEnd := hOldMax.end_lt_of_start_lt A (occ j).1 (occ j).2.1 (occ j).2.2
      (occ k).1 (occ k).2.1 (occ k).2.2 (h.maximal k hkS) (h.ordered j hjS k hkS hjk)
    have hOldJ := congrArg List.length (((isMaximalRankOccurrence_iff n r A (occ j).1 (occ j).2.1
        (occ j).2.2).mp (h.maximal j hjS)).2.1)
    have hOldK := congrArg List.length (((isMaximalRankOccurrence_iff n r A (occ k).1 (occ k).2.1
        (occ k).2.2).mp (h.maximal k hkS)).2.1)
    have hNewJ := congrArg List.length (((isMaximalRankOccurrence_iff n r B (nextOcc j).1
        (nextOcc j).2.1 (nextOcc j).2.2).mp (hmax j hj)).2.1)
    have hNewK := congrArg List.length (((isMaximalRankOccurrence_iff n r B (nextOcc k).1
        (nextOcc k).2.1 (nextOcc k).2.2).mp (hmax k hk)).2.1)
    simp only [List.length_append] at hOldJ hOldK hNewJ hNewK
    rw [(hcontext j hj).2 hij] at hNewJ
    rw [(hcontext k hk).2 hik] at hNewK
    exact (hmax j hj).start_lt_of_end_lt B (nextOcc j).1 (nextOcc j).2.1 (nextOcc j).2.2
      (nextOcc k).1 (nextOcc k).2.1 (nextOcc k).2.2 (hmax k hk) (by omega)
  · exact False.elim (Finset.ne_of_mem_erase hj hij.symm)
  · rcases lt_trichotomy i k with hik | hik | hki
    · have hnot : ¬E j k := fun he => h.adjacent j hjS k hkS he i hi hji hik
      exact (hseparated j hj k hk hjk hnot).start_lt hn
    · exact False.elim (Finset.ne_of_mem_erase hk hik.symm)
    · simpa only [(hcontext j hj).1 hji, (hcontext k hk).1 hki] using h.ordered j hjS k hkS hjk

end BurnsideX.Proof
