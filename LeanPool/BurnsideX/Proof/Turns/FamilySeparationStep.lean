/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.FamilyMiddleStep
public import LeanPool.BurnsideX.Proof.Turns.IsolationMonotonicity
public import LeanPool.BurnsideX.Proof.Turns.EndpointUniqueness

/-! # The fixed interaction graph gains no new edges during a turn -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Transported members corresponding to an old nonedge remain isolated.
On one side of the turn their unchanged endpoint contexts retain the old
gap. On opposite sides the stable middle-turn estimate constructs a new
gap. Endpoint uniqueness identifies those witnesses with the supplied ones. -/
theorem family_nonedge_stays_isolated_after_turn {ι : Type*} [LinearOrder ι]
    (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ s, s ≤ r - 1 → RankCoreHypotheses m n s triangles)
    {E : ι → ι → Prop} [DecidableRel E] {S : Finset ι} {lengths : ι → ℕ}
    {cores : ι → List (Fin m × Bool)} {coreRoots : ι → FreeGroup (Fin m)}
    {A : FreeGroup (Fin m)}
    {occ : ι → List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {roots : ι → FreeGroup (Fin m)} {leftCaps rightCaps : ι → List (Fin m × Bool)}
    (h : RankTurnFamilyHypotheses m n r E S lengths cores coreRoots A occ roots leftCaps rightCaps)
    (i j k : ι) (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) (hjiNe : j ≠ i) (hkiNe : k ≠ i)
    (hjk : j < k) (hnot : ¬E j k) (B : FreeGroup (Fin m))
    (hB : B = rankCanonicalForm n (r - 1)
      (FreeGroup.mk (occ i).1 * (roots i ^ n)⁻¹ * FreeGroup.mk (occ i).2.1 * FreeGroup.mk
          (occ i).2.2))
    (y z : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (hy : IsMaximalRankOccurrence n r B y.1 y.2.1 y.2.2)
    (hz : IsMaximalRankOccurrence n r B z.1 z.2.1 z.2.2)
    (hyLeft : j < i → y.1 = (occ j).1) (hyRight : i < j → y.2.2 = (occ j).2.2)
    (hzLeft : k < i → z.1 = (occ k).1) (hzRight : i < k → z.2.2 = (occ k).2.2) :
    IsRankIsolatedToRight n r B y z := by
  have hiso : IsRankIsolatedToRight n r A (occ j) (occ k) := h.separated j hj k hk hjk hnot
  rcases lt_trichotomy i j with hij | hij | hji
  · have hik := lt_trans hij hjk
    have hy' : IsMaximalRankOccurrence n r B y.1 y.2.1 (occ j).2.2 := by
      simpa only [hyRight hij] using hy
    obtain ⟨L', hnew⟩ := hiso.exists_in_retained_suffix m n hm hn hbound r hprev A B (occ j)
        (occ k) y.1 y.2.1 hy'
    have hY : (y.1, y.2.1, (occ j).2.2) = y := Prod.ext rfl (Prod.ext rfl (hyRight hij).symm)
    have hZ : (L', (occ k).2.1, (occ k).2.2) = z :=
      maximalRankOccurrence_suffixLength_injOn n r B hnew.right_max hz (by
        change (occ k).2.2.length = z.2.2.length
        rw [hzRight hik])
    simpa only [hY, hZ] using hnew
  · exact False.elim (hjiNe hij.symm)
  · rcases lt_trichotomy i k with hik | hik | hki
    · obtain ⟨y', z', hnew, hYleft, hZright⟩ := exists_isolated_family_neighbours_after_middle_turn
        m n hm hn hbound r hr hprev h i j k hi hj hk hji hik B hB
      have hY : y' = y := maximalRankOccurrence_start_injOn n r B hnew.left_max hy (by
        change y'.1.length = y.1.length
        rw [hYleft, hyLeft hji])
      have hZ : z' = z := maximalRankOccurrence_suffixLength_injOn n r B hnew.right_max hz (by
        change z'.2.2.length = z.2.2.length
        rw [hZright, hzRight hik])
      simpa only [hY, hZ] using hnew
    · exact False.elim (hkiNe hik.symm)
    · have hz' : IsMaximalRankOccurrence n r B (occ k).1 z.2.1 z.2.2 := by
        simpa only [hzLeft hki] using hz
      obtain ⟨R', hnew⟩ := hiso.exists_in_retained_prefix m n hm hn hbound r hprev A B (occ j)
          (occ k) z.2.1 z.2.2 hz'
      have hY : ((occ j).1, (occ j).2.1, R') = y :=
        maximalRankOccurrence_start_injOn n r B hnew.left_max hy (by
          change (occ j).1.length = y.1.length
          rw [hyLeft hji])
      have hZ : ((occ k).1, z.2.1, z.2.2) = z := Prod.ext (hzLeft hki).symm (Prod.ext rfl rfl)
      simpa only [hY, hZ] using hnew

end BurnsideX.Proof
