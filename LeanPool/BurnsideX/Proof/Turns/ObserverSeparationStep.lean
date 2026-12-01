/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.ObserverMiddleStep
public import LeanPool.BurnsideX.Proof.Turns.IsolationMonotonicity
public import LeanPool.BurnsideX.Proof.Turns.EndpointUniqueness

/-! # Observer nonedges remain isolated after an active turn -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A passive observer and a surviving active member retain their nonedge
isolation after one active turn. Actual transport contracts identify the
constructed separating witnesses by their unchanged outside endpoints. -/
theorem observer_left_nonedge_stays_isolated_after_turn {ι : Type*} [LinearOrder ι]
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
    (hZero : ∀ i ∈ S, (S.filter (E i)).card = 0 → (occ i).2.1.length ≤ (n - 61) * lengths i)
    (i j k : ι) (hi : i ∈ S) (hk : k ∈ S) (hkiNe : k ≠ i)
    (d : ℕ) (core : List (Fin m × Bool)) (coreRoot : FreeGroup (Fin m))
    (observer : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (observerRoot : FreeGroup (Fin m)) (observerLeft observerRight : List (Fin m × Bool))
    (hO : RankTurnObserverHypotheses m n r E S d core coreRoot A occ j
      observer observerRoot observerLeft observerRight)
    (hjk : j < k) (hnot : ¬E j k) (B : FreeGroup (Fin m))
    (hB : B = rankCanonicalForm n (r - 1)
      (FreeGroup.mk (occ i).1 * (roots i ^ n)⁻¹ * FreeGroup.mk (occ i).2.1 * FreeGroup.mk
          (occ i).2.2))
    (y z : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (yRoot zRoot : FreeGroup (Fin m))
    (yLeft yRight zLeft zRight : List (Fin m × Bool))
    (hy : RankTurnOccurrenceTransportHypotheses m n r E i j d B
      observer observerRoot core observerLeft observerRight y yRoot yLeft yRight)
    (hz : RankTurnOccurrenceTransportHypotheses m n r E i k (lengths k) B
      (occ k) (roots k) (cores k) (leftCaps k) (rightCaps k)
      z zRoot zLeft zRight) :
    IsRankIsolatedToRight n r B y z := by
  have hyMax := hy.maximal
  have hzMax := hz.maximal
  have hyLeft (hji : j < i) := (hy.before_context hji).1
  have hyRight (hij : i < j) := (hy.after_context hij).1
  have hzLeft (hki : k < i) := (hz.before_context hki).1
  have hzRight (hik : i < k) := (hz.after_context hik).1
  have hiso := hO.separated_right k hk hjk (fun hkj => hnot (h.symmetric k j hkj))
  have hjiNe : j ≠ i := fun heq => hO.inactive (heq.symm ▸ hi)
  rcases lt_trichotomy i j with hij | hij | hji
  · have hik := lt_trans hij hjk
    have hyMax' : IsMaximalRankOccurrence n r B y.1 y.2.1 observer.2.2 := by
      simpa only [hyRight hij] using hyMax
    obtain ⟨L', hnew⟩ := hiso.exists_in_retained_suffix m n hm hn hbound r hprev A B observer
        (occ k) y.1 y.2.1 hyMax'
    have hY : (y.1, y.2.1, observer.2.2) = y := Prod.ext rfl (Prod.ext rfl (hyRight hij).symm)
    have hZ : (L', (occ k).2.1, (occ k).2.2) = z :=
      maximalRankOccurrence_suffixLength_injOn n r B hnew.right_max hzMax (by
        change (occ k).2.2.length = z.2.2.length
        rw [hzRight hik])
    simpa only [hY, hZ] using hnew
  · exact False.elim (hjiNe hij.symm)
  · rcases lt_trichotomy i k with hik | hik | hki
    · obtain ⟨y', z', hnew, hYleft, hZright⟩ := exists_observer_left_gap_after_middle_turn
        m n hm hn hbound r hr hprev h hZero i j k hi hk hji hik
          d core coreRoot observer observerRoot observerLeft observerRight hO B hB
      have hY : y' = y := maximalRankOccurrence_start_injOn n r B hnew.left_max hyMax (by
        change y'.1.length = y.1.length
        rw [hYleft, hyLeft hji])
      have hZ : z' = z := maximalRankOccurrence_suffixLength_injOn n r B hnew.right_max hzMax (by
        change z'.2.2.length = z.2.2.length
        rw [hZright, hzRight hik])
      simpa only [hY, hZ] using hnew
    · exact False.elim (hkiNe hik.symm)
    · have hzMax' : IsMaximalRankOccurrence n r B (occ k).1 z.2.1 z.2.2 := by
        simpa only [hzLeft hki] using hzMax
      obtain ⟨R', hnew⟩ := hiso.exists_in_retained_prefix m n hm hn hbound r hprev A B observer
          (occ k) z.2.1 z.2.2 hzMax'
      have hY : (observer.1, observer.2.1, R') = y :=
        maximalRankOccurrence_start_injOn n r B hnew.left_max hyMax (by
          change observer.1.length = y.1.length
          rw [hyLeft hji])
      have hZ : ((occ k).1, z.2.1, z.2.2) = z := Prod.ext (hzLeft hki).symm (Prod.ext rfl rfl)
      simpa only [hY, hZ] using hnew

/-- A passive observer and a surviving active member retain their nonedge
isolation after one active turn. Actual transport contracts identify the
constructed separating witnesses by their unchanged outside endpoints. -/
theorem observer_right_nonedge_stays_isolated_after_turn {ι : Type*} [LinearOrder ι]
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
    (hZero : ∀ i ∈ S, (S.filter (E i)).card = 0 → (occ i).2.1.length ≤ (n - 61) * lengths i)
    (i j k : ι) (hi : i ∈ S) (hj : j ∈ S) (hjiNe : j ≠ i)
    (d : ℕ) (core : List (Fin m × Bool)) (coreRoot : FreeGroup (Fin m))
    (observer : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (observerRoot : FreeGroup (Fin m)) (observerLeft observerRight : List (Fin m × Bool))
    (hO : RankTurnObserverHypotheses m n r E S d core coreRoot A occ k
      observer observerRoot observerLeft observerRight)
    (hjk : j < k) (hnot : ¬E j k) (B : FreeGroup (Fin m))
    (hB : B = rankCanonicalForm n (r - 1)
      (FreeGroup.mk (occ i).1 * (roots i ^ n)⁻¹ * FreeGroup.mk (occ i).2.1 * FreeGroup.mk
          (occ i).2.2))
    (y z : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (yRoot zRoot : FreeGroup (Fin m))
    (yLeft yRight zLeft zRight : List (Fin m × Bool))
    (hz : RankTurnOccurrenceTransportHypotheses m n r E i k d B
      observer observerRoot core observerLeft observerRight z zRoot zLeft zRight)
    (hy : RankTurnOccurrenceTransportHypotheses m n r E i j (lengths j) B
      (occ j) (roots j) (cores j) (leftCaps j) (rightCaps j)
      y yRoot yLeft yRight) :
    IsRankIsolatedToRight n r B y z := by
  have hyMax := hy.maximal
  have hzMax := hz.maximal
  have hyLeft (hji : j < i) := (hy.before_context hji).1
  have hyRight (hij : i < j) := (hy.after_context hij).1
  have hzLeft (hki : k < i) := (hz.before_context hki).1
  have hzRight (hik : i < k) := (hz.after_context hik).1
  have hiso := hO.separated_left j hj hjk hnot
  have hkiNe : k ≠ i := fun heq => hO.inactive (heq.symm ▸ hi)
  rcases lt_trichotomy i j with hij | hij | hji
  · have hik := lt_trans hij hjk
    have hyMax' : IsMaximalRankOccurrence n r B y.1 y.2.1 (occ j).2.2 := by
      simpa only [hyRight hij] using hyMax
    obtain ⟨L', hnew⟩ := hiso.exists_in_retained_suffix m n hm hn hbound r hprev A B
        (occ j) observer y.1 y.2.1 hyMax'
    have hY : (y.1, y.2.1, (occ j).2.2) = y := Prod.ext rfl (Prod.ext rfl (hyRight hij).symm)
    have hZ : (L', observer.2.1, observer.2.2) = z :=
      maximalRankOccurrence_suffixLength_injOn n r B hnew.right_max hzMax (by
        change observer.2.2.length = z.2.2.length
        rw [hzRight hik])
    simpa only [hY, hZ] using hnew
  · exact False.elim (hjiNe hij.symm)
  · rcases lt_trichotomy i k with hik | hik | hki
    · obtain ⟨y', z', hnew, hYleft, hZright⟩ := exists_observer_right_gap_after_middle_turn
        m n hm hn hbound r hr hprev h hZero i j k hi hj hji hik
          d core coreRoot observer observerRoot observerLeft observerRight hO B hB
      have hY : y' = y := maximalRankOccurrence_start_injOn n r B hnew.left_max hyMax (by
        change y'.1.length = y.1.length
        rw [hYleft, hyLeft hji])
      have hZ : z' = z := maximalRankOccurrence_suffixLength_injOn n r B hnew.right_max hzMax (by
        change z'.2.2.length = z.2.2.length
        rw [hZright, hzRight hik])
      simpa only [hY, hZ] using hnew
    · exact False.elim (hkiNe hik.symm)
    · have hzMax' : IsMaximalRankOccurrence n r B observer.1 z.2.1 z.2.2 := by
        simpa only [hzLeft hki] using hzMax
      obtain ⟨R', hnew⟩ := hiso.exists_in_retained_prefix m n hm hn hbound r hprev A B
          (occ j) observer z.2.1 z.2.2 hzMax'
      have hY : ((occ j).1, (occ j).2.1, R') = y :=
        maximalRankOccurrence_start_injOn n r B hnew.left_max hyMax (by
          change (occ j).1.length = y.1.length
          rw [hyLeft hji])
      have hZ : (observer.1, z.2.1, z.2.2) = z := Prod.ext (hzLeft hki).symm (Prod.ext rfl rfl)
      simpa only [hY, hZ] using hnew

end BurnsideX.Proof
