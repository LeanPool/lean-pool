/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.PeriodicCertificationCoveredScan
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Max

/-! # Counting physical translates in an origin-covered actual scan -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Count the original physical positions using their two extreme marks.
The signed geometry and threshold contradiction are reused from the same
actual covered scan; no periodic signed-word translation is assumed. -/
theorem rank_certification_covered_periodic_positions_card_le_three
    {m n r J : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    {A : FreeGroup (Fin m)} {E : Fin J → Fin J → Prop} [DecidableRel E]
    {lengths : Fin J → ℕ} {cores : Fin J → List (Fin m × Bool)}
    {coreRoots : Fin J → FreeGroup (Fin m)}
    {words : Finset (Fin J) → FreeGroup (Fin m)}
    {familyOcc sideOcc signedOcc : Finset (Fin J) → Fin J →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots sideRoots signedRoots : Finset (Fin J) → Fin J → FreeGroup (Fin m)}
    {familyLeft familyRight signedLeft signedRight : Finset (Fin J) → Fin J → List (Fin m × Bool)}
    {sideCores : Fin J → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin J → Bool → FreeGroup (Fin m)}
    (hFamily : RankCertificationFamilyHypotheses m n r J A E lengths cores coreRoots
      words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots)
    (hNarrow : ∀ p : Fin J, (familyOcc ∅ p).2.1.length ≤ (n - 123) * lengths p)
    (hSigned : RankCertificationSignedFamilyHypotheses m n r J E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
    {cost : Fin J → Bool → Bool → Bool → ℚ}
    (hTables : RankCertificationMeasureTablesHypotheses m n J lengths signedOcc cost)
    {start t : ℕ} {hstart : start + 1 < J} {own : Bool}
    {g : ℕ → Bool} {mask : Finset (Fin J)} {T : FreeGroup (Fin m)}
    (hScan : RankCertificationScanWordHypotheses m n r J lengths words signedOcc signedRoots
      start t hstart own
      (fun q => ((n / 2 : ℕ) : ℚ) + 46 + if rankCertificationSequence q then 31 else 0) g mask T)
    (a : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hacyc : FreeGroup.IsCyclicallyReduced a.toWord)
    (hnot : a ^ n ∉ (⋃ k ≤ r, relators n k))
    (P Q : List (Fin m × Bool)) (N : ℕ) (hN : 6 ≤ N)
    (hword : A.toWord = P ++ (List.replicate N a.toWord).flatten ++ Q)
    (u : List (Fin m × Bool)) (phase : ℕ) (positions : Finset ℕ)
    (hPositions : ∀ k ∈ positions,
      0 < phase + k * a.toWord.length ∧
      phase + k * a.toWord.length + u.length < N * a.toWord.length ∧
      ∃ j : Fin J, start < j.val ∧ j.val < start + t ∧
        (familyOcc ∅ j).2.1 = u ∧
        (familyOcc ∅ j).1.length = P.length + phase + k * a.toWord.length)
    (hOrigin : (familyOcc ∅ ⟨start, by have := hScan.end_bound; omega⟩).1.length ≤ P.length) :
    positions.card ≤ 3 := by
  classical
  by_contra hCard
  have hNonempty : positions.Nonempty := Finset.card_pos.mp (by omega)
  let first := positions.min' hNonempty
  let last := positions.max' hNonempty
  have hFirst : first ∈ positions := Finset.min'_mem positions hNonempty
  have hLast : last ∈ positions := Finset.max'_mem positions hNonempty
  have hSpan : first + 3 ≤ last := by
    by_contra hShort
    have hCount : positions.card ≤ (Finset.range 3).card := by
      apply Finset.card_le_card_of_injOn (fun k => k - first)
      · intro k hk
        have hLow : first ≤ k := Finset.min'_le positions k hk
        have hHigh : k ≤ last := Finset.le_max' positions k hk
        apply Finset.mem_range.mpr
        change k - first < 3
        omega
      · intro k hk l hl hkl
        change k - first = l - first at hkl
        have hLowK : first ≤ k := Finset.min'_le positions k hk
        have hLowL : first ≤ l := Finset.min'_le positions l hl
        omega
    rw [Finset.card_range] at hCount
    omega
  obtain ⟨hFirstPositive, _hFirstEnd, i, hiStart, _hiEnd, hiBody, hiPosition⟩ := hPositions first
      hFirst
  obtain ⟨_hLastPositive, hLastEnd, j, _hjStart, hjEnd, hjBody, hjPosition⟩ := hPositions last hLast
  have hMul : (first + 3) * a.toWord.length ≤ last * a.toWord.length :=
    Nat.mul_le_mul_right _ hSpan
  rw [Nat.add_mul] at hMul
  exact rank_certification_scan_false_of_two_covered_periodic_anchors
    hm hn hbound hr hprev hFamily hNarrow hSigned hTables hScan
    a ha hacyc hnot P Q N hN hword i j hiStart hjEnd (hjBody.trans hiBody.symm)
    (by omega) (by omega) (by rw [hjPosition, hjBody]; omega) hOrigin

end BurnsideX.Proof
