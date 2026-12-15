/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.PeriodOverlapToggleBounds
public import LeanPool.BurnsideX.Proof.Semicanonical.ShrinkingFaceOverlap
public import LeanPool.BurnsideX.Proof.Word.TwoEndedObserver

/-! # Two large shrinking faces from one signed certification corner -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

section

variable {m n r N : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 0 < r)
  {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
    FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
  (hprev : ∀ k, k ≤ r - 1 → RankCoreHypotheses m n k triangles)
  {A : FreeGroup (Fin m)} {E : Fin N → Fin N → Prop} [DecidableRel E]
  {lengths : Fin N → ℕ} {cores : Fin N → List (Fin m × Bool)}
  {coreRoots : Fin N → FreeGroup (Fin m)}
  {words : Finset (Fin N) → FreeGroup (Fin m)}
  {familyOcc sideOcc signedOcc : Finset (Fin N) → Fin N →
    List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
  {familyRoots sideRoots signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
  {familyLeft familyRight signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
  {sideCores : Fin N → Bool → List (Fin m × Bool)}
  {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
  (hFamily : RankCertificationFamilyHypotheses m n r N A E lengths cores coreRoots
    words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots)
  (hSigned : RankCertificationSignedFamilyHypotheses m n r N E lengths words familyOcc familyRoots
    signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)

include hm hn hbound hr hprev hSigned in
omit [DecidableRel E] in
private theorem positioned_overlap_lt_fine_wilf
    (T : Finset (Fin N)) (i j : Fin N) (hij : i < j) (overlap : ℕ)
    (hPosition : (signedOcc T i).1.length + (signedOcc T i).2.1.length =
      (signedOcc T j).1.length + overlap) :
    overlap < lengths i + lengths j - Nat.gcd (lengths i) (lengths j) := by
  let u := signedOcc T i
  let v := signedOcc T j
  have hi := hSigned.side T i
  have hj := hSigned.side T j
  obtain ⟨K, hK⟩ := hi.fractional
  obtain ⟨J, hJ⟩ := hj.fractional
  have h := IsMaximalRankOccurrence.end_lt_start_add_fine_wilf hm hn hbound hr hprev
    (words T) u.1 u.2.1 u.2.2 v.1 v.2.1 v.2.2 hi.maximal hj.maximal
    (signedRoots T i) (signedRoots T j) hi.relator hj.relator K J hK hJ
    (hSigned.ordered T hij)
  dsimp only [u, v] at h
  rw [hi.period_length, hj.period_length, hPosition] at h
  exact Nat.lt_of_add_lt_add_left h

private theorem port_excess_add_defect_lt {d e overlap : ℕ}
    (hLarge : 15 * d ≤ overlap) (hShort : e ≤ 15 * d) (hFine : overlap < d + e) :
    overlap - 15 * d + (15 * d - e) < d := by
  apply Nat.lt_of_add_lt_add_left (n := e)
  rw [← Nat.add_assoc, Nat.add_right_comm e (overlap - 15 * d) (15 * d - e),
    Nat.add_sub_of_le hShort, Nat.add_sub_of_le hLarge, Nat.add_comm e d]
  exact hFine

include hm hn hbound hr hprev hFamily hSigned in
/-- Two actual shrinking toggles on opposite sides of the same observer have
a joint phase bound. Both overlap excesses are measured at the same original
signed corner, with phase fixed by the length of its actual observer. -/
theorem rank_certification_twoEnded_shrink_overlap_excesses
    (T : Finset (Fin N)) (iL j iR : Fin N) (hLeft : iL < j) (hRight : j < iR)
    (hShrinkL : (signedOcc (if iL ∈ T then T.erase iL else insert iL T) j).2.1.length +
      30 * lengths j < (signedOcc T j).2.1.length)
    (hShrinkR : (signedOcc (if iR ∈ T then T.erase iR else insert iR T) j).2.1.length +
      30 * lengths j < (signedOcc T j).2.1.length) :
    let initial := (signedOcc T j).2.1.length
    let left := (signedOcc (if iL ∈ T then T.erase iL else insert iL T) j).2.1.length
    let right := (signedOcc (if iR ∈ T then T.erase iR else insert iR T) j).2.1.length
    let d := lengths j
    ∃ tL tR : ℕ, initial < left + (30 * d + tL) ∧
      initial < right + (30 * d + tR) ∧ tL + tR ≤ d + initial % d := by
  let body := (signedOcc T j).2.1
  let d := lengths j
  let eL := lengths iL
  let eR := lengths iR
  obtain ⟨oL, hObsL, hPortL, hLongL, hBudgetL, hPositionL⟩ :=
    rank_certification_exists_left_positioned_overlap_of_large_signed_shrink
      hm hn hbound hr hprev hFamily hSigned T iL j hLeft hShrinkL
  obtain ⟨oR, hObsR, hPortR, hLongR, hBudgetR, hPositionR⟩ :=
    rank_certification_exists_right_positioned_overlap_of_large_signed_shrink
      hm hn hbound hr hprev hFamily hSigned T iR j hRight hShrinkR
  have hFineL : oL.length < d + eL := by
    have h := positioned_overlap_lt_fine_wilf hm hn hbound hr hprev hSigned T iL j
      hLeft oL.length hPositionL
    exact (h.trans_le (Nat.sub_le _ _)).trans_eq (Nat.add_comm _ _)
  have hFineR : oR.length < d + eR :=
    (positioned_overlap_lt_fine_wilf hm hn hbound hr hprev hSigned T j iR
      hRight oR.length hPositionR).trans_le (Nat.sub_le _ _)
  have hShortL : eL < 15 * d := by
    apply lt_of_not_ge
    intro hLong
    have h := rank_certification_signed_toggle_length_bounds_of_long_neighbour_period
      hm hn hbound hr hprev hFamily hSigned T iL j (ne_of_lt hLeft) hLong
    exact (not_lt_of_ge hShrinkL.le) h.1
  have hShortR : eR < 15 * d := by
    apply lt_of_not_ge
    intro hLong
    have h := rank_certification_signed_toggle_length_bounds_of_long_neighbour_period
      hm hn hbound hr hprev hFamily hSigned T iR j (ne_of_gt hRight) hLong
    exact (not_lt_of_ge hShrinkR.le) h.1
  let tL := oL.length - 15 * d
  let tR := oR.length - 15 * d
  let sL := 15 * d - eL
  let sR := 15 * d - eR
  have hsL : 0 < sL := Nat.sub_pos_of_lt hShortL
  have hsR : 0 < sR := Nat.sub_pos_of_lt hShortR
  have hLengthL : oL.length = 15 * d + tL := (Nat.add_sub_of_le hLongL.le).symm
  have hLengthR : oR.length = 15 * d + tR := (Nat.add_sub_of_le hLongR.le).symm
  have hGapL : eL + sL = 15 * d := Nat.add_sub_of_le hShortL.le
  have hGapR : eR + sR = 15 * d := Nat.add_sub_of_le hShortR.le
  have hSpanL : tL + sL < d := port_excess_add_defect_lt hLongL.le hShortL.le hFineL
  have hSpanR : tR + sR < d := port_excess_add_defect_lt hLongR.le hShortR.le hFineR
  have hSideL := hSigned.side T iL
  have hSideR := hSigned.side T iR
  obtain ⟨KL, hFracL⟩ := hSideL.fractional
  obtain ⟨KR, hFracR⟩ := hSideR.fractional
  have hPeriodL : oL.HasPeriod eL := by
    change oL.HasPeriod (lengths iL)
    rw [← hSideL.period_length]
    exact (hasPeriod_flatten_replicate (signedRoots T iL).toWord KL).infix
      (hPortL.isInfix.trans hFracL.isInfix)
  have hPeriodR : oR.HasPeriod eR := by
    change oR.HasPeriod (lengths iR)
    rw [← hSideR.period_length]
    exact (hasPeriod_flatten_replicate (signedRoots T iR).toWord KR).infix
      (hPortR.isInfix.trans hFracR.isInfix)
  have hObserver := hSigned.side T j
  obtain ⟨K, hFrac⟩ := hObserver.fractional
  obtain ⟨hPrim, hCyclic⟩ := root_properties_of_pow_mem_relators n r
    ((Nat.succ_pos 490).trans_le hbound) hr (signedRoots T j) hObserver.relator
  have hJoint := observer_two_ended_period_excess_lt (signedRoots T j) hPrim hCyclic
    body oL oR K hFrac.isInfix hObserver.period_length hObsL hObsR hPeriodL hPeriodR
    hLengthL hLengthR hGapL hGapR hsL hsR hSpanL hSpanR
  dsimp only
  refine ⟨tL, tR, ?_, ?_, hJoint.le⟩
  · rw [hLengthL, ← Nat.add_assoc (15 * d) (15 * d) tL, ← Nat.add_mul] at hBudgetL
    exact hBudgetL
  · rw [hLengthR, ← Nat.add_assoc (15 * d) (15 * d) tR, ← Nat.add_mul] at hBudgetR
    exact hBudgetR

end

end BurnsideX.Proof
