/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.PreparedFrozenWinnerCube
public import LeanPool.BurnsideX.Proof.Semicanonical.CommonCubeLocalRows
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationScanRealization
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationScanWordUnique

/-! # Transporting the phase of a winner through an ordered scan -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

open scoped symmDiff

/-- The reversal at one label position. Outside the family no reversal is
needed, since a missing neighbour's bit does not affect the measured row. -/
def rankRephasedBit {N : ℕ} (frozen : Finset (Fin N)) (position : ℕ) (bit : Bool) : Bool :=
  if h : position < N then if (⟨position, h⟩ : Fin N) ∈ frozen then !bit else bit else bit

theorem rankRephasedBit_fin {N : ℕ} (frozen : Finset (Fin N)) (j : Fin N) (bit : Bool) :
    rankRephasedBit frozen j.val bit = if j ∈ frozen then !bit else bit := by
  rw [rankRephasedBit, dite_eq_left j.isLt, Fin.eta]

theorem rankRephasedBit_involutive {N : ℕ} (frozen : Finset (Fin N)) (position : ℕ) (bit : Bool) :
    rankRephasedBit frozen position (rankRephasedBit frozen position bit) = bit := by
  by_cases hp : position < N
  · let j : Fin N := ⟨position, hp⟩
    change rankRephasedBit frozen j.val (rankRephasedBit frozen j.val bit) = bit
    rw [rankRephasedBit_fin, rankRephasedBit_fin]
    by_cases hj : j ∈ frozen
    · simp only [ite_eq_left hj, Bool.not_not]
    · simp only [ite_eq_right hj]
  · simp only [rankRephasedBit, dite_eq_right hp]

theorem rankRephasedBit_from_false {N : ℕ} (frozen : Finset (Fin N)) (position : ℕ) (bit : Bool) :
    rankRephasedBit frozen position bit =
      if rankRephasedBit frozen position false then !bit else bit := by
  by_cases hp : position < N
  · let j : Fin N := ⟨position, hp⟩
    change rankRephasedBit frozen j.val bit =
      if rankRephasedBit frozen j.val false then !bit else bit
    rw [rankRephasedBit_fin, rankRephasedBit_fin]
    by_cases hj : j ∈ frozen
    · simp only [ite_eq_left hj, Bool.not_false, ite_true]
    · simp only [ite_eq_right hj, Bool.false_eq_true, ite_false]
  · simp only [rankRephasedBit, dite_eq_right hp, Bool.false_eq_true, ite_false]

/-- A complete signed comparison across a rebased source reads every local
row in the same index order, reversing exactly the selected bits. -/
theorem rank_complete_rebased_measure_rows
    {m n N : ℕ} {lengths otherLengths : Fin N → ℕ}
    {signedOcc otherSignedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {cost otherCost : Fin N → Bool → Bool → Bool → ℚ}
    (hTables : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)
    (hOtherTables : RankCertificationMeasureTablesHypotheses m n N otherLengths otherSignedOcc
        otherCost)
    (frozen : Finset (Fin N)) (hPeriod : ∀ j, lengths j = otherLengths j)
    (hOcc : ∀ T : Finset (Fin N), ∀ j, signedOcc T j = otherSignedOcc (frozen ∆ T) j)
    (j : Fin N) (l own q : Bool) :
    otherCost j l own q = cost j (rankRephasedBit frozen (j.val - 1) l)
      (rankRephasedBit frozen j.val own) (rankRephasedBit frozen (j.val + 1) q) := by
  classical
  let U : Finset (Fin N) := Finset.univ.filter (fun k =>
    if k = j then own = true else if k ⋖ j then l = true else j ⋖ k ∧ q = true)
  let T : Finset (Fin N) := frozen ∆ U
  have hOwn : j ∈ U ↔ own = true := by
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, ite_true]
  have hLeft (k : Fin N) (hk : k ⋖ j) : k ∈ U ↔ l = true := by
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, hk.ne, hk, ite_true, ite_false]
  have hRight (k : Fin N) (hk : j ⋖ k) : k ∈ U ↔ q = true := by
    have hNot : ¬k ⋖ j := fun h => (not_lt_of_ge hk.lt.le) h.lt
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, hk.ne.symm, hNot, hk, ite_false]
  have hFlip (k : Fin N) (bit : Bool) (hBit : k ∈ U ↔ bit = true) :
      k ∈ T ↔ rankRephasedBit frozen k.val bit = true := by
    rw [rankRephasedBit_fin]
    simpa only [id_eq, Finset.image_id] using
      mem_rebased_image_iff_toggle_bit id Function.injective_id frozen U k bit hBit
  have hOcc' : signedOcc T j = otherSignedOcc U j := by
    rw [hOcc, show frozen ∆ T = U from symmDiff_symmDiff_cancel_left frozen U]
  apply rank_common_mask_measure_row_eq hTables hOtherTables T U j j (hPeriod j)
    (congrArg (fun t => t.2.1) hOcc') _ _ _ l own q (hFlip j own hOwn)
  · intro k hk
    have hpos : k.val + 1 = j.val := Nat.covBy_iff_add_one_eq.mp (Fin.covBy_iff.mp hk)
    have hval : k.val = j.val - 1 := by rw [← hpos, Nat.add_sub_cancel]
    simpa only [hval] using hFlip k l (hLeft k hk)
  · intro k hk
    have hval : j.val + 1 = k.val := Nat.covBy_iff_add_one_eq.mp (Fin.covBy_iff.mp hk)
    simpa only [← hval] using hFlip k q (hRight k hk)
  · exact hOwn
  · exact hLeft
  · exact hRight

end BurnsideX.Proof

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A complete matched window transports an actual scan with the same
length and terminal status. The anchor's orientation is unchanged so its
original-side tie convention is preserved. Reversing the successor bit
outside the window uses status equivalence at the terminal. -/
theorem exists_rank_certification_scan_same_length_rephase
    {m n r N M : ℕ}
    {lengths : Fin N → ℕ} {words : Finset (Fin N) → FreeGroup (Fin m)}
    {signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    (hTables : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)
    {otherE : Fin M → Fin M → Prop} {otherLengths : Fin M → ℕ}
    {otherWords : Finset (Fin M) → FreeGroup (Fin m)}
    {otherFamilyOcc otherSignedOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {otherFamilyRoots otherSignedRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m)}
    {otherLeft otherRight : Finset (Fin M) → Fin M → List (Fin m × Bool)}
    {otherCores : Fin M → Bool → List (Fin m × Bool)}
    {otherCoreRoots : Fin M → Bool → FreeGroup (Fin m)}
    {otherCost : Fin M → Bool → Bool → Bool → ℚ}
    (hOther : RankCertificationSignedFamilyHypotheses m n r M otherE otherLengths otherWords
      otherFamilyOcc otherFamilyRoots otherSignedOcc otherSignedRoots otherLeft otherRight
          otherCores otherCoreRoots)
    (hOtherTables : RankCertificationMeasureTablesHypotheses m n M otherLengths otherSignedOcc
        otherCost)
    {a b t : ℕ} {ha : a + 1 < N} (hb : b + 1 < M) (hend : b + t < M)
    {own : Bool} {threshold : ℕ → ℚ} {g : ℕ → Bool}
    {mask : Finset (Fin N)} {W : FreeGroup (Fin m)}
    (hScan : RankCertificationScanWordHypotheses m n r N lengths words signedOcc signedRoots
      a t ha own threshold g mask W)
    (flip : ℕ → Bool) (hFlipStart : flip 0 = false)
    (hRows : ∀ q, 1 ≤ q → (hqt : q ≤ t) → ∀ l side right,
      otherCost ⟨b + q, (Nat.add_le_add_left hqt b).trans_lt hend⟩ l side right =
        cost ⟨a + q, (Nat.add_le_add_left hqt a).trans_lt hScan.end_bound⟩
          (if flip (q - 1) then !l else l) (if flip q then !side else side)
          (if flip (q + 1) then !right else right)) :
    ∃ g' : ℕ → Bool, ∃ mask' : Finset (Fin M), ∃ W' : FreeGroup (Fin m),
      ∃ _hNew : RankCertificationScanWordHypotheses m n r M otherLengths otherWords
        otherSignedOcc otherSignedRoots b t hb (if flip 1 then !own else own) threshold g' mask' W',
      (∀ q, q ≤ t → g' (b + q) = if flip q then !(g (a + q)) else g (a + q)) ∧
      ((((otherSignedOcc mask' ⟨b + t, hend⟩).2.1.length : ℚ) / otherLengths ⟨b + t, hend⟩) ≤
          threshold t ↔
        (((signedOcc mask ⟨a + t, hScan.end_bound⟩).2.1.length : ℚ) / lengths ⟨a + t,
            hScan.end_bound⟩) ≤ threshold t) := by
  let turn := fun q u => if flip q then !u else u
  have hInvol (q : ℕ) (u : Bool) : turn q (turn q u) = u := by
    cases h : flip q
    · simp only [turn, h, Bool.false_eq_true, ite_false]
    · simp only [turn, h, ite_true, Bool.not_not]
  have hNot (q : ℕ) (u : Bool) : turn q (!u) = !(turn q u) := by
    cases h : flip q
    · simp only [turn, h, Bool.false_eq_true, ite_false]
    · simp only [turn, h, ite_true]
  let c := fun q l side right => if hq : a + q < N then cost ⟨a + q, hq⟩ l side right else 0
  have hc (q : ℕ) (hq : a + q < N) (l side right : Bool) :
      c q l side right = cost ⟨a + q, hq⟩ l side right := by simp only [c, dite_eq_left hq]
  obtain ⟨hSourceRows, hSourceTerm, hSourceInit⟩ :=
      rank_certification_scan_word_history_conditions hTables hScan c hc
  let g' := fun p => if b ≤ p ∧ p ≤ b + t then turn (p - b) (g (a + (p - b))) else false
  have hBit (q : ℕ) (hq : q ≤ t) : g' (b + q) = turn q (g (a + q)) := by
    have hWindow : b ≤ b + q ∧ b + q ≤ b + t := ⟨Nat.le_add_right b q, Nat.add_le_add_left hq b⟩
    simp only [g', ite_eq_left hWindow, Nat.add_sub_cancel_left]
  have hBefore (p : ℕ) (hp : p < b) : g' p = false := by
    exact ite_eq_right (fun h => (not_lt_of_ge h.1) hp)
  have hAfter (p : ℕ) (hp : b + t < p) : g' p = false := by
    exact ite_eq_right (fun h => (not_lt_of_ge h.2) hp)
  have hOwn : g' (b + 1) = turn 1 own := by rw [hBit 1 hScan.end_pos, hScan.first]
  have hAnchor : g' b = g a := by
    simpa only [Nat.add_zero, turn, hFlipStart, Bool.false_eq_true, ite_false] using hBit 0
        (Nat.zero_le t)
  have hSourceInitAll (right : Bool) : cost ⟨a + 1, ha⟩ (g a) own right ≤
      cost ⟨a + 1, ha⟩ (!(g a)) own right ∧
      (cost ⟨a + 1, ha⟩ (g a) own right = cost ⟨a + 1, ha⟩ (!(g a)) own right → g a = false) := by
    let row := fun l v => cost ⟨a + 1, ha⟩ l own v
    obtain ⟨selected, hSelected, _⟩ := exists_unique_orientation_of_rational_rectangle row
        (hTables.rectangle _ own)
    obtain ⟨_, _, hUnique⟩ := exists_unique_nondecreasing_toggle_choice (fun l => row l (g (a + 2)))
    have hSame : g a = selected := (hUnique (g a) (by simpa only [hc 1 ha,
        row] using hSourceInit)).trans
      (hUnique selected (hSelected (g (a + 2)))).symm
    simpa only [row, ← hSame] using hSelected right
  have hRow (q : ℕ) (hq : 1 ≤ q) (hqt : q ≤ t) (l side right : Bool) :
      otherCost ⟨b + q, (Nat.add_le_add_left hqt b).trans_lt hend⟩ l side right = c q (turn (q -
          1) l) (turn q side) (turn (q + 1) right) := by
    rw [hc q ((Nat.add_le_add_left hqt a).trans_lt hScan.end_bound)]
    exact hRows q hq hqt l side right
  have hInit : otherCost ⟨b + 1, hb⟩ (g' b) (turn 1 own) (g' (b + 2)) ≤
      otherCost ⟨b + 1, hb⟩ (!(g' b)) (turn 1 own) (g' (b + 2)) ∧
      (otherCost ⟨b + 1, hb⟩ (g' b) (turn 1 own) (g' (b + 2)) =
        otherCost ⟨b + 1, hb⟩ (!(g' b)) (turn 1 own) (g' (b + 2)) → g' b = false) := by
    rw [hRow 1 (Nat.le_refl 1) hScan.end_pos, hRow 1 (Nat.le_refl 1) hScan.end_pos, hInvol, hAnchor]
    simpa only [show (1 : ℕ) - 1 = 0 from rfl, turn, hFlipStart, Bool.false_eq_true, ite_false,
        hc 1 ha] using
      hSourceInitAll (turn 2 (g' (b + 2)))
  have hCross (q : ℕ) (hq : 1 ≤ q) (hqt : q < t) :
      otherCost ⟨b + q, (Nat.add_le_add_left hqt.le b).trans_lt hend⟩ (g' (b + q - 1)) (g' (b +
          q)) (g' (b + q + 1)) ≤ threshold q ∧
      threshold q < otherCost ⟨b + q, (Nat.add_le_add_left hqt.le b).trans_lt hend⟩
        (g' (b + q - 1)) (g' (b + q)) (!(g' (b + q + 1))) := by
    rw [Nat.add_sub_assoc hq, Nat.add_assoc b q 1,
      hRow q hq hqt.le, hRow q hq hqt.le, hBit (q - 1) ((Nat.sub_le _ _).trans hqt.le),
          hBit q hqt.le,
      hBit (q + 1) (Nat.succ_le_of_lt hqt), hNot, hInvol, hInvol, hInvol]
    exact hSourceRows q hq hqt
  have hLast (right : Bool) : otherCost ⟨b + t, hend⟩ (g' (b + t - 1)) (g' (b + t)) right ≤
      threshold t ↔
      c t (g (a + (t - 1))) (g (a + t)) false ≤ threshold t := by
    rw [Nat.add_sub_assoc hScan.end_pos,
      hRow t hScan.end_pos le_rfl, hBit (t - 1) (Nat.sub_le _ _), hBit t le_rfl, hInvol, hInvol]
    cases h : turn (t + 1) right
    · exact Iff.rfl
    · exact hSourceTerm.symm
  have hNew := rank_certification_scan_word_of_choice_rows hOther hOtherTables b hb (turn 1 own)
    threshold t hScan.end_pos hend g' hOwn hBefore hAfter hInit hCross
    (fun _ => (hLast false).trans (hLast true).symm)
  refine ⟨g', _, _, hNew, hBit, ?_⟩
  rw [rank_certification_measure_of_choice hOtherTables g',
    hAfter (b + t + 1) (Nat.lt_succ_self _)]
  have hOld := rank_certification_measure_of_choice hTables g ⟨a + t, hScan.end_bound⟩
  rw [← hScan.mask_eq] at hOld
  simpa only [hOld, hScan.after _ (Nat.lt_succ_self (a + t)),
    Nat.add_sub_assoc hScan.end_pos,
    hc t hScan.end_bound] using hLast false

end BurnsideX.Proof

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Reflect the complete source used for rephased scans, with the same
array conventions as the ordinary reflected winner data. -/
def RankRephasedScanSource.inv {m n s N : ℕ} (mid : RankRephasedScanSource m n s N)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hs : 2 ≤ s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankConstructionHypotheses m n i triangles)
    (hSmall : ¬HasLargeRankPower n s ((n : ℚ) - 123) mid.source) :
    RankRephasedScanSource m n s N := by
  let inverseOcc := fun x : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool) =>
    (FreeGroup.invRev x.2.2, FreeGroup.invRev x.2.1, FreeGroup.invRev x.1)
  let inverseRoot := fun (u : List (Fin m × Bool)) (a : FreeGroup (Fin m)) =>
    (FreeGroup.mk u)⁻¹ * a⁻¹ * FreeGroup.mk u
  let mirror := fun T : Finset (Fin N) => T.image Fin.rev
  refine {
    source := mid.source⁻¹
    lengths := fun j => mid.lengths j.rev
    cores := fun j => FreeGroup.invRev (mid.cores j.rev)
    coreRoots := fun j => inverseRoot (mid.cores j.rev) (mid.coreRoots j.rev)
    words := fun T => (mid.words (mirror T))⁻¹
    familyOcc := fun T j => inverseOcc (mid.familyOcc (mirror T) j.rev)
    familyRoots := fun T j => inverseRoot (mid.familyOcc (mirror T) j.rev).2.1 (mid.familyRoots
        (mirror T) j.rev)
    familyLeft := fun T j => FreeGroup.invRev (mid.familyRight (mirror T) j.rev)
    familyRight := fun T j => FreeGroup.invRev (mid.familyLeft (mirror T) j.rev)
    sideOcc := fun T j => inverseOcc (mid.sideOcc (mirror T) j.rev)
    sideRoots := fun T j => inverseRoot (mid.sideOcc (mirror T) j.rev).2.1 (mid.sideRoots
        (mirror T) j.rev)
    signedOcc := fun T j => inverseOcc (mid.signedOcc (mirror T) j.rev)
    signedRoots := fun T j => inverseRoot (mid.signedOcc (mirror T) j.rev).2.1 (mid.signedRoots
        (mirror T) j.rev)
    signedLeft := fun T j => FreeGroup.invRev (mid.signedRight (mirror T) j.rev)
    signedRight := fun T j => FreeGroup.invRev (mid.signedLeft (mirror T) j.rev)
    sideCores := fun j b => FreeGroup.invRev (mid.sideCores j.rev b)
    sideCoreRoots := fun j b => inverseRoot (mid.sideCores j.rev b) (mid.sideCoreRoots j.rev b)
    cost := fun j l own q => mid.cost j.rev q own l
    interacts := fun i j => mid.interacts i.rev j.rev
    allowedLeft := fun j own => mid.allowedRight j.rev own
    allowedRight := fun j own => mid.allowedLeft j.rev own
    minimum := fun j own => ((mid.minimum j.rev own).2, (mid.minimum j.rev own).1)
    corners := fun j own => (mid.corners j.rev own).image Fin.rev
    data := ?_
  }
  have hCanonical : mid.source ∈ canonicalWords n (s - 1) := by
    rw [← mid.data.family.source]
    exact (mid.data.family.stage ∅).canonical
  exact rank_winner_comparison_data_inv m n hm hn hbound s hs triangles hprev
    mid.source hCanonical hSmall N mid.lengths mid.cores mid.coreRoots mid.words
    mid.familyOcc mid.familyRoots mid.familyLeft mid.familyRight mid.sideOcc mid.sideRoots
    mid.signedOcc mid.signedRoots mid.signedLeft mid.signedRight mid.sideCores mid.sideCoreRoots
    mid.cost mid.interacts mid.allowedLeft mid.allowedRight mid.minimum mid.corners mid.data

end BurnsideX.Proof
