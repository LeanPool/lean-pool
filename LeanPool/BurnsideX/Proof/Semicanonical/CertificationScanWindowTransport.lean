/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationScanWords

/-! # Actual certification scans transported across a positioned label window -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Copy the SAME finite scan choices to a corresponding actual family
window. All target canonical words, signed sides and toggles are supplied by
the actual target signed family. Equal local rows transfer the initial tie
rule, every continuing crossing, the terminal comparison and its low value.
The geometric construction of the corresponding rows/window is separate. -/
theorem exists_rank_certification_scan_on_matching_row_window_of_rows
    {m n r N M : ℕ}
    {lengths : Fin N → ℕ} {words : Finset (Fin N) → FreeGroup (Fin m)}
    {occ : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {roots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    (hTables : RankCertificationMeasureTablesHypotheses m n N lengths occ cost)
    {otherE : Fin M → Fin M → Prop} {otherLengths : Fin M → ℕ}
    {otherWords : Finset (Fin M) → FreeGroup (Fin m)}
    {otherFamilyOcc otherOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {otherFamilyRoots otherRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m)}
    {otherLeft otherRight : Finset (Fin M) → Fin M → List (Fin m × Bool)}
    {otherCores : Fin M → Bool → List (Fin m × Bool)}
    {otherCoreRoots : Fin M → Bool → FreeGroup (Fin m)}
    {otherCost : Fin M → Bool → Bool → Bool → ℚ}
    (hOther : RankCertificationSignedFamilyHypotheses m n r M otherE otherLengths otherWords
      otherFamilyOcc otherFamilyRoots otherOcc otherRoots otherLeft otherRight otherCores
          otherCoreRoots)
    (hOtherTables : RankCertificationMeasureTablesHypotheses m n M otherLengths otherOcc otherCost)
    (a b t : ℕ) (ha : a + 1 < N) (hb : b + 1 < M) (own : Bool) (threshold : ℕ → ℚ)
    (g : ℕ → Bool) (mask : Finset (Fin N)) (W : FreeGroup (Fin m))
    (hScan : RankCertificationScanWordHypotheses m n r N lengths words occ roots
      a t ha own threshold g mask W)
    (hEnd : b + t < M)
    (hRows : ∀ q, (hq : 1 ≤ q) → (hqt : q ≤ t) → ∀ l side right,
      otherCost ⟨b + q, by omega⟩ l side right =
        cost ⟨a + q, by have := hScan.end_bound; omega⟩ l side right) :
    ∃ g' : ℕ → Bool, ∃ mask' : Finset (Fin M), ∃ W' : FreeGroup (Fin m),
      RankCertificationScanWordHypotheses m n r M otherLengths otherWords otherOcc otherRoots
        b t hb own threshold g' mask' W' ∧
      (∀ q, q ≤ t + 1 → g' (b + q) = g (a + q)) ∧
      ((otherOcc mask' ⟨b + t, hEnd⟩).2.1.length : ℚ) /
          (otherLengths ⟨b + t, hEnd⟩ : ℚ) =
        ((occ mask ⟨a + t, hScan.end_bound⟩).2.1.length : ℚ) /
          (lengths ⟨a + t, hScan.end_bound⟩ : ℚ) := by
  classical
  let g' := fun p => if b ≤ p ∧ p ≤ b + t then g (a + (p - b)) else false
  let mask' := Finset.univ.filter (fun i : Fin M => g' i.val = true)
  have hcopy (q : ℕ) (hq : q ≤ t + 1) : g' (b + q) = g (a + q) := by
    by_cases hqt : q ≤ t
    · simp only [g', ite_eq_left (show b ≤ b + q ∧ b + q ≤ b + t by omega), Nat.add_sub_cancel_left]
    · have hfalse := hScan.after (a + q) (by omega)
      simp only [g', ite_eq_right (show ¬(b ≤ b + q ∧ b + q ≤ b + t) by omega), hfalse]
  have hbits (q : ℕ) (hq : 1 ≤ q) (hqt : q ≤ t) :
      g' (b + q - 1) = g (a + q - 1) ∧ g' (b + q) = g (a + q) ∧
        g' (b + q + 1) = g (a + q + 1) := by
    refine ⟨?_, hcopy q (by omega), ?_⟩
    · simpa only [show b + q - 1 = b + (q - 1) by omega,
        show a + q - 1 = a + (q - 1) by omega] using hcopy (q - 1) (by omega)
    · simpa only [Nat.add_assoc] using hcopy (q + 1) (by omega)
  have hmeasure (q : ℕ) (hq : 1 ≤ q) (hqt : q ≤ t) :
      ((otherOcc mask' ⟨b + q, by omega⟩).2.1.length : ℚ) /
          (otherLengths ⟨b + q, by omega⟩ : ℚ) =
        ((occ mask ⟨a + q, by have := hScan.end_bound; omega⟩).2.1.length : ℚ) /
          (lengths ⟨a + q, by have := hScan.end_bound; omega⟩ : ℚ) := by
    have hnew := rank_certification_measure_of_choice hOtherTables g' ⟨b + q, by omega⟩
    have hold := rank_certification_measure_of_choice hTables g ⟨a + q,
        by have := hScan.end_bound; omega⟩
    rw [← hScan.mask_eq] at hold
    rw [hRows q hq hqt, (hbits q hq hqt).1, (hbits q hq hqt).2.1, (hbits q hq hqt).2.2] at hnew
    exact hnew.trans hold.symm
  have hnextMeasure (q : ℕ) (hq : 1 ≤ q) (hqt : q ≤ t)
      (hnextOld : a + q + 1 < N) (hnextNew : b + q + 1 < M) :
      ((otherOcc (if (⟨b + q + 1, hnextNew⟩ : Fin M) ∈ mask'
          then mask'.erase ⟨b + q + 1, hnextNew⟩ else insert ⟨b + q + 1, hnextNew⟩ mask')
        ⟨b + q, by omega⟩).2.1.length : ℚ) / (otherLengths ⟨b + q, by omega⟩ : ℚ) =
      ((occ (if (⟨a + q + 1, hnextOld⟩ : Fin N) ∈ mask
          then mask.erase ⟨a + q + 1, hnextOld⟩ else insert ⟨a + q + 1, hnextOld⟩ mask)
        ⟨a + q, by omega⟩).2.1.length : ℚ) / (lengths ⟨a + q, by omega⟩ : ℚ) := by
    have hnew := rank_certification_measure_after_next_choice_toggle hOtherTables g'
      ⟨b + q, by omega⟩ ⟨b + q + 1, hnextNew⟩ rfl
    have hold := rank_certification_measure_after_next_choice_toggle hTables g
      ⟨a + q, by omega⟩ ⟨a + q + 1, hnextOld⟩ rfl
    dsimp only at hnew hold
    rw [← hScan.mask_eq] at hold
    rw [hRows q hq hqt, (hbits q hq hqt).1, (hbits q hq hqt).2.1, (hbits q hq hqt).2.2] at hnew
    exact hnew.trans hold.symm
  have hpreviousMeasure :
      ((otherOcc (if (⟨b, by omega⟩ : Fin M) ∈ mask' then mask'.erase ⟨b, by omega⟩
          else insert ⟨b, by omega⟩ mask') ⟨b + 1, hb⟩).2.1.length : ℚ) /
          (otherLengths ⟨b + 1, hb⟩ : ℚ) =
      ((occ (if (⟨a, by omega⟩ : Fin N) ∈ mask then mask.erase ⟨a, by omega⟩
          else insert ⟨a, by omega⟩ mask) ⟨a + 1, ha⟩).2.1.length : ℚ) /
          (lengths ⟨a + 1, ha⟩ : ℚ) := by
    have hnew := rank_certification_measure_after_previous_choice_toggle hOtherTables g'
      ⟨b, by omega⟩ ⟨b + 1, hb⟩ rfl
    have hold := rank_certification_measure_after_previous_choice_toggle hTables g
      ⟨a, by omega⟩ ⟨a + 1, ha⟩ rfl
    dsimp only at hnew hold
    rw [← hScan.mask_eq] at hold
    have hzero : g' b = g a := by simpa only [Nat.add_zero] using hcopy 0 (by omega)
    rw [hRows 1 (by omega) hScan.end_pos, hzero, hcopy 1 (by omega)] at hnew
    have hnext := (hbits 1 (by omega) hScan.end_pos).2.2
    rw [hnext] at hnew
    exact hnew.trans hold.symm
  have hTargetScan : RankCertificationScanWordHypotheses m n r M otherLengths otherWords otherOcc
      otherRoots
      b t hb own threshold g' mask' (otherWords mask') := by
    refine {
      end_pos := hScan.end_pos
      end_bound := hEnd
      first := (hcopy 1 (by have := hScan.end_pos; omega)).trans hScan.first
      before := ?_
      after := ?_
      mask_eq := rfl
      word_eq := rfl
      canonical := (hOther.side mask' ⟨b + 1, hb⟩).canonical
      ordered := hOther.ordered mask'
      toggle := ?_
      initial := ?_
      rows := ?_
      terminal := ?_ }
    · intro p hp
      simp only [g', ite_eq_right (show ¬(b ≤ p ∧ p ≤ b + t) by omega)]
    · intro p hp
      simp only [g', ite_eq_right (show ¬(b ≤ p ∧ p ≤ b + t) by omega)]
    · intro i
      have h := rank_certification_choice_update_is_turn hOther g' i
      dsimp only at h
      rw [choice_mask_update_toggle g' i] at h
      exact h
    · dsimp only
      rw [hmeasure 1 (by omega) hScan.end_pos, hpreviousMeasure]
      have hinitial := hScan.initial
      dsimp only at hinitial
      exact ⟨hinitial.1, fun heq => by
        have hanchor := hinitial.2 heq
        simpa only [Nat.add_zero] using (hcopy 0 (by omega)).trans hanchor⟩
    · intro q hq hqt
      dsimp only
      rw [hmeasure q hq hqt.le, hnextMeasure q hq hqt.le (by have := hScan.end_bound; omega)
          (by omega)]
      exact hScan.rows q hq hqt
    · intro hnextNew
      dsimp only
      rw [hmeasure t hScan.end_pos le_rfl]
      by_cases hnextOld : a + t + 1 < N
      · rw [hnextMeasure t hScan.end_pos le_rfl hnextOld hnextNew]
        exact hScan.terminal hnextOld
      · have hnone : ∀ i : Fin N, ¬(⟨a + t, hScan.end_bound⟩ : Fin N) ⋖ i := by
          intro i hi
          have hstep := Nat.covBy_iff_add_one_eq.mp (Fin.covBy_iff.mp hi)
          change a + t + 1 = i.val at hstep
          have hbound := i.isLt
          omega
        have hflat := hTables.right_boundary ⟨a + t, hScan.end_bound⟩ hnone
          (g (a + t - 1)) (g (a + t))
        have hnew := rank_certification_measure_after_next_choice_toggle hOtherTables g'
          ⟨b + t, hEnd⟩ ⟨b + t + 1, hnextNew⟩ rfl
        dsimp only at hnew
        rw [hRows t hScan.end_pos le_rfl, (hbits t hScan.end_pos le_rfl).1,
          (hbits t hScan.end_pos le_rfl).2.1, (hbits t hScan.end_pos le_rfl).2.2] at hnew
        have hold := rank_certification_measure_of_choice hTables g ⟨a + t, hScan.end_bound⟩
        rw [← hScan.mask_eq] at hold
        have hlast := hScan.after (a + t + 1) (by omega)
        rw [hlast, Bool.not_false] at hnew
        rw [hlast] at hold
        rw [hnew, hold, hflat]
  exact ⟨g', mask', otherWords mask', hTargetScan, hcopy, hmeasure t hScan.end_pos le_rfl⟩

/-- Retain the original boundary-matching interface as a projection. The
stronger row theorem also handles a missing terminal neighbour directly. -/
theorem exists_rank_certification_scan_on_matching_row_window
    {m n r N M : ℕ}
    {lengths : Fin N → ℕ} {words : Finset (Fin N) → FreeGroup (Fin m)}
    {occ : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {roots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    (hTables : RankCertificationMeasureTablesHypotheses m n N lengths occ cost)
    {otherE : Fin M → Fin M → Prop} {otherLengths : Fin M → ℕ}
    {otherWords : Finset (Fin M) → FreeGroup (Fin m)}
    {otherFamilyOcc otherOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {otherFamilyRoots otherRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m)}
    {otherLeft otherRight : Finset (Fin M) → Fin M → List (Fin m × Bool)}
    {otherCores : Fin M → Bool → List (Fin m × Bool)}
    {otherCoreRoots : Fin M → Bool → FreeGroup (Fin m)}
    {otherCost : Fin M → Bool → Bool → Bool → ℚ}
    (hOther : RankCertificationSignedFamilyHypotheses m n r M otherE otherLengths otherWords
      otherFamilyOcc otherFamilyRoots otherOcc otherRoots otherLeft otherRight otherCores
          otherCoreRoots)
    (hOtherTables : RankCertificationMeasureTablesHypotheses m n M otherLengths otherOcc otherCost)
    (a b t : ℕ) (ha : a + 1 < N) (hb : b + 1 < M) (own : Bool) (threshold : ℕ → ℚ)
    (g : ℕ → Bool) (mask : Finset (Fin N)) (W : FreeGroup (Fin m))
    (hScan : RankCertificationScanWordHypotheses m n r N lengths words occ roots
      a t ha own threshold g mask W)
    (hEnd : b + t < M) (hNext : (a + t + 1 < N) ↔ (b + t + 1 < M))
    (hRows : ∀ q, (hq : 1 ≤ q) → (hqt : q ≤ t) → ∀ l side right,
      otherCost ⟨b + q, by omega⟩ l side right =
        cost ⟨a + q, by have := hScan.end_bound; omega⟩ l side right) :
    ∃ g' : ℕ → Bool, ∃ mask' : Finset (Fin M), ∃ W' : FreeGroup (Fin m),
      RankCertificationScanWordHypotheses m n r M otherLengths otherWords otherOcc otherRoots
        b t hb own threshold g' mask' W' ∧
      (∀ q, q ≤ t + 1 → g' (b + q) = g (a + q)) ∧
      ((otherOcc mask' ⟨b + t, hEnd⟩).2.1.length : ℚ) /
          (otherLengths ⟨b + t, hEnd⟩ : ℚ) =
        ((occ mask ⟨a + t, hScan.end_bound⟩).2.1.length : ℚ) /
          (lengths ⟨a + t, hScan.end_bound⟩ : ℚ) := by
  obtain ⟨_, _⟩ := hNext
  exact exists_rank_certification_scan_on_matching_row_window_of_rows
    hTables hOther hOtherTables a b t ha hb own threshold g mask W hScan hEnd hRows

end BurnsideX.Proof
