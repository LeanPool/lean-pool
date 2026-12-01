/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationScanRealization
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationScanWordUnique

/-! # Copy an actual scan to a closed terminal row

Only proper rows must agree at all corners. The last row needs agreement at
its original right bit and flatness in the target. This preserves the exact
terminal measure, including HIGH outcomes; no eligibility correspondence is
asserted by this transport result.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

theorem exists_rank_certification_scan_on_closed_terminal_row_window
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
    (hRows : ∀ q, (hq : 1 ≤ q) → (hqt : q < t) → ∀ l side right,
      otherCost ⟨b + q, by omega⟩ l side right =
        cost ⟨a + q, by have := hScan.end_bound; omega⟩ l side right)
    (hLastFalse : ∀ l side,
      otherCost ⟨b + t, hEnd⟩ l side false =
        cost ⟨a + t, hScan.end_bound⟩ l side false)
    (hLastFlat : ∀ l side right,
      otherCost ⟨b + t, hEnd⟩ l side right =
        otherCost ⟨b + t, hEnd⟩ l side false) :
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
  let c := fun q l side right =>
    if hq : a + q < N then cost ⟨a + q, hq⟩ l side right else 0
  have hc (q : ℕ) (hq : a + q < N) (l side right : Bool) :
      c q l side right = cost ⟨a + q, hq⟩ l side right := by
    simp only [c, dite_eq_left hq]
  obtain ⟨hOldRows, _hOldTerminal, hOldInitial⟩ :=
    rank_certification_scan_word_history_conditions hTables hScan c hc
  have hFirst (l side : Bool) :
      otherCost ⟨b + 1, hb⟩ l side (g' (b + 2)) =
        cost ⟨a + 1, ha⟩ l side (g (a + 2)) := by
    rw [hcopy 2 (by have := hScan.end_pos; omega)]
    by_cases ht : 1 < t
    · exact hRows 1 (by omega) ht l side _
    · have ht : t = 1 := by have := hScan.end_pos; omega
      have hFalse := hScan.after (a + 2) (by omega)
      rw [hFalse]
      simpa only [ht] using hLastFalse l side
  have hNewScan := rank_certification_scan_word_of_choice_rows hOther hOtherTables
    b hb own threshold t hScan.end_pos hEnd g'
    ((hcopy 1 (by have := hScan.end_pos; omega)).trans hScan.first)
    (fun p hp => by simp only [g', ite_eq_right (show ¬(b ≤ p ∧ p ≤ b + t) by omega)])
    (fun p hp => by simp only [g', ite_eq_right (show ¬(b ≤ p ∧ p ≤ b + t) by omega)])
    (by
      rw [show g' b = g a by simpa only [Nat.add_zero] using hcopy 0 (by omega), hFirst, hFirst]
      simpa only [hc 1 ha] using hOldInitial)
    (by
      intro q hq hqt
      rw [show b + q - 1 = b + (q - 1) by omega,
        show b + q + 1 = b + (q + 1) by omega,
        hcopy (q - 1) (by omega), hcopy q (by omega), hcopy (q + 1) (by omega),
        hRows q hq hqt, hRows q hq hqt]
      simpa only [hc q (by have := hScan.end_bound; omega),
        show a + (q - 1) = a + q - 1 by omega,
        show a + (q + 1) = a + q + 1 by omega] using hOldRows q hq hqt)
    (by
      intro _
      rw [hLastFlat _ _ true])
  refine ⟨g', mask', otherWords mask', hNewScan, hcopy, ?_⟩
  rw [rank_certification_measure_of_choice hOtherTables g',
    show b + t - 1 = b + (t - 1) by have := hScan.end_pos; omega,
    show b + t + 1 = b + (t + 1) by omega,
    hcopy (t - 1) (by omega), hcopy t (by omega), hcopy (t + 1) (by omega),
    hScan.after (a + (t + 1)) (by omega), hLastFalse]
  have hMeasure := rank_certification_measure_of_choice hTables g ⟨a + t, hScan.end_bound⟩
  rw [← hScan.mask_eq, show a + t + 1 = a + (t + 1) by omega,
    hScan.after (a + (t + 1)) (by omega)] at hMeasure
  simpa only [show a + (t - 1) = a + t - 1 by have := hScan.end_pos; omega] using hMeasure.symm

end BurnsideX.Proof
