/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.ART.Semicanonical.CertificationMarginalTruncation
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationScanRealization
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationScanWordUnique

/-! # Actual scan transport after removing a marginal terminal label -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

theorem exists_rank_certification_scan_before_marginal_terminal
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
    (ht : 2 ≤ t) (hEnd : b + (t - 1) < M)
    (hRows : ∀ q, (hq : 1 ≤ q) → (hqt : q < t - 1) → ∀ l side right,
      otherCost ⟨b + q, by omega⟩ l side right =
        cost ⟨a + q, by have := hScan.end_bound; omega⟩ l side right)
    (hBoundary : ∀ l side right,
      otherCost ⟨b + (t - 1), hEnd⟩ l side right =
        cost ⟨a + (t - 1), by have := hScan.end_bound; omega⟩ l side false)
    (hMarginal : ∀ l right,
      cost ⟨a + t, hScan.end_bound⟩ l false right ≤ threshold t ∧
        threshold t < cost ⟨a + t, hScan.end_bound⟩ l true right) :
    ∃ g' : ℕ → Bool, ∃ mask' : Finset (Fin M), ∃ W' : FreeGroup (Fin m),
      ∃ hNew : RankCertificationScanWordHypotheses m n r M otherLengths otherWords otherOcc
          otherRoots
        b (t - 1) hb own threshold g' mask' W',
      (((otherOcc mask' ⟨b + (t - 1), hNew.end_bound⟩).2.1.length : ℚ) /
          (otherLengths ⟨b + (t - 1), hNew.end_bound⟩ : ℚ) ≤ threshold (t - 1) ↔
        ((occ mask ⟨a + t, hScan.end_bound⟩).2.1.length : ℚ) /
          (lengths ⟨a + t, hScan.end_bound⟩ : ℚ) ≤ threshold t) := by
  classical
  let c := fun q l side right =>
    if hq : a + q < N then cost ⟨a + q, hq⟩ l side right else 0
  let d := fun q l side right =>
    if hq : b + q < M then otherCost ⟨b + q, hq⟩ l side right else 0
  let relative := fun q => g (a + q)
  have hc (q : ℕ) (hq : a + q < N) (l side right : Bool) :
      c q l side right = cost ⟨a + q, hq⟩ l side right := by
    simp only [c, dite_eq_left hq]
  have hd (q : ℕ) (hq : b + q < M) (l side right : Bool) :
      d q l side right = otherCost ⟨b + q, hq⟩ l side right := by
    simp only [d, dite_eq_left hq]
  obtain ⟨hOldRows, _hOldTerminal, hOldInitial⟩ :=
    rank_certification_scan_word_history_conditions hTables hScan c hc
  have hInitial : ∀ right,
      c 1 (relative 0) (relative 1) right ≤ c 1 (!(relative 0)) (relative 1) right ∧
        (c 1 (relative 0) (relative 1) right = c 1 (!(relative 0)) (relative 1) right →
          relative 0 = false) := by
    have hSample : c 1 (relative 0) (relative 1) (g (a + 2)) ≤
          c 1 (!(relative 0)) (relative 1) (g (a + 2)) ∧
        (c 1 (relative 0) (relative 1) (g (a + 2)) =
          c 1 (!(relative 0)) (relative 1) (g (a + 2)) → relative 0 = false) := by
      simpa only [relative, Nat.add_zero, hScan.first] using hOldInitial
    obtain ⟨selected, hSelected, _⟩ := exists_unique_orientation_of_rational_rectangle
      (fun l right => c 1 l (relative 1) right)
      (by simpa only [hc 1 ha] using hTables.rectangle ⟨a + 1, ha⟩ (relative 1))
    obtain ⟨_, _, hUnique⟩ := exists_unique_nondecreasing_toggle_choice
      (fun l => c 1 l (relative 1) (g (a + 2)))
    have hSame : relative 0 = selected :=
      (hUnique (relative 0) hSample).trans (hUnique selected (hSelected (g (a + 2)))).symm
    intro right
    simpa only [hSame] using hSelected right
  have hRelativeRows : ∀ q, 1 ≤ q → q < t →
      c q (relative (q - 1)) (relative q) (relative (q + 1)) ≤ threshold q ∧
        threshold q < c q (relative (q - 1)) (relative q) (!(relative (q + 1))) := by
    intro q hq hqt
    simpa only [relative, show a + (q - 1) = a + q - 1 by omega,
      show a + (q + 1) = a + q + 1 by omega] using hOldRows q hq hqt
  obtain ⟨short, hKeep, _hAfter, hInitialShort, hRowsShort, hStatus⟩ :=
    exists_threshold_scan_prefix_after_marginal_terminal c d threshold relative t ht hInitial
        hRelativeRows
      (by
        intro q hq hqt l side right
        rw [hd q (by omega), hc q (by have := hScan.end_bound; omega)]
        exact hRows q hq hqt l side right)
      (by
        intro l side right
        rw [hd (t - 1) hEnd, hc (t - 1) (by have := hScan.end_bound; omega)]
        exact hBoundary l side right)
      (by
        intro l right
        simpa only [hc t hScan.end_bound] using hMarginal l right)
  let g' := fun p => if b ≤ p ∧ p ≤ b + (t - 1) then short (p - b) else false
  let mask' := Finset.univ.filter (fun i : Fin M => g' i.val = true)
  have hCopy (q : ℕ) (hq : q ≤ t - 1) : g' (b + q) = short q := by
    simp only [g', ite_eq_left (show b ≤ b + q ∧ b + q ≤ b + (t - 1) by omega),
      Nat.add_sub_cancel_left]
  have hShortFirst : short 1 = own := by
    rw [hKeep 1 (by omega)]
    exact hScan.first
  have hBefore : ∀ p, p < b → g' p = false := by
    intro p hp
    simp only [g', ite_eq_right (show ¬(b ≤ p ∧ p ≤ b + (t - 1)) by omega)]
  have hAfter : ∀ p, b + (t - 1) < p → g' p = false := by
    intro p hp
    simp only [g', ite_eq_right (show ¬(b ≤ p ∧ p ≤ b + (t - 1)) by omega)]
  have hNew := rank_certification_scan_word_of_choice_rows hOther hOtherTables
    b hb own threshold (t - 1) (by omega) hEnd g'
    ((hCopy 1 (by omega)).trans hShortFirst) hBefore hAfter
    (by
      rw [show g' b = short 0 by simpa only [Nat.add_zero] using hCopy 0 (by omega)]
      simpa only [hd 1 hb, hShortFirst] using hInitialShort (g' (b + 2)))
    (by
      intro q hq hqt
      rw [show b + q - 1 = b + (q - 1) by omega,
        show b + q + 1 = b + (q + 1) by omega,
        hCopy (q - 1) (by omega), hCopy q (by omega), hCopy (q + 1) (by omega)]
      simpa only [hd q (by omega)] using hRowsShort q hq hqt)
    (by
      intro _
      rw [hBoundary _ _ false, hBoundary _ _ true])
  refine ⟨g', mask', otherWords mask', hNew, ?_⟩
  rw [rank_certification_measure_of_choice hOtherTables g',
    show b + (t - 1) - 1 = b + (t - 1 - 1) by omega,
    hCopy (t - 1 - 1) (by omega), hCopy (t - 1) le_rfl,
    hAfter (b + (t - 1) + 1) (by omega)]
  have hOldMeasure := rank_certification_measure_of_choice hTables g ⟨a + t, hScan.end_bound⟩
  rw [← hScan.mask_eq, hScan.after (a + t + 1) (by omega)] at hOldMeasure
  rw [hOldMeasure]
  simpa only [hd (t - 1) hEnd, hc t hScan.end_bound, relative,
    show a + (t - 1) = a + t - 1 by omega] using hStatus false

end BurnsideX.Proof
