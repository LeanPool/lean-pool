/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationRightColumnOrientation
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationInteriorOrientation
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationThresholdTrace
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationPartialWindowArithmetic
public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerOutputInterface

/-! # A periodic full-row window excludes continuation after a matching initial bit -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

section PeriodicWindow

variable {m n r N : ℕ} {E : Fin N → Fin N → Prop} {lengths : Fin N → ℕ}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    (hSigned : RankCertificationSignedFamilyHypotheses m n r N E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
    (hTables : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)
    {a t : ℕ} {ha : a + 1 < N} {own : Bool} {threshold : ℕ → ℚ}
    {g : ℕ → Bool} {mask : Finset (Fin N)} {W : FreeGroup (Fin m)}

include hTables in
/-- Matching full tables fix the high orientation at the integral floor. -/
theorem scan_own_eq_of_matching_tables
    (hScan : RankCertificationScanWordHypotheses m n r N lengths words signedOcc signedRoots
      a t ha own threshold g mask W)
    (q q' : ℕ) (hq : 1 ≤ q) (hqt : q < t) (hq' : 1 ≤ q') (hqt' : q' < t)
    (hrows : ∀ l o z,
      cost ⟨a + q, (Nat.add_lt_add_left hqt a).trans hScan.end_bound⟩ l o z =
        cost ⟨a + q', (Nat.add_lt_add_left hqt' a).trans hScan.end_bound⟩ l o z)
    (hn : 30 ≤ n)
    (hlo : ((n / 2 : ℕ) : ℚ) + 46 ≤ threshold q)
    (hlo' : ((n / 2 : ℕ) : ℚ) + 46 ≤ threshold q') :
    g (a + q) = g (a + q') := by
  let index (s : ℕ) (hs : s < t) : Fin N :=
    ⟨a + s, (Nat.add_lt_add_left hs a).trans hScan.end_bound⟩
  have high (s : ℕ) (hs : 1 ≤ s) (hst : s < t) : threshold s <
      cost (index s hst) (g (a + s - 1)) (g (a + s)) (!(g (a + s + 1))) := by
    have hcross := (hScan.rows s hs hst).2
    have hturned := rank_certification_measure_after_next_choice_toggle hTables g
      (index s hst)
      ⟨a + s + 1, (Nat.succ_le_of_lt (Nat.add_lt_add_left hst a)).trans_lt hScan.end_bound⟩ rfl
    rw [← hScan.mask_eq] at hturned
    exact hcross.trans_eq hturned
  exact high_integral_rows_own_eq_of_matching_tables hTables hn
    (index q hqt) (index q' hqt') _ _ _ _ _ _ hrows
    (hlo.trans_lt (high q hq hqt)) (hlo'.trans_lt (high q' hq' hqt'))

include hSigned hTables in
/-- A full-row translation window forces a forbidden overlap in the one
fixed binary threshold sequence. The initial left bit is supplied explicitly. -/
theorem no_periodic_scan_of_matching_tables
    (hn : 30 ≤ n) {lo : ℚ} (hlo : ((n / 2 : ℕ) : ℚ) + 46 ≤ lo)
    (hScan : RankCertificationScanWordHypotheses m n r N lengths words signedOcc signedRoots
      a t ha own (fun q => lo + if rankCertificationSequence q then 31 else 0) g mask W)
    (first period : ℕ) (hfirst : 1 ≤ first) (hperiod : 0 < period)
    (hinside : first + 2 * period < t)
    (hInitial : g (a + first - 1) = g (a + (first + period) - 1))
    (hRows : ∀ q (_ : first ≤ q) (hq' : q ≤ first + period), ∀ l o z,
      cost ⟨a + q, (full_row_window_index_bounds hScan.end_bound hinside hq').1⟩ l o z =
        cost ⟨a + (q + period),
          (full_row_window_index_bounds hScan.end_bound hinside hq').2⟩ l o z) : False := by
  have hFloor (q : ℕ) : ((n / 2 : ℕ) : ℚ) + 46 ≤
      lo + if rankCertificationSequence q then 31 else 0 := by
    apply hlo.trans
    apply le_add_of_nonneg_right
    cases rankCertificationSequence q
    · exact le_rfl
    · exact Nat.cast_nonneg 31
  have room (q : ℕ) (hq : q ≤ first + period) : q + period < t := by
    have h := Nat.add_le_add_right hq period
    have heq : first + period + period = first + 2 * period := by
      rw [Nat.add_assoc, Nat.two_mul]
    exact (h.trans_eq heq).trans_lt hinside
  have hOwn (q : ℕ) (hq : first ≤ q) (hq' : q ≤ first + period) :
      g (a + q) = g (a + (q + period)) :=
    scan_own_eq_of_matching_tables hTables hScan q (q + period)
      (hfirst.trans hq) ((Nat.le_add_right q period).trans_lt (room q hq'))
      ((hfirst.trans hq).trans (Nat.le_add_right q period)) (room q hq')
      (hRows q hq hq') hn (hFloor q) (hFloor (q + period))
  let values := fun q => if h : a + q < N then
    ((signedOcc mask ⟨a + q, h⟩).2.1.length : ℚ) / lengths ⟨a + q, h⟩ else 0
  have hvalues (q : ℕ) (_hq : 1 ≤ q) (hqt : q < t) : values q =
      ((signedOcc mask ⟨a + q, (Nat.add_lt_add_left hqt a).trans hScan.end_bound⟩).2.1.length : ℚ) /
        lengths ⟨a + q, (Nat.add_lt_add_left hqt a).trans hScan.end_bound⟩ := by
    exact dite_eq_left ((Nat.add_lt_add_left hqt a).trans hScan.end_bound)
  have hrepeat (j : ℕ) (hj : j ≤ period) :
      values (first + j) = values (first + period + j) := by
    let q := first + j
    have hq : first ≤ q := Nat.le_add_right first j
    have hq' : q ≤ first + period := Nat.add_le_add_left hj first
    have hq1 : 1 ≤ q := hfirst.trans hq
    have hqt : q < t := (Nat.le_add_right q period).trans_lt (room q hq')
    have hqp1 : 1 ≤ q + period := hq1.trans (Nat.le_add_right q period)
    have hqpt : q + period < t := room q hq'
    have hLeft : g (a + q - 1) = g (a + (q + period) - 1) := by
      by_cases hf : q = first
      · simpa only [hf] using hInitial
      · have hpred : first ≤ q - 1 :=
          Nat.le_sub_one_of_lt (lt_of_le_of_ne hq (Ne.symm hf))
        have hh := hOwn (q - 1) hpred ((Nat.sub_le q 1).trans hq')
        have hleft : a + (q - 1) = a + q - 1 := (Nat.add_sub_assoc hq1 a).symm
        have hright : a + (q - 1 + period) = a + (q + period) - 1 := by
          rw [← Nat.sub_add_comm hq1]
          exact (Nat.add_sub_assoc hqp1 a).symm
        rw [hleft, hright] at hh
        exact hh
    have hmeasure := (rank_certification_scan_next_eq_of_equal_right_corners hTables hScan
      q (q + period) hq1 hqt hqp1 hqpt (fun z => by
        rw [← hLeft, ← hOwn q hq hq']
        exact hRows q hq hq' _ _ z)).2
    have heq : first + period + j = q + period := Nat.add_right_comm first period j
    rw [heq]
    change values q = values (q + period)
    rw [hvalues q hq1 hqt, hvalues (q + period) hqp1 hqpt]
    exact hmeasure
  have hoverlap := rank_certification_threshold_overlap_of_repeated_interior_values hSigned hTables
    hScan values hvalues first period hfirst hinside hrepeat
  obtain ⟨j, hj, hne⟩ := rankCertificationSequence_spec exists_overlapFree_binary first period
      hperiod
  exact hne (hoverlap j hj)

end PeriodicWindow

end BurnsideX.Proof
