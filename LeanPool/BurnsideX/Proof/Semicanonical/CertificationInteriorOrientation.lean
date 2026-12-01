/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationScanWords

/-! # The own orientation of an actual interior scan mark -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Two labels with the same original measure cannot have high rows in
opposite own orientations. The two strict 62-period variations and the
30-period complement budget meet exactly at the offset 77. -/
theorem rank_certification_high_rows_own_eq_of_equal_original_measure
    {m n N : ℕ} {lengths : Fin N → ℕ}
    {signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    (hTables : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)
    (i j : Fin N) (left own right left' own' right' : Bool)
    (hbase : cost i false false false = cost j false false false)
    (hhigh : (n : ℚ) / 2 + 77 < cost i left own right)
    (hhigh' : (n : ℚ) / 2 + 77 < cost j left' own' right') : own = own' := by
  cases own <;> cases own'
  · rfl
  · have hi := (hTables.diameter i false left right false false).1
    have hj := (hTables.diameter j false false false left' right').1
    have hbudget := (hTables.complement_budget j left' right').2
    linarith only [hbase, hhigh, hhigh', hi, hj, hbudget]
  · have hj := (hTables.diameter j false left' right' false false).1
    have hi := (hTables.diameter i false false false left right).1
    have hbudget := (hTables.complement_budget i left right).2
    linarith only [hbase, hhigh, hhigh', hi, hj, hbudget]
  · rfl

/-- Equal original measures at two ACTUAL interior labels force equal
selected own bits in the supplied physical scan. No equality of minimizing
frames, intermediate mask histories, or already transported signed bodies
is assumed. -/
theorem rank_certification_scan_interior_own_eq_of_equal_original_measure
    {m n r N : ℕ} {lengths : Fin N → ℕ}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    (hTables : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)
    {a t : ℕ} {ha : a + 1 < N} {own : Bool} {threshold : ℕ → ℚ}
    {g : ℕ → Bool} {mask : Finset (Fin N)} {W : FreeGroup (Fin m)}
    (hScan : RankCertificationScanWordHypotheses m n r N lengths words signedOcc signedRoots
      a t ha own threshold g mask W)
    (q q' : ℕ) (hq : 1 ≤ q) (hqt : q < t) (hq' : 1 ≤ q') (hqt' : q' < t)
    (hbase : cost ⟨a + q, by have := hScan.end_bound; omega⟩ false false false =
      cost ⟨a + q', by have := hScan.end_bound; omega⟩ false false false)
    (hthreshold : (n : ℚ) / 2 + 77 ≤ threshold q)
    (hthreshold' : (n : ℚ) / 2 + 77 ≤ threshold q') :
    g (a + q) = g (a + q') := by
  have hcross := (hScan.rows q hq hqt).2
  have hcross' := (hScan.rows q' hq' hqt').2
  have hrow := rank_certification_measure_after_next_choice_toggle hTables g
    ⟨a + q, by have := hScan.end_bound; omega⟩
    ⟨a + q + 1, by have := hScan.end_bound; omega⟩ rfl
  have hrow' := rank_certification_measure_after_next_choice_toggle hTables g
    ⟨a + q', by have := hScan.end_bound; omega⟩
    ⟨a + q' + 1, by have := hScan.end_bound; omega⟩ rfl
  rw [← hScan.mask_eq] at hrow hrow'
  rw [hrow] at hcross
  rw [hrow'] at hcross'
  exact rank_certification_high_rows_own_eq_of_equal_original_measure hTables
    ⟨a + q, by have := hScan.end_bound; omega⟩
    ⟨a + q', by have := hScan.end_bound; omega⟩
    (g (a + q - 1)) (g (a + q)) (!(g (a + q + 1)))
    (g (a + q' - 1)) (g (a + q')) (!(g (a + q' + 1)))
    hbase (hthreshold.trans_lt hcross) (hthreshold'.trans_lt hcross')

/-- Equal TWO right-neighbour corners force the same selected next bit
in continuing rows, and hence the same actual measure. This is the scalar
endpoint needed when the last original periodic mark is only a prefix
extension. It does not assert equality of signed bodies from those values. -/
theorem rank_certification_scan_next_eq_of_equal_right_corners
    {m n r N : ℕ} {lengths : Fin N → ℕ}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    (hTables : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)
    {a t : ℕ} {ha : a + 1 < N} {own : Bool} {threshold : ℕ → ℚ}
    {g : ℕ → Bool} {mask : Finset (Fin N)} {W : FreeGroup (Fin m)}
    (hScan : RankCertificationScanWordHypotheses m n r N lengths words signedOcc signedRoots
      a t ha own threshold g mask W)
    (q q' : ℕ) (hq : 1 ≤ q) (hqt : q < t) (hq' : 1 ≤ q') (hqt' : q' < t)
    (hcorners : ∀ right : Bool,
      cost ⟨a + q, by have := hScan.end_bound; omega⟩ (g (a + q - 1)) (g (a + q)) right =
      cost ⟨a + q', by have := hScan.end_bound; omega⟩ (g (a + q' - 1)) (g (a + q')) right) :
    g (a + q + 1) = g (a + q' + 1) ∧
      ((signedOcc mask ⟨a + q, by have := hScan.end_bound; omega⟩).2.1.length : ℚ) /
          lengths ⟨a + q, by have := hScan.end_bound; omega⟩ =
      ((signedOcc mask ⟨a + q', by have := hScan.end_bound; omega⟩).2.1.length : ℚ) /
          lengths ⟨a + q', by have := hScan.end_bound; omega⟩ := by
  have hcurrent := rank_certification_measure_of_choice hTables g
    ⟨a + q, by have := hScan.end_bound; omega⟩
  have hcurrent' := rank_certification_measure_of_choice hTables g
    ⟨a + q', by have := hScan.end_bound; omega⟩
  have hflip := rank_certification_measure_after_next_choice_toggle hTables g
    ⟨a + q, by have := hScan.end_bound; omega⟩
    ⟨a + q + 1, by have := hScan.end_bound; omega⟩ rfl
  have hflip' := rank_certification_measure_after_next_choice_toggle hTables g
    ⟨a + q', by have := hScan.end_bound; omega⟩
    ⟨a + q' + 1, by have := hScan.end_bound; omega⟩ rfl
  rw [← hScan.mask_eq] at hcurrent hcurrent' hflip hflip'
  have hrows := hScan.rows q hq hqt
  have hrows' := hScan.rows q' hq' hqt'
  dsimp only at hrows hrows'
  rw [hcurrent, hflip] at hrows
  rw [hcurrent', hflip'] at hrows'
  have hnext : g (a + q + 1) = g (a + q' + 1) := by
    have hfalse := hcorners false
    have htrue := hcorners true
    cases hb : g (a + q + 1) <;> cases hb' : g (a + q' + 1)
    · rfl
    · simp only [hb, hb', Bool.not_false, Bool.not_true] at hrows hrows'
      linarith only [hrows.1, hrows.2, hrows'.1, hrows'.2, hfalse, htrue]
    · simp only [hb, hb', Bool.not_false, Bool.not_true] at hrows hrows'
      linarith only [hrows.1, hrows.2, hrows'.1, hrows'.2, hfalse, htrue]
    · rfl
  refine ⟨hnext, ?_⟩
  rw [hcurrent, hcurrent', hnext]
  exact hcorners _

end BurnsideX.Proof
