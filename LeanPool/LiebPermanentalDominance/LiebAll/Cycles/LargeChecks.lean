/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.LargeTests
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.LargeChecks.Orders529To636
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.LargeChecks.Orders637To744
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.LargeChecks.Orders745To852
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.LargeChecks.Orders853To960

/-! # Checking the relaxed hook estimate through order 960 -/

public section

namespace LiebAll.Cycles.Shape

theorem largeTest_eq_true {n h : ℕ} (hl : 529 ≤ n) (hu : n ≤ 960)
    (hh : 12 ≤ h) (hs : h * h ≤ n) : largeTest n h = true := by
  have h31 : h < 31 := by
    by_contra! h'
    have := (Nat.mul_le_mul h' h').trans hs
    omega
  by_cases h529 : n < 547
  · exact largeChunk_sound checked529 (by omega) (by omega) hh h31
  by_cases h547 : n < 565
  · exact largeChunk_sound checked547 (by omega) (by omega) hh h31
  by_cases h565 : n < 583
  · exact largeChunk_sound checked565 (by omega) (by omega) hh h31
  by_cases h583 : n < 601
  · exact largeChunk_sound checked583 (by omega) (by omega) hh h31
  by_cases h601 : n < 619
  · exact largeChunk_sound checked601 (by omega) (by omega) hh h31
  by_cases h619 : n < 637
  · exact largeChunk_sound checked619 (by omega) (by omega) hh h31
  by_cases h637 : n < 655
  · exact largeChunk_sound checked637 (by omega) (by omega) hh h31
  by_cases h655 : n < 673
  · exact largeChunk_sound checked655 (by omega) (by omega) hh h31
  by_cases h673 : n < 691
  · exact largeChunk_sound checked673 (by omega) (by omega) hh h31
  by_cases h691 : n < 709
  · exact largeChunk_sound checked691 (by omega) (by omega) hh h31
  by_cases h709 : n < 727
  · exact largeChunk_sound checked709 (by omega) (by omega) hh h31
  by_cases h727 : n < 745
  · exact largeChunk_sound checked727 (by omega) (by omega) hh h31
  by_cases h745 : n < 763
  · exact largeChunk_sound checked745 (by omega) (by omega) hh h31
  by_cases h763 : n < 781
  · exact largeChunk_sound checked763 (by omega) (by omega) hh h31
  by_cases h781 : n < 799
  · exact largeChunk_sound checked781 (by omega) (by omega) hh h31
  by_cases h799 : n < 817
  · exact largeChunk_sound checked799 (by omega) (by omega) hh h31
  by_cases h817 : n < 835
  · exact largeChunk_sound checked817 (by omega) (by omega) hh h31
  by_cases h835 : n < 853
  · exact largeChunk_sound checked835 (by omega) (by omega) hh h31
  by_cases h853 : n < 871
  · exact largeChunk_sound checked853 (by omega) (by omega) hh h31
  by_cases h871 : n < 889
  · exact largeChunk_sound checked871 (by omega) (by omega) hh h31
  by_cases h889 : n < 907
  · exact largeChunk_sound checked889 (by omega) (by omega) hh h31
  by_cases h907 : n < 925
  · exact largeChunk_sound checked907 (by omega) (by omega) hh h31
  by_cases h925 : n < 943
  · exact largeChunk_sound checked925 (by omega) (by omega) hh h31
  exact largeChunk_sound checked943 (by omega) (by omega) hh h31

end LiebAll.Cycles.Shape
