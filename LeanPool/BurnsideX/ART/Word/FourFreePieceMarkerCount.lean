/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import LeanPool.BurnsideX.ART.Word.PeriodicMarkerBoundary
public import LeanPool.BurnsideX.ART.Word.OccurrenceContainment

/-! # Four separately marker-free pieces have only three marker-breaking cuts -/

@[expose] public section

namespace ART

/-- Actual disjoint same-phase markers must cross a cut when none of the
four literal pieces contains the marker. The existing cut-count results
charge at most one strict crossing to each of the three cuts. -/
theorem periodic_marker_count_le_three_of_four_free_pieces {α : Type*}
    (word marker A B C D : List α) (N start step : ℕ)
    (hlen : marker.length ≤ step) (hword : word = A ++ B ++ C ++ D)
    (hmarkers : ∀ k, k < N → ∃ L R : List α,
      word = L ++ marker ++ R ∧ L.length = start + k * step)
    (hfree : ∀ F ∈ [A, B, C, D], ¬marker <:+: F) : N ≤ 3 := by
  classical
  have hzero (P F R : List α) (hcut : word = P ++ F ++ R)
      (hF : ¬marker <:+: F) :
      ((Finset.range N).filter (fun k => P.length ≤ start + k * step ∧
        start + k * step + marker.length ≤ P.length + F.length)).card = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.filter_eq_empty_iff.mpr
    intro k hk hBounds
    obtain ⟨L, S, hL, hstart⟩ := hmarkers k (Finset.mem_range.mp hk)
    apply hF
    exact isInfix_of_literal_interval_containment word L marker S P F R hL hcut
      (by rw [hstart]; exact hBounds.1) (by rw [hstart]; exact hBounds.2)
  have hfull : (Finset.range N).filter (fun k => 0 ≤ start + k * step ∧
      start + k * step + marker.length ≤ word.length) = Finset.range N := by
    apply Finset.filter_eq_self.mpr
    intro k hk
    obtain ⟨L, R, hL, hstart⟩ := hmarkers k (Finset.mem_range.mp hk)
    have hLength := congrArg List.length hL
    simp only [List.length_append, hstart] at hLength
    exact ⟨Nat.zero_le _, by omega⟩
  have hA := hzero [] A (B ++ C ++ D)
    (by simpa only [List.nil_append, List.append_assoc] using hword) (hfree A (by simp))
  have hB := hzero A B (C ++ D)
    (by simpa only [List.append_assoc] using hword) (hfree B (by simp))
  have hC := hzero (A ++ B) C D
    (by simpa only [List.append_assoc] using hword) (hfree C (by simp))
  have hD := hzero (A ++ B ++ C) D []
    (by simpa only [List.append_nil, List.append_assoc] using hword) (hfree D (by simp))
  have hthree := periodic_marker_count_three_parts_le N start step marker.length 0
    A.length (A.length + B.length) (A.length + B.length + C.length) hlen
  have hwhole := periodic_marker_count_across_cut_le N start step marker.length 0
    (A.length + B.length + C.length) word.length hlen
  rw [hfull, Finset.card_range] at hwhole
  have hLength := congrArg List.length hword
  simp only [List.length_append] at hLength
  rw [hLength] at hwhole
  simp only [List.length_nil, List.length_append, Nat.zero_add,
    Nat.add_assoc] at hA hB hC hD hthree hwhole
  omega

end ART
