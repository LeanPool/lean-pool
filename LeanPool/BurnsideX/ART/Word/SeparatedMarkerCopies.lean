/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import LeanPool.BurnsideX.ART.Word.Powers

/-! # Actual marker cuts in copies twelve and fourteen -/

@[expose] public section

namespace ART

/-- An occurrence ending before a fixed suffix boundary has that entire
suffix in its actual right context. -/
theorem exists_tail_cut_after_prefix_boundary {α : Type*}
    (beforeBoundary suffix L u R : List α)
    (hOccurrence : beforeBoundary ++ suffix = L ++ u ++ R)
    (hEnd : L.length + u.length ≤ beforeBoundary.length) :
    ∃ before : List α, R = before ++ suffix := by
  have hSuffix : suffix <:+ beforeBoundary ++ suffix := List.suffix_append beforeBoundary suffix
  have hR : R <:+ beforeBoundary ++ suffix :=
    ⟨L ++ u, by simpa only [List.append_assoc] using hOccurrence.symm⟩
  have hLength : suffix.length ≤ R.length := by
    have hlen := congrArg List.length hOccurrence
    simp only [List.length_append] at hlen
    omega
  obtain ⟨before, hbefore⟩ := List.suffix_of_suffix_length_le hSuffix hR hLength
  exact ⟨before, hbefore.symm⟩

/-- Marker ends in copies twelve and fourteen are separated by an actual
periodic factor of exactly two ambient periods, at the same phase. -/
theorem separated_marker_span_in_three_copies {α : Type*}
    (a P guard Q : List α) (hSplit : a = P ++ guard ++ Q) :
    Q ++ a ++ P ++ guard <:+: (List.replicate 3 a).flatten ∧
      (Q ++ a ++ P ++ guard).length = 2 * a.length := by
  constructor
  · refine ⟨P ++ guard, Q, ?_⟩
    simp only [hSplit, List.replicate_succ, List.replicate_zero, List.flatten_cons,
      List.flatten_nil, List.append_nil, List.append_assoc]
  · have hlen := congrArg List.length hSplit
    simp only [List.length_append] at hlen ⊢
    omega

/-- The two actual marker occurrences and the final outside tail, without
assuming that either marker is an eligible maximal label. -/
theorem separated_marker_cuts_at_offset {α : Type*}
    (a P guard Q L R : List α) (offset k : ℕ) (hSplit : a = P ++ guard ++ Q) :
    L ++ (List.replicate (offset + 3 + k) a).flatten ++ R =
      (L ++ (List.replicate offset a).flatten ++ P) ++ guard ++
        (Q ++ a ++ P) ++ guard ++ (Q ++ (List.replicate k a).flatten ++ R) ∧
    L ++ (List.replicate (offset + 3 + k) a).flatten ++ R =
      (L ++ (List.replicate (offset + 2) a).flatten ++ P) ++ guard ++
        (Q ++ (List.replicate k a).flatten ++ R) := by
  have hThree : (List.replicate (offset + 3 + k) a).flatten =
      (List.replicate offset a).flatten ++ (List.replicate 3 a).flatten ++
        (List.replicate k a).flatten := by
    conv_lhs => rw [show offset + 3 + k = (offset + 3) + k by omega]
    rw [List.replicate_add, List.flatten_append, List.replicate_add, List.flatten_append]
  have hOne : (List.replicate (offset + 3 + k) a).flatten =
      (List.replicate (offset + 2) a).flatten ++ a ++ (List.replicate k a).flatten := by
    conv_lhs => rw [show offset + 3 + k = ((offset + 2) + 1) + k by omega]
    rw [List.replicate_add, List.flatten_append, List.replicate_add, List.flatten_append,
      List.replicate_one, List.flatten_singleton]
  constructor
  · rw [hThree]
    simp only [hSplit, List.replicate_succ, List.replicate_zero, List.flatten_cons,
      List.flatten_nil, List.append_nil, List.append_assoc]
  · rw [hOne]
    simp only [hSplit, List.append_assoc]

/-- Preserve the original twelfth/fourteenth-copy cuts. -/
theorem separated_marker_cuts_at_twelve_fourteen {α : Type*}
    (a P guard Q L R : List α) (k : ℕ) (hSplit : a = P ++ guard ++ Q) :
    L ++ (List.replicate (15 + k) a).flatten ++ R =
      (L ++ (List.replicate 12 a).flatten ++ P) ++ guard ++
        (Q ++ a ++ P) ++ guard ++ (Q ++ (List.replicate k a).flatten ++ R) ∧
    L ++ (List.replicate (15 + k) a).flatten ++ R =
      (L ++ (List.replicate 14 a).flatten ++ P) ++ guard ++
        (Q ++ (List.replicate k a).flatten ++ R) := by
  exact separated_marker_cuts_at_offset a P guard Q L R 12 k hSplit

end ART
