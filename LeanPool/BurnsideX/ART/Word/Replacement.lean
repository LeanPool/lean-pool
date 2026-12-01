/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import LeanPool.BurnsideX.ART.Word.Powers

/-! # Free reduction under literal periodic replacement -/

@[expose] public section

namespace ART

/-- A positive number of cyclic periods can be replaced by any other positive
number in the same reduced fixed contexts. The first and last period protect
the two joins. -/
theorem isReduced_change_positive_repetition {α : Type*}
    (L a R : List (α × Bool)) (K N : ℕ) (hK : 0 < K) (hN : 0 < N)
    (hcyc : FreeGroup.IsCyclicallyReduced a)
    (hred : FreeGroup.IsReduced (L ++ (List.replicate K a).flatten ++ R)) :
    FreeGroup.IsReduced (L ++ (List.replicate N a).flatten ++ R) := by
  by_cases ha : a = []
  · simpa only [ha, List.flatten_replicate_nil, List.append_nil] using hred
  have hfirst : a <+: (List.replicate K a).flatten := by
    simpa only [List.replicate_one, List.flatten_singleton] using
      flatten_replicate_prefix a (show 1 ≤ K by omega)
  have hleft : L ++ a <:+: L ++ (List.replicate K a).flatten ++ R :=
    ((List.prefix_append_right_inj L).mpr hfirst).isInfix.trans List.infix_append_left
  have hlastword : (List.replicate K a).flatten =
      (List.replicate (K - 1) a).flatten ++ a := by
    calc
      _ = (List.replicate ((K - 1) + 1) a).flatten :=
        congrArg (fun t => (List.replicate t a).flatten) (by omega)
      _ = _ := by rw [List.replicate_succ', List.flatten_append, List.flatten_singleton]
  have hright : a ++ R <:+: L ++ (List.replicate K a).flatten ++ R := by
    refine ⟨L ++ (List.replicate (K - 1) a).flatten, [], ?_⟩
    rw [hlastword]
    simp only [List.append_nil, List.append_assoc]
  have hbase := FreeGroup.IsReduced.append_overlap (hred.infix hleft) (hred.infix hright) ha
  exact FreeGroup.IsReduced.append_flatten_replicate_append hcyc hbase (by omega : N ≠ 0)

/-- If the remaining proper-period prefix is nonempty, all whole periods
before it may be removed without creating cancellation. This includes the
source's omitted k=n, nonempty-remainder case of complement replacement. -/
theorem isReduced_erase_repetitions_before_prefix {α : Type*}
    (L a b R : List (α × Bool)) (K : ℕ) (hK : 0 < K)
    (hb : b <+: a) (hbne : b ≠ [])
    (hred : FreeGroup.IsReduced
      (L ++ (List.replicate K a).flatten ++ b ++ R)) :
    FreeGroup.IsReduced (L ++ b ++ R) := by
  have hfirst : a <+: (List.replicate K a).flatten := by
    simpa only [List.replicate_one, List.flatten_singleton] using
      flatten_replicate_prefix a (show 1 ≤ K by omega)
  obtain ⟨S, hS⟩ := hb.trans hfirst
  have hleft : L ++ b <:+: L ++ (List.replicate K a).flatten ++ b ++ R := by
    refine ⟨[], S ++ b ++ R, ?_⟩
    simp only [List.nil_append, ← hS, List.append_assoc]
  have hright : b ++ R <:+: L ++ (List.replicate K a).flatten ++ b ++ R := by
    exact ⟨L ++ (List.replicate K a).flatten, [],
      by simp only [List.append_nil, List.append_assoc]⟩
  exact FreeGroup.IsReduced.append_overlap (hred.infix hleft) (hred.infix hright) hbne

end ART
