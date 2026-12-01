/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import LeanPool.BurnsideX.ART.Word.OccurrenceContainment
public import LeanPool.BurnsideX.ART.Word.OccurrenceIntervals
public import LeanPool.BurnsideX.ART.Word.PeriodicPrefixes

/-! # A long common factor forced by two free correcting prefixes -/

@[expose] public section

namespace ART

/-- If two long periodic bodies have correcting prefixes avoiding the
opposite fifteenth powers, their starts differ by less than fifteen periods.
They therefore share a whole period at their ACTUAL positions. The statement
does not infer equal positions merely from equal periodic words. -/
theorem exists_period_length_shared_factor_of_free_prefixes {α : Type*}
    (a b D u R E v S : List α) (K J : ℕ)
    (hword : D ++ u ++ R = E ++ v ++ S)
    (hu : u <+: (List.replicate K a).flatten)
    (hv : v <+: (List.replicate J b).flatten)
    (hperiod : b.length = a.length)
    (hlongu : 16 * a.length ≤ u.length) (hlongv : 16 * a.length ≤ v.length)
    (hE : ¬(List.replicate 15 a).flatten <:+: E)
    (hD : ¬(List.replicate 15 b).flatten <:+: D) :
    ∃ z : List α, z <:+: u ∧ z <:+: v ∧ a.length ≤ z.length := by
  have hpreu : (List.replicate 15 a).flatten <+: u := by
    apply List.prefix_of_prefix_length_le
      (flatten_replicate_prefix a (by omega : 15 ≤ K + 15))
      (hu.trans (flatten_replicate_prefix a (by omega : K ≤ K + 15)))
    simp only [List.length_flatten, List.map_replicate, List.sum_replicate,
      nsmul_eq_mul, Nat.cast_id]
    omega
  have hprev : (List.replicate 15 b).flatten <+: v := by
    apply List.prefix_of_prefix_length_le
      (flatten_replicate_prefix b (by omega : 15 ≤ J + 15))
      (hv.trans (flatten_replicate_prefix b (by omega : J ≤ J + 15)))
    simp only [List.length_flatten, List.map_replicate, List.sum_replicate,
      nsmul_eq_mul, Nat.cast_id, hperiod]
    omega
  have hDpre : D <+: D ++ u ++ R :=
    ⟨u ++ R, by simp only [List.append_assoc]⟩
  have hEpre : E <+: D ++ u ++ R :=
    ⟨v ++ S, by simpa only [List.append_assoc] using hword.symm⟩
  have hright : E.length < D.length + 15 * a.length := by
    by_contra hnot
    have hpre : D ++ (List.replicate 15 a).flatten <+: D ++ u ++ R := by
      obtain ⟨tail, htail⟩ := hpreu
      refine ⟨tail ++ R, ?_⟩
      simp only [← htail, List.append_assoc]
    have hinside := List.prefix_of_prefix_length_le hpre hEpre (by
      simp only [List.length_append, List.length_flatten, List.map_replicate,
        List.sum_replicate, nsmul_eq_mul, Nat.cast_id]
      omega)
    exact hE (List.infix_append_right.trans hinside.isInfix)
  have hleft : D.length < E.length + 15 * a.length := by
    by_contra hnot
    have hpre : E ++ (List.replicate 15 b).flatten <+: D ++ u ++ R := by
      obtain ⟨tail, htail⟩ := hprev
      refine ⟨tail ++ S, ?_⟩
      simpa only [← htail, List.append_assoc] using hword.symm
    have hinside := List.prefix_of_prefix_length_le hpre hDpre (by
      simp only [List.length_append, List.length_flatten, List.map_replicate,
        List.sum_replicate, nsmul_eq_mul, Nat.cast_id, hperiod]
      omega)
    exact hD (List.infix_append_right.trans hinside.isInfix)
  let start := max D.length E.length
  have htotal := congrArg List.length hword
  simp only [List.length_append] at htotal
  obtain ⟨P, z, Q, hz, hP, hzlen⟩ := exists_literal_interval_decomposition
    (D ++ u ++ R) start (start + a.length) (by omega)
      (by simp only [List.length_append]; dsimp only [start]; omega)
  refine ⟨z, ?_, ?_, by omega⟩
  · exact isInfix_of_literal_interval_containment (D ++ u ++ R) P z Q D u R
      hz rfl (by dsimp only [start] at hP; omega)
        (by dsimp only [start] at hP hzlen; omega)
  · exact isInfix_of_literal_interval_containment (D ++ u ++ R) P z Q E v S
      hz hword (by dsimp only [start] at hP; omega)
        (by dsimp only [start] at hP hzlen; omega)

end ART
