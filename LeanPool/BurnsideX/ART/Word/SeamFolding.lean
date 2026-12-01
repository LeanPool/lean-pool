/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import LeanPool.BurnsideX.ART.Word.CommonPrefixRemainders
public import LeanPool.BurnsideX.ART.Word.OccurrenceContainment

/-! # Literal folds located inside a comparison seam -/

@[expose] public section

namespace ART

/-- A common-prefix fold of the raw and output middles leaves the raw
residual inside the comparison middle. The two endpoint bounds keep the
comparison prefix out of the retained suffix and its suffix inside the
cancelled tail. -/
theorem exists_prefix_fold_in_comparison_middle {α : Type*}
    (p u x v q i f j : List α)
    (hraw : p ++ u ++ x = i ++ f ++ j)
    (hi : i <+: p ++ v ++ q) (hile : i.length ≤ p.length + v.length)
    (hjle : j.length ≤ x.length) :
    ∃ w d e : List α, u = w ++ d ∧ v = w ++ e ∧ d <:+: f := by
  obtain ⟨w, d, e, hu, hv, htail⟩ := exists_common_prefix_remainders u v
  refine ⟨w, d, e, hu, hv, ?_⟩
  rcases htail with hd | he | ⟨a, b, U, V, hab, hd, he⟩
  · rw [hd]
    exact List.nil_infix
  · have hstart : i.length ≤ (p ++ w).length := by
      have hlen := congrArg List.length hv
      simp only [he, List.append_nil] at hlen
      simp only [List.length_append]
      omega
    have hword : p ++ u ++ x = (p ++ w) ++ d ++ x := by
      rw [hu]
      simp only [List.append_assoc]
    have hend : (p ++ w).length + d.length ≤ i.length + f.length := by
      have hlen := congrArg List.length hraw
      have hulen := congrArg List.length hu
      simp only [List.length_append] at hlen hulen ⊢
      omega
    exact isInfix_of_literal_interval_containment (p ++ u ++ x) (p ++ w) d x
      i f j hword hraw hstart hend
  · have hip : i <+: p ++ u ++ x := ⟨f ++ j, by
      simpa only [List.append_assoc] using hraw.symm⟩
    have hstart : i.length ≤ (p ++ w).length :=
      common_prefix_length_le_of_first_difference (p ++ u ++ x) (p ++ v ++ q)
        (p ++ w) (U ++ x) (V ++ q) a b hab
        (by rw [hu, hd]; simp only [List.append_assoc, List.cons_append])
        (by rw [hv, he]; simp only [List.append_assoc, List.cons_append]) i hip hi
    have hword : p ++ u ++ x = (p ++ w) ++ d ++ x := by
      rw [hu]
      simp only [List.append_assoc]
    have hend : (p ++ w).length + d.length ≤ i.length + f.length := by
      have hlen := congrArg List.length hraw
      have hulen := congrArg List.length hu
      simp only [List.length_append] at hlen hulen ⊢
      omega
    exact isInfix_of_literal_interval_containment (p ++ u ++ x) (p ++ w) d x
      i f j hword hraw hstart hend

/-- The common-suffix version of the same literal comparison. Reversal
transports both cuts, rather than merely the value of the middle word. -/
theorem exists_suffix_fold_in_comparison_middle {α : Type*}
    (x u q p v i f j : List α)
    (hraw : x ++ u ++ q = i ++ f ++ j)
    (hj : j <:+ p ++ v ++ q) (hjle : j.length ≤ v.length + q.length)
    (hile : i.length ≤ x.length) :
    ∃ w d e : List α, u = d ++ w ∧ v = e ++ w ∧ d <:+: f := by
  obtain ⟨w, d, e, hu, hv, hdf⟩ := exists_prefix_fold_in_comparison_middle
    q.reverse u.reverse x.reverse v.reverse p.reverse j.reverse f.reverse i.reverse
    (by simpa only [List.reverse_append, List.append_assoc] using congrArg List.reverse hraw)
    (by simpa only [List.reverse_append, List.append_assoc] using List.reverse_prefix.mpr hj)
    (by simpa only [List.length_reverse, Nat.add_comm] using hjle)
    (by simpa only [List.length_reverse] using hile)
  refine ⟨w.reverse, d.reverse, e.reverse, ?_, ?_, ?_⟩
  · simpa only [List.reverse_append, List.reverse_reverse] using congrArg List.reverse hu
  · simpa only [List.reverse_append, List.reverse_reverse] using congrArg List.reverse hv
  · obtain ⟨L, R, hword⟩ := hdf
    exact ⟨R.reverse, L.reverse, by
      simpa only [List.reverse_append, List.reverse_reverse, List.append_assoc] using
        congrArg List.reverse hword⟩

end ART
