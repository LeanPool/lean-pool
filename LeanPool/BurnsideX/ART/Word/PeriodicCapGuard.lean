/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import LeanPool.BurnsideX.ART.Word.PowerRemainder
public import LeanPool.BurnsideX.ART.Word.Powers
public import LeanPool.BurnsideX.ART.Word.OccurrenceContainment

/-! # A fixed sixteen-period guard strictly between two short periodic caps -/

@[expose] public section

namespace ART

/-- The original >=78-period side has a fixed sixteen-period guard after
thirty-one periods, with at least thirty-one periods still reserved on its
right. This guard can be prescribed in ProtectedCorrespondence independently
of any protected core chosen by a complete certification run. -/
theorem exists_fixed_original_periodic_guard {α : Type*}
    (c u : List α) (K : ℕ) (hperiod : u <+: (List.replicate K c).flatten)
    (hlong : 78 * c.length ≤ u.length) :
    ∃ Q : List α, u = (List.replicate 31 c).flatten ++
      (List.replicate 16 c).flatten ++ Q ∧ 31 * c.length ≤ Q.length := by
  have hprefix : (List.replicate 47 c).flatten <+: u := by
    apply List.prefix_of_prefix_length_le
      (flatten_replicate_prefix c (show 47 ≤ 47 + K by omega))
      (hperiod.trans (flatten_replicate_prefix c (show K ≤ 47 + K by omega)))
    rw [PowerRemainder.length_flatten_replicate]
    omega
  obtain ⟨Q, hQ⟩ := hprefix
  have hsplit : (List.replicate 47 c).flatten =
      (List.replicate 31 c).flatten ++ (List.replicate 16 c).flatten := by
    rw [← List.flatten_append, ← List.replicate_add]
  have hword : u = (List.replicate 31 c).flatten ++
      (List.replicate 16 c).flatten ++ Q := by rw [← hQ, hsplit]
  have hlen := congrArg List.length hword
  simp only [List.length_append, PowerRemainder.length_flatten_replicate] at hlen
  exact ⟨Q, hword, by omega⟩
end ART
