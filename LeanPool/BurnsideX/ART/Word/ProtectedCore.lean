/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import LeanPool.BurnsideX.ART.Word.OccurrenceIntervals

/-! # A fixed central trace survives bounded changes at its ends -/

@[expose] public section

namespace ART

/-- A word of at least seventy-eight periods has a central trace of at
least sixteen periods after reserving thirty-one periods at each end. -/
theorem exists_protected_middle {α : Type*} (u : List α) (d : ℕ) (hlong : 78 * d ≤ u.length) :
    ∃ L v R : List α, u = L ++ v ++ R ∧ L.length = 31 * d ∧ R.length = 31 * d ∧
      16 * d ≤ v.length := by
  obtain ⟨L, v, R, hword, hL, hv⟩ := exists_literal_interval_decomposition u (31 * d) (u.length -
      31 * d)
    (by omega) (by omega)
  have hlen := congrArg List.length hword
  simp only [List.length_append] at hlen
  exact ⟨L, v, R, hword, hL, by omega, by omega⟩

/-- A shared prefix losing fewer than b letters on the right retains the
protected centre and its left context whenever b letters were reserved on
that right side. The new right context is constructed as a literal word. -/
theorem exists_protected_middle_after_shared_prefix {α : Type*}
    (u u' L v R x : List α) (b : ℕ) (hword : u = L ++ v ++ R)
    (hx : x <+: u) (hx' : x <+: u') (hloss : u.length < x.length + b) (hreserve : b ≤ R.length) :
    ∃ R' : List α, u' = L ++ v ++ R' := by
  have hlen := congrArg List.length hword
  simp only [List.length_append] at hlen
  have hp : L ++ v <+: u := ⟨R, hword.symm⟩
  have hinside : L ++ v <+: x := List.prefix_of_prefix_length_le hp hx
    (by simp only [List.length_append]; omega)
  obtain ⟨R', hR'⟩ := hinside.trans hx'
  exact ⟨R', hR'.symm⟩

/-- The left-side version retains the protected centre and its right
context in a shared suffix. It is independent of the replacement at the
opposite end, which is needed for two-neighbour coherence. -/
theorem exists_protected_middle_after_shared_suffix {α : Type*}
    (u u' L v R x : List α) (b : ℕ) (hword : u = L ++ v ++ R)
    (hx : x <:+ u) (hx' : x <:+ u') (hloss : u.length < x.length + b) (hreserve : b ≤ L.length) :
    ∃ L' : List α, u' = L' ++ v ++ R := by
  have hlen := congrArg List.length hword
  simp only [List.length_append] at hlen
  have hs : v ++ R <:+ u := ⟨L, by simpa only [List.append_assoc] using hword.symm⟩
  have hinside : v ++ R <:+ x := List.suffix_of_suffix_length_le hs hx
    (by simp only [List.length_append]; omega)
  obtain ⟨L', hL'⟩ := hinside.trans hx'
  exact ⟨L', by simpa only [List.append_assoc] using hL'.symm⟩

end ART
