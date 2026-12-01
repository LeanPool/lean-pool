/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import Mathlib.Combinatorics.Colex
public import Mathlib.Data.List.Shortlex
public import Mathlib.Order.Prod.Lex.Basic

/-! # Existing order interfaces for the winner comparison

The paper's first-difference rule is the reverse of colex on the dual word
order. The word order itself is mathlib's shortlex relation, realized by the
existing lexicographically ordered pair of length and word. No new global
word order or finite-set comparison is implemented here.
-/

@[expose] public section

namespace ART

open Colex
open scoped symmDiff

/-- A concrete left-side distinguishing key smaller than every right-side
distinguishing key forces the actual least difference to belong to the left. -/
theorem least_symmDiff_mem_left_of_strict_witness {α : Type*} [LinearOrder α] [DecidableEq α]
    (s t : Finset α) (key : α)
    (hleast : IsLeast (↑(s ∆ t) : Set α) key)
    (hwitness : ∃ w, w ∈ s ∧ w ∉ t ∧ ∀ v, v ∈ t → v ∉ s → w < v) :
    key ∈ s := by
  obtain ⟨w, hws, hwt, hlt⟩ := hwitness
  rcases Finset.mem_symmDiff.mp hleast.1 with hleft | hright
  · exact hleft.1
  · have hkw : key ≤ w := hleast.2 (Finset.mem_symmDiff.mpr (Or.inl ⟨hws, hwt⟩))
    exact False.elim ((not_lt_of_ge hkw) (hlt key hright.1 hright.2))

/-- Distinct finite sets have exactly one least element of their symmetric
difference. This uses the existing finite minimum and its `IsLeast` law. -/
theorem exists_unique_least_symmDiff {α : Type*} [LinearOrder α]
    (s t : Finset α) (hne : s ≠ t) :
    ∃! a, IsLeast (↑(s ∆ t) : Set α) a := by
  have hnonempty : (s ∆ t).Nonempty := Finset.symmDiff_nonempty.mpr hne
  refine ⟨(s ∆ t).min' hnonempty, Finset.isLeast_min' _ _, ?_⟩
  intro a ha
  exact ha.unique (Finset.isLeast_min' _ _)

end ART
