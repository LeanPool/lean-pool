/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import Mathlib.Data.List.Infix

/-! # Factors of a word with two alternating pieces -/

@[expose] public section

namespace BurnsideX.Proof

/-- A factor of repeated copies of `X ++ Y` either contains each whole piece
or is contained in one of the two possible three-piece windows. -/
theorem infix_replicate_two_piece_cases {α : Type*} (X Y u : List α) (N : ℕ)
    (hu : u <:+: (List.replicate N (X ++ Y)).flatten) :
    (X <:+: u ∧ Y <:+: u) ∨ u <:+: X ++ Y ++ X ∨ u <:+: Y ++ X ++ Y := by
  induction N with
  | zero =>
    have hnil : u = [] := List.infix_nil.mp hu
    exact Or.inr (Or.inl (hnil ▸ List.nil_infix))
  | succ N ih =>
    rw [List.replicate_succ, List.flatten_cons] at hu
    rcases List.infix_append_iff.mp hu with hfirst | hrest | ⟨s, t, rfl, hs, ht⟩
    · exact Or.inr (Or.inl (hfirst.trans List.infix_append_left))
    · exact ih hrest
    · have hnext : t <+: X ++ Y ∨ X ++ Y <+: t := by
        cases N with
        | zero => exact Or.inl (List.prefix_nil.mp ht ▸ List.nil_prefix)
        | succ n =>
          rw [List.replicate_succ, List.flatten_cons] at ht
          exact List.prefix_or_prefix_of_prefix ht (List.prefix_append _ _)
      rcases hnext with htNext | hfull
      · rcases List.suffix_or_suffix_of_suffix hs (List.suffix_append X Y) with hsY | hYs
        · apply Or.inr ∘ Or.inr
          rw [List.append_assoc]
          exact List.infix_append_iff.mpr (Or.inr (Or.inr ⟨s, t, rfl, hsY, htNext⟩))
        · rcases List.prefix_or_prefix_of_prefix htNext (List.prefix_append X Y) with htX | hXt
          · exact Or.inr (Or.inl (List.infix_append_iff.mpr
              (Or.inr (Or.inr ⟨s, t, rfl, hs, htX⟩))))
          · exact Or.inl ⟨hXt.isInfix.trans List.infix_append_right,
              hYs.isInfix.trans List.infix_append_left⟩
      · have hwhole : X ++ Y <:+: s ++ t := hfull.isInfix.trans List.infix_append_right
        exact Or.inl ⟨List.infix_append_left.trans hwhole, List.infix_append_right.trans hwhole⟩

end BurnsideX.Proof
