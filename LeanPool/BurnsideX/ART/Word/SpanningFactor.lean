/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import Mathlib.Data.List.Infix
public import Lean.Elab.Tactic.Omega

/-! # A factor meeting both ends of a displayed middle -/

@[expose] public section

namespace ART

/-- A factor that is contained in neither one-sided window must contain
the whole middle word. No uniqueness of its occurrence is required. -/
theorem middle_infix_of_not_infix_one_sided {α : Type*} (u D M E : List α)
    (hu : u <:+: D ++ M ++ E) (hleft : ¬u <:+: D ++ M)
    (hright : ¬u <:+: M ++ E) : M <:+: u := by
  rcases List.infix_append_iff.mp hu with hDM | hE | ⟨x, y, hword, hx, hy⟩
  · exact False.elim (hleft hDM)
  · exact False.elim (hright (hE.trans List.infix_append_right))
  · by_cases hlen : M.length ≤ x.length
    · have hMx := List.suffix_of_suffix_length_le (List.suffix_append D M) hx hlen
      rw [hword]
      exact hMx.isInfix.trans List.infix_append_left
    · have hxM := List.suffix_of_suffix_length_le hx (List.suffix_append D M) (by omega)
      obtain ⟨P, hP⟩ := hxM
      obtain ⟨Q, hQ⟩ := hy
      apply False.elim
      apply hright
      refine ⟨P, Q, ?_⟩
      rw [← hP, ← hQ, hword]
      simp only [List.append_assoc]

end ART
