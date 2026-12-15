/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import Mathlib.Data.List.Infix
public import Lean.Elab.Tactic.Omega

/-!
# Word: Boundaries

Part of the phase-one ART formalization. See `Infinitude.md` for obligations
and source correspondence.
-/

@[expose] public section

namespace ART

/-- If a suffix correction avoids the final block of a word, it starts after
the preceding prefix. This isolates the word-combinatorial boundary argument. -/
theorem isPrefix_of_suffix_avoids {α : Type*} (u v p d : List α)
    (h : u ++ v = p ++ d) (hno : ¬v <:+: d) : u <+: p := by
  have hp : p <+: u ++ v := ⟨d, h.symm⟩
  apply List.prefix_of_prefix_length_le (List.prefix_append u v) hp
  by_contra hlen
  have hlenall := congrArg List.length h
  simp only [List.length_append] at hlenall
  have hvlen : v.length ≤ d.length := by omega
  have hd : d <:+ u ++ v := ⟨p, h.symm⟩
  exact hno (List.suffix_of_suffix_length_le (List.suffix_append u v) hd hvlen).isInfix

/-- A middle correction beginning before a protected block cannot consume that
whole block when it avoids the block. The remaining suffix therefore survives. -/
theorem isSuffix_of_middle_avoids {α : Type*} (U v T P D q : List α)
    (h : U ++ v ++ T = P ++ D ++ q) (hP : P.length ≤ U.length)
    (hno : ¬v <:+: D) : T <:+ q := by
  have hq : q <:+ U ++ v ++ T := ⟨P ++ D, h.symm⟩
  have hT : T <:+ U ++ v ++ T := List.suffix_append _ _
  by_cases hlen : T.length ≤ q.length
  · exact List.suffix_of_suffix_length_le hT hq hlen
  · have hPword : P <+: U ++ v ++ T := ⟨D ++ q, by simpa only [List.append_assoc] using h.symm⟩
    have hUword : U <+: U ++ v ++ T := ⟨v ++ T, by simp only [List.append_assoc]⟩
    obtain ⟨L, hL⟩ := List.prefix_of_prefix_length_le hPword hUword hP
    obtain ⟨R, hR⟩ := List.suffix_of_suffix_length_le hq hT (le_of_not_ge hlen)
    have heq : P ++ (L ++ v ++ R) ++ q = P ++ D ++ q := by
      simpa only [← hL, ← hR, List.append_assoc] using h
    have hD : L ++ v ++ R = D :=
      List.append_cancel_left (List.append_cancel_right heq)
    exact False.elim (hno ⟨L, R, hD⟩)

end ART
