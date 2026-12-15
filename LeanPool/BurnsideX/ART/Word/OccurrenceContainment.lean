/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import Mathlib.Data.List.Infix
public import Lean.Elab.Tactic.Omega

/-! # Containment of literal occurrence intervals -/

@[expose] public section

namespace ART

/-- Inclusion of the two endpoint intervals gives a literal infix, retaining
the positions even if the same word occurs elsewhere in the ambient list. -/
theorem isInfix_of_literal_interval_containment {α : Type*}
    (w L u R L' v R' : List α)
    (hword : w = L ++ u ++ R) (hword' : w = L' ++ v ++ R')
    (hstart : L'.length ≤ L.length)
    (hend : L.length + u.length ≤ L'.length + v.length) : u <:+: v := by
  have hp : L <+: w := ⟨u ++ R, by simpa only [List.append_assoc] using hword.symm⟩
  have hp' : L' <+: w := ⟨v ++ R', by simpa only [List.append_assoc] using hword'.symm⟩
  obtain ⟨P, hP⟩ := List.prefix_of_prefix_length_le hp' hp hstart
  have htail : P ++ u ++ R = v ++ R' := by
    apply List.append_cancel_left (as := L')
    simpa only [← hP, List.append_assoc] using hword.symm.trans hword'
  have hPlen := congrArg List.length hP
  simp only [List.length_append] at hPlen
  have hPu : P ++ u <+: v ++ R' := ⟨R, htail⟩
  have hPuv := List.prefix_of_prefix_length_le hPu (List.prefix_append v R') (by
    simp only [List.length_append]
    omega)
  exact List.infix_append_right.trans hPuv.isInfix

/-- An enclosing interval has literal left and right added pieces, with the
two ambient contexts split at the same positions. -/
theorem exists_pieces_of_literal_interval_containment {α : Type*}
    (w L u R L' v R' : List α)
    (hword : w = L ++ u ++ R) (hword' : w = L' ++ v ++ R')
    (hstart : L'.length ≤ L.length)
    (hend : L.length + u.length ≤ L'.length + v.length) :
    ∃ v₁ v₂ : List α, L = L' ++ v₁ ∧ R = v₂ ++ R' ∧ v = v₁ ++ u ++ v₂ := by
  have hL : L <+: w := ⟨u ++ R, by simpa only [List.append_assoc] using hword.symm⟩
  have hL' : L' <+: w := ⟨v ++ R', by simpa only [List.append_assoc] using hword'.symm⟩
  obtain ⟨v₁, hv₁⟩ := List.prefix_of_prefix_length_le hL' hL hstart
  have hR : R <:+ w := ⟨L ++ u, hword.symm⟩
  have hR' : R' <:+ w := ⟨L' ++ v, hword'.symm⟩
  have htotal := congrArg List.length (hword.symm.trans hword')
  simp only [List.length_append] at htotal
  obtain ⟨v₂, hv₂⟩ := List.suffix_of_suffix_length_le hR' hR (by omega)
  refine ⟨v₁, v₂, hv₁.symm, hv₂.symm, ?_⟩
  apply List.append_cancel_right (bs := R')
  apply List.append_cancel_left (as := L')
  simpa only [← hv₁, ← hv₂, List.append_assoc] using hword'.symm.trans hword

end ART
