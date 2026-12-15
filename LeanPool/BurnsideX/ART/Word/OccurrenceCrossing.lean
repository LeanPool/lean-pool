/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import LeanPool.BurnsideX.ART.Word.OccurrenceContainment

/-! # Literal pieces of two crossing occurrence intervals -/

@[expose] public section

namespace ART

/-- Ordered starts and ends of overlapping intervals give the usual three
pieces s,c,t, where c is the actual positioned overlap. -/
theorem exists_pieces_of_crossing_literal_intervals {α : Type*}
    (w L₁ u₁ R₁ L₂ u₂ R₂ : List α)
    (hword₁ : w = L₁ ++ u₁ ++ R₁) (hword₂ : w = L₂ ++ u₂ ++ R₂)
    (hstart : L₁.length ≤ L₂.length)
    (hend : L₁.length + u₁.length ≤ L₂.length + u₂.length)
    (hoverlap : L₂.length ≤ L₁.length + u₁.length) :
    ∃ s c t : List α, L₂ = L₁ ++ s ∧ u₁ = s ++ c ∧ u₂ = c ++ t ∧ R₁ = t ++ R₂ := by
  have hL₁ : L₁ <+: w := ⟨u₁ ++ R₁, by simpa only [List.append_assoc] using hword₁.symm⟩
  have hL₂ : L₂ <+: w := ⟨u₂ ++ R₂, by simpa only [List.append_assoc] using hword₂.symm⟩
  obtain ⟨s, hs⟩ := List.prefix_of_prefix_length_le hL₁ hL₂ hstart
  have hR₁ : R₁ <:+ w := ⟨L₁ ++ u₁, hword₁.symm⟩
  have hR₂ : R₂ <:+ w := ⟨L₂ ++ u₂, hword₂.symm⟩
  have htotal := congrArg List.length (hword₁.symm.trans hword₂)
  simp only [List.length_append] at htotal
  obtain ⟨t, ht⟩ := List.suffix_of_suffix_length_le hR₂ hR₁ (by omega)
  have hmiddle : u₁ ++ t = s ++ u₂ := by
    apply List.append_cancel_right (bs := R₂)
    apply List.append_cancel_left (as := L₁)
    simpa only [← hs, ← ht, List.append_assoc] using hword₁.symm.trans hword₂
  have hslen := congrArg List.length hs
  simp only [List.length_append] at hslen
  have hsu : s <+: u₁ := List.prefix_of_prefix_length_le
    (show s <+: u₁ ++ t from ⟨u₂, hmiddle.symm⟩) (List.prefix_append u₁ t) (by omega)
  obtain ⟨c, hc⟩ := hsu
  have hct : c ++ t = u₂ := by
    apply List.append_cancel_left (as := s)
    simpa only [← hc, List.append_assoc] using hmiddle
  exact ⟨s, c, t, hs.symm, hc.symm, hct.symm, ht.symm⟩

end ART
