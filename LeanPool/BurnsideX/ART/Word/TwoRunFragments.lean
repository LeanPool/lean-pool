/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import LeanPool.BurnsideX.ART.Word.PowerBlockBounds

/-! # Literal factors of two adjacent constant runs -/

@[expose] public section

namespace ART

/-- A factor of a constant run is the same constant repeated at its
actual length, including an empty factor. -/
theorem eq_replicate_of_infix_constant_run {α : Type*} {u : List α} {K : ℕ} {c : α}
    (h : u <:+: List.replicate K c) : u = List.replicate u.length c := by
  apply List.eq_replicate_iff.mpr
  exact ⟨rfl, fun x hx => (List.mem_replicate.mp (h.subset hx)).2⟩

/-- Cropping at either end of two runs preserves their order. This does
not merge adjacent old correcting sides or declare their union free. -/
theorem exists_two_runs_of_infix_two_runs {α : Type*} (u : List α)
    (c d : α) (K L : ℕ) (h : u <:+: List.replicate K c ++ List.replicate L d) :
    ∃ I J : ℕ, u = List.replicate I c ++ List.replicate J d := by
  rcases List.infix_append_iff_ne_nil.mp h with hleft | hright | hcross
  · exact ⟨u.length, 0, by
      simpa only [List.replicate_zero, List.append_nil] using
        eq_replicate_of_infix_constant_run hleft⟩
  · exact ⟨0, u.length, by
      simpa only [List.replicate_zero, List.nil_append] using
        eq_replicate_of_infix_constant_run hright⟩
  · obtain ⟨v, w, _, _, hsplit, hv, hw⟩ := hcross
    exact ⟨v.length, w.length, by
      rw [hsplit, eq_replicate_of_infix_constant_run hv.isInfix,
        eq_replicate_of_infix_constant_run hw.isInfix]
      simp only [List.length_replicate]⟩

end ART
