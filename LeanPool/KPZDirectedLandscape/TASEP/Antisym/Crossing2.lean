/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Antisym.Crossing
import Mathlib.Data.Nat.Find

/-!
# Selection of the first crossing

Minimize the row of a failed comparison, then minimize its column in that row.
-/

@[expose] public section

namespace KPZDirectedLandscape.TASEP

theorem existsUnique_array_first_crossing_at {N : ℕ} (A : ParticleArray N)
    (h : ∃ s, array_fails_at A s) : ∃! s, array_first_crossing_at A s := by
  classical
  have hr : ∃ r : ℕ, ∃ s : ArrayCrossingSite N, s.row.val = r ∧ array_fails_at A s := by
    obtain ⟨s, hs⟩ := h
    exact ⟨s.row.val, s, rfl, hs⟩
  have hc : ∃ c : ℕ, ∃ s : ArrayCrossingSite N,
      s.row.val = Nat.find hr ∧ s.col.val = c ∧ array_fails_at A s := by
    obtain ⟨s, hs, hf⟩ := Nat.find_spec hr
    exact ⟨s.col.val, s, hs, rfl, hf⟩
  obtain ⟨s, hsrow, hscol, hsfail⟩ := Nat.find_spec hc
  refine ⟨s, ⟨hsfail, ?_⟩, fun t ht => array_first_crossing_at_unique ht ?_⟩
  · intro t hts ht
    rcases hts with hrow | ⟨hrow, hcol⟩
    · exact Nat.find_min hr (hsrow ▸ hrow) ⟨t, rfl, ht⟩
    · exact Nat.find_min hc (hscol ▸ hcol) ⟨t, hrow ▸ hsrow, rfl, ht⟩
  · refine ⟨hsfail, ?_⟩
    intro u hus hu
    rcases hus with hrow | ⟨hrow, hcol⟩
    · exact Nat.find_min hr (hsrow ▸ hrow) ⟨u, rfl, hu⟩
    · exact Nat.find_min hc (hscol ▸ hcol) ⟨u, hrow ▸ hsrow, rfl, hu⟩

/-- The unique earliest failed comparison. -/
noncomputable def arrayFirstCrossing {N : ℕ} (A : ParticleArray N)
    (h : ∃ s, array_fails_at A s) : ArrayCrossingSite N :=
  Classical.choose (existsUnique_array_first_crossing_at A h)

theorem array_first_crossing_at_firstCrossing {N : ℕ} (A : ParticleArray N)
    (h : ∃ s, array_fails_at A s) : array_first_crossing_at A (arrayFirstCrossing A h) :=
  (Classical.choose_spec (existsUnique_array_first_crossing_at A h)).1

end KPZDirectedLandscape.TASEP
