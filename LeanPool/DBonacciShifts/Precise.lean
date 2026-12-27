/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.DBonacciShifts.Late
public import LeanPool.DBonacciShifts.MultiGrowth

/-!
# The unique last distinguishing length

For two legal prefixes in the same phase a common suffix extends both legally
or neither. A difference of shifted outputs therefore supplies two legal extensions.
-/

@[expose] public section

namespace Multinacci.Late

/-- A positive shift determines a unique last length with a pair of legal extensions. -/
theorem precise (d s : ℕ) (hd : 2 ≤ d) (hs : 0 < s) :
    ∃! j : ℕ, cut d j < s ∧ s ≤ cut d (j + 1) ∧
      (∀ p q u : List Bool, legal d 0 p = true → legal d 0 q = true →
        phase 0 p = phase 0 q → j < u.length →
        shiftedBy d s (p ++ u) = shiftedBy d s (q ++ u)) ∧
      (∃ p q u : List Bool, legal d 0 p = true ∧ legal d 0 q = true ∧
        phase 0 p = phase 0 q ∧ u.length = j ∧
        legal d 0 (p ++ u) = true ∧ legal d 0 (q ++ u) = true ∧
        shiftedBy d s (p ++ u) ≠ shiftedBy d s (q ++ u)) := by
  obtain ⟨j, lo, hi⟩ := Multinacci.bracket d (s := s) hs
  obtain ⟨bound, p, q, u, hp, hq, e, l, ne⟩ := cutoff d s j hd lo hi
  have he : legal d 0 (p ++ u) = legal d 0 (q ++ u) := by
    rw [domain _ _ _ hp, domain _ _ _ hq, e]
  have hv : legal d 0 (q ++ u) = true := by
    by_contra bad
    exact ne (by simp only [shiftedBy, he, ite_eq_right bad])
  refine ⟨j, ⟨lo, hi, bound, p, q, u, hp, hq, e, l, he.trans hv, hv, ne⟩, ?_⟩
  rintro i ⟨a, b, _⟩
  rcases lt_trichotomy i j with lt | eq | gt
  · have h : cut d (i + 1) ≤ cut d j := cut_mono lt
    omega
  · exact eq
  · have h : cut d (j + 1) ≤ cut d i := cut_mono gt
    omega

end Multinacci.Late
