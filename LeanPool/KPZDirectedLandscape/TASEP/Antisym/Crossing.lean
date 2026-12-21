/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Array.Constraints

/-!
# Comparisons between adjacent diagonals

A site specifies the strict comparison between a parent and its left child.
The site order reads rows from the singleton row onward, and columns from
left to right within each row.
-/

@[expose] public section

namespace KPZDirectedLandscape.TASEP

/-- A parent with a following row, and its column. -/
structure ArrayCrossingSite (N : ℕ) where
  /-- The upper array row of the adjacent pair at the crossing site. -/
  row : Fin N
  next_lt : row.val + 1 < N
  /-- The column in the upper row at the crossing site. -/
  col : Fin (row.val + 1)

/-- The row of the two children of the site. -/
def ArrayCrossingSite.nextRow {N : ℕ} (s : ArrayCrossingSite N) : Fin N :=
  ⟨s.row.val + 1, s.next_lt⟩

/-- The left child is at least as large as the parent. -/
def arrayFailsAt {N : ℕ} (A : ParticleArray N) (s : ArrayCrossingSite N) : Prop :=
  A s.row s.col ≤ A s.nextRow s.col.castSucc

/-- Earlier comparisons, in row order with a left-to-right tie break. -/
def arraySiteBefore {N : ℕ} (s t : ArrayCrossingSite N) : Prop :=
  s.row.val < t.row.val ∨ s.row = t.row ∧ s.col.val < t.col.val

/-- A failed comparison whose predecessors all hold strictly. -/
def arrayFirstCrossingAt {N : ℕ} (A : ParticleArray N) (s : ArrayCrossingSite N) : Prop :=
  arrayFailsAt A s ∧ ∀ t, arraySiteBefore t s → ¬ arrayFailsAt A t

theorem array_crossing_site_eq {N : ℕ} {s t : ArrayCrossingSite N}
    (hr : s.row = t.row) (hc : s.col.val = t.col.val) : s = t := by
  cases s
  cases t
  cases hr
  cases Fin.ext hc
  rfl

theorem array_first_crossing_at_unique {N : ℕ} {A : ParticleArray N}
    {s t : ArrayCrossingSite N} (hs : arrayFirstCrossingAt A s)
    (ht : arrayFirstCrossingAt A t) : s = t := by
  rcases lt_trichotomy s.row.val t.row.val with h | h | h
  · exact (ht.2 s (Or.inl h) hs.1).elim
  · have hr := Fin.ext h
    rcases lt_trichotomy s.col.val t.col.val with hc | hc | hc
    · exact (ht.2 s (Or.inr ⟨hr, hc⟩) hs.1).elim
    · exact array_crossing_site_eq hr hc
    · exact (hs.2 t (Or.inr ⟨hr.symm, hc⟩) ht.1).elim
  · exact (hs.2 t (Or.inl h) ht.1).elim

theorem exists_array_fails_at {N : ℕ} {A : ParticleArray N}
    (hrel : arrayRelaxed A) (hbad : ¬ arrayInterlaces A) : ∃ s, arrayFailsAt A s := by
  by_contra h
  apply hbad
  refine ⟨hrel, fun n hn i => ?_⟩
  apply lt_of_not_ge
  exact fun hf => h ⟨⟨n, hn, i⟩, hf⟩

end KPZDirectedLandscape.TASEP
