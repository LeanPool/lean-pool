/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FinitePathSplicing
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FiniteCompositionMonotonicity
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FiniteExtrema
import Mathlib.Tactic

/-! # Finite occupied point composition -/

@[expose] public section

namespace PathLaws.DL

private theorem passage_transport {k m : ℕ} (h : k = m)
    (f : RowProfiles k) (g : RowProfiles m)
    (hfg : ∀ (i : Fin (k + 1)) (j : Fin (m + 1)), i.val = j.val → f i = g j)
    (xy : TimeInterval) : lastPassage f xy = lastPassage g xy := by
  -- Equal row coordinates identify the profile functions and their suprema.
  subst m
  congr 1
  funext i
  exact hfg i i rfl

/-- A maximizing finite path composes through each point of its completed graph
(DOV L:sheet-lem, before E:Sn). -/
theorem lastPassage_eq_add_of_pathOccupies {N : ℕ} (f : RowProfiles N)
    {l r q : Fin (N + 1)} (hlr : l ≤ r) (xy : TimeInterval)
    (γ : jumpSimplex (r.val - l.val) xy)
    (hmax : pathLength (rowSlice f l r hlr) xy γ = lastPassage (rowSlice f l r hlr) xy)
    {s : ℝ} (ho : pathOccupies l r xy γ s q) :
    let bounds := pathOccupies_bounds hlr ho
    lastPassage (rowSlice f l r hlr) xy =
      lastPassage (rowSlice f l q bounds.1) ⟨(xy.val.1, s), bounds.2.2.1⟩ +
      lastPassage (rowSlice f q r bounds.2.1) ⟨(s, xy.val.2), bounds.2.2.2⟩ := by
  obtain ⟨hlq, hqr, hxs, hsy⟩ := pathOccupies_bounds hlr ho
  dsimp only
  let pt : TimeInterval := ⟨(s, s), le_rfl⟩
  obtain ⟨B⟩ := (jumpSimplex_nonempty_ordinary (q.val - q.val) pt).to_subtype
  obtain ⟨v, hv⟩ := pathOccupies_nonempty (le_refl q) B (show s ∈ Set.Icc pt.val.1 pt.val.2 from
    ⟨le_rfl, le_rfl⟩)
  have hvq : v = q := le_antisymm (pathOccupies_bounds (le_refl q) hv).2.1
    (pathOccupies_bounds (le_refl q) hv).1
  have hpt : pathOccupies q q pt B s q := hvq ▸ hv
  -- Exchange with the point path, splitting the original tuple at the occupied row.
  obtain ⟨_, _, _, _, A, C, _, _, _, _, hex⟩ :=
    finite_paths_exchange f hlr (le_refl q) xy pt γ B ho hpt
  have hz : pathLength (rowSlice f q q (le_refl q)) pt B = 0 := by
    rw [pathLength_rowSlice]
    simp [pt, gapSum]
  have ha : pathLength (rowSlice f l q hlq) ⟨(xy.val.1, s), hxs⟩ A ≤
      lastPassage (rowSlice f l q hlq) ⟨(xy.val.1, s), hxs⟩ :=
    le_csSup (pathLength_range_compact_bounded_ordinary _ _).2.2.1 (Set.mem_range_self A)
  have hc : pathLength (rowSlice f q r hqr) ⟨(s, xy.val.2), hsy⟩ C ≤
      lastPassage (rowSlice f q r hqr) ⟨(s, xy.val.2), hsy⟩ :=
    le_csSup (pathLength_range_compact_bounded_ordinary _ _).2.2.1 (Set.mem_range_self C)
  apply le_antisymm
  · rw [← hmax, ← add_zero (pathLength _ _ γ), ← hz, ← hex]
    exact add_le_add ha hc
  · -- Reindex the ambient slice at the common row and apply the seam inequality.
    let a := q.val - l.val
    let b := r.val - q.val
    have hab : r.val - l.val = a + b := by dsimp [a, b]; omega
    let g : RowProfiles (a + b) := fun i => f ⟨l.val + i.val, by
      have := i.isLt; have := r.isLt; dsimp [a, b] at *; omega⟩
    let z : Set.Icc xy.val.1 xy.val.2 := ⟨s, hxs, hsy⟩
    have hf : lastPassage g xy = lastPassage (rowSlice f l r hlr) xy := by
      apply passage_transport hab.symm
      intro i j hij
      apply congrArg f
      apply Fin.ext
      dsimp [g, rowSlice]
      omega
    have hp : lastPassage (prefixRows (a := a) (b := b) g) (xy.leftOfSeam z) =
        lastPassage (rowSlice f l q hlq) ⟨(xy.val.1, s), hxs⟩ := by
      apply passage_transport rfl
      intro i j hij
      apply congrArg f
      apply Fin.ext
      dsimp [prefixRows, g, rowSlice]
      omega
    have hs : lastPassage (commonRowSuffix (a := a) (b := b) g) (xy.rightOfSeam z) =
        lastPassage (rowSlice f q r hqr) ⟨(s, xy.val.2), hsy⟩ := by
      apply passage_transport rfl
      intro i j hij
      apply congrArg f
      apply Fin.ext
      dsimp [commonRowSuffix, g, rowSlice, a]
      omega
    simpa only [hp, hs, hf] using lastPassage_common_row_le a b g xy z

/-- Four maximizing paths through one occupied point have equal terminal
increments (DOV L:sheet-lem, before E:Sn). -/
theorem lastPassage_terminal_increments_eq_of_common_occupation
    {N : ℕ} (f : RowProfiles N) (l₁ l₂ r q : Fin (N + 1))
    (h₁ : l₁ ≤ r) (h₂ : l₂ ≤ r) (x₁ x₂ y z : ℝ)
    (h₁y : x₁ ≤ y) (h₁z : x₁ ≤ z) (h₂y : x₂ ≤ y) (h₂z : x₂ ≤ z)
    (A : jumpSimplex (r.val - l₁.val) ⟨(x₁, y), h₁y⟩)
    (B : jumpSimplex (r.val - l₁.val) ⟨(x₁, z), h₁z⟩)
    (C : jumpSimplex (r.val - l₂.val) ⟨(x₂, y), h₂y⟩)
    (D : jumpSimplex (r.val - l₂.val) ⟨(x₂, z), h₂z⟩)
    (hA : pathLength (rowSlice f l₁ r h₁) _ A = lastPassage (rowSlice f l₁ r h₁) ⟨(x₁, y), h₁y⟩)
    (hB : pathLength (rowSlice f l₁ r h₁) _ B = lastPassage (rowSlice f l₁ r h₁) ⟨(x₁, z), h₁z⟩)
    (hC : pathLength (rowSlice f l₂ r h₂) _ C = lastPassage (rowSlice f l₂ r h₂) ⟨(x₂, y), h₂y⟩)
    (hD : pathLength (rowSlice f l₂ r h₂) _ D = lastPassage (rowSlice f l₂ r h₂) ⟨(x₂, z), h₂z⟩)
    (s : ℝ) (oA : pathOccupies l₁ r _ A s q) (oB : pathOccupies l₁ r _ B s q)
    (oC : pathOccupies l₂ r _ C s q) (oD : pathOccupies l₂ r _ D s q) :
    lastPassage (rowSlice f l₁ r h₁) ⟨(x₁, z), h₁z⟩ -
        lastPassage (rowSlice f l₁ r h₁) ⟨(x₁, y), h₁y⟩ =
      lastPassage (rowSlice f l₂ r h₂) ⟨(x₂, z), h₂z⟩ -
        lastPassage (rowSlice f l₂ r h₂) ⟨(x₂, y), h₂y⟩ := by
  -- The four occupied paths split at the same row and time; their pieces cancel.
  have eA := lastPassage_eq_add_of_pathOccupies f h₁ ⟨(x₁, y), h₁y⟩ A hA oA
  have eB := lastPassage_eq_add_of_pathOccupies f h₁ ⟨(x₁, z), h₁z⟩ B hB oB
  have eC := lastPassage_eq_add_of_pathOccupies f h₂ ⟨(x₂, y), h₂y⟩ C hC oC
  have eD := lastPassage_eq_add_of_pathOccupies f h₂ ⟨(x₂, z), h₂z⟩ D hD oD
  dsimp only at eA eB eC eD
  linarith only [eA, eB, eC, eD]

end PathLaws.DL

end
