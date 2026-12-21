/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FiniteOccupiedPointComposition
import Mathlib.Tactic

/-! # Airy close path limit suffix -/

@[expose] public section

namespace PathLaws.DL

/-- An optimizer cut at an occupied point has an optimizing suffix retaining
all outgoing coordinates (DOV L:close-not-dj, after E:kinfty), using
`finite_paths_exchange` and `lastPassage_eq_add_of_pathOccupies`. -/
theorem optimizer_suffix_coordinates {N : ℕ} (f : RowProfiles N)
    {l r q : Fin (N + 1)} (hlr : l ≤ r) (xy : TimeInterval)
    (γ : jumpSimplex (r.val - l.val) xy)
    (hmax : pathLength (rowSlice f l r hlr) xy γ = lastPassage (rowSlice f l r hlr) xy)
    {s : ℝ} (ho : pathOccupies l r xy γ s q) :
    let b := pathOccupies_bounds hlr ho
    ∃ δ : jumpSimplex (r.val - q.val) ⟨(s, xy.val.2), b.2.2.2⟩,
      pathLength (rowSlice f q r b.2.1) _ δ =
        lastPassage (rowSlice f q r b.2.1) ⟨(s, xy.val.2), b.2.2.2⟩ ∧
      ∀ i : Fin (r.val - q.val), δ.val i =
        γ.val ⟨q.val - l.val + i.val, by have := i.isLt; have := b.1; omega⟩ := by
  obtain ⟨hlq, hqr, hxs, hsy⟩ := pathOccupies_bounds hlr ho
  dsimp only
  let pt : TimeInterval := ⟨(s, s), le_rfl⟩
  obtain ⟨B⟩ := (jumpSimplex_nonempty_ordinary (q.val - q.val) pt).to_subtype
  obtain ⟨v, hv⟩ := pathOccupies_nonempty (le_refl q) B
    (show s ∈ Set.Icc pt.val.1 pt.val.2 from ⟨le_rfl, le_rfl⟩)
  have hvq : v = q := le_antisymm (pathOccupies_bounds (le_refl q) hv).2.1
    (pathOccupies_bounds (le_refl q) hv).1
  have hpt : pathOccupies q q pt B s q := hvq ▸ hv
  -- Exchange with the constant point path to retain the original suffix.
  obtain ⟨_, _, _, _, A, C, _, _, _, hC, hex⟩ :=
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
  -- Composition forces both exchanged pieces to attain their maxima.
  have hcomp := lastPassage_eq_add_of_pathOccupies f hlr xy γ hmax ho
  dsimp only at hcomp
  refine ⟨C, ?_, ?_⟩
  · linarith only [hex, hz, ha, hc, hcomp, hmax]
  · intro i
    exact hC i _ (by have := hlq; have := i.isLt; dsimp; omega) (by omega)

/-- A finite maximizing path starting before −1 has a strictly negative last
jump when every optimizer on each suffix slice of `[-1,0]` is interior
(DOV L:close-not-dj, after E:kinfty), using
`optimizer_suffix_coordinates` and `pathOccupies_nonempty`. -/
theorem optimizer_terminal_jump_lt_zero {N : ℕ} (f : RowProfiles N)
    {l r : Fin (N + 1)} (hlr : l < r) {x : ℝ} (hx : x < -1)
    (γ : jumpSimplex (r.val - l.val) ⟨(x, 0), by linarith⟩)
    (hmax : pathLength (rowSlice f l r hlr.le) _ γ =
      lastPassage (rowSlice f l r hlr.le) ⟨(x, 0), by linarith⟩)
    (hint : ∀ (q : Fin (N + 1)) (hqr : q ≤ r)
      (δ : jumpSimplex (r.val - q.val) ⟨(-1, 0), by norm_num⟩),
      pathLength (rowSlice f q r hqr) _ δ =
        lastPassage (rowSlice f q r hqr) ⟨(-1, 0), by norm_num⟩ →
      ∀ i, δ.val i < 0) :
    γ.val ⟨r.val - l.val - 1, by have := hlr; omega⟩ < 0 := by
  let j : Fin (r.val - l.val) := ⟨r.val - l.val - 1, by have := hlr; omega⟩
  have hjle : γ.val j ≤ 0 := γ.property.1.2 j
  by_contra hn
  have hjzero : γ.val j = 0 := le_antisymm hjle (le_of_not_gt hn)
  -- Select an actually occupied row at time −1.
  obtain ⟨q, ho⟩ := pathOccupies_nonempty hlr.le γ (show (-1 : ℝ) ∈ Set.Icc x 0 from ⟨hx.le,
    by norm_num⟩)
  have bounds := pathOccupies_bounds hlr.le ho
  have hqr : q < r := by
    by_contra h
    have hq : q = r := le_antisymm bounds.2.1 (le_of_not_gt h)
    obtain ⟨i, hi, hleft, _⟩ := ho
    have he : i.castSucc = j.castSucc.succ := Fin.ext (by dsimp [j]; have := i.isLt; subst q; omega)
    rw [he] at hleft
    simp only [Simplex.withEndpoints, Fin.cons_succ, Fin.snoc_castSucc] at hleft
    linarith
  -- The retained last coordinate contradicts interiority on the suffix slice.
  obtain ⟨δ, hδ, hcoords⟩ := optimizer_suffix_coordinates f hlr.le _ γ hmax ho
  let i : Fin (r.val - q.val) := ⟨r.val - q.val - 1, by have := hqr; omega⟩
  have he : (⟨q.val - l.val + i.val, by have := i.isLt; have := bounds.1; omega⟩ : Fin (r.val -
    l.val)) = j :=
    Fin.ext (by dsimp [i, j]; have := bounds.1; have := hqr; omega)
  have hc := hcoords i
  rw [he, hjzero] at hc
  have := hint q bounds.2.1 δ hδ i
  linarith

end PathLaws.DL

end
