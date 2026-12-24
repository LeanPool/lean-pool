/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FiniteGreatestCut
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FiniteExtremalGeodesicContinuity
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FiniteDisjointFamilyRowSplit

/-! # Airy sheet adjacent seam set -/

@[expose] public section

namespace PathLaws.DL

/-- The real adjacent-row maximizing seams on the closed interval, as in
`lastPassage_comp_adjacent_rows_provider`. -/
def adjacentMaximizingSeams (a b : ℕ) (f : RowProfiles (a + b + 1))
    (xy : TimeInterval) : Set ℝ :=
  {w | ∃ z : Set.Icc xy.val.1 xy.val.2, z.val = w ∧
    lastPassage (prefixRows (a := a) (b := b + 1) f) (xy.leftOfSeam z) +
      lastPassage (adjacentRowSuffix (a := a) (b := b) f) (xy.rightOfSeam z) =
        lastPassage f xy}

/-- The entire set of adjacent-row maximizing seams is the set of cut
coordinates of full optimizers (DOV P:geod-eqn, lines 2315–2323, for the
set and path-membership assertion; DOV L:metric for the value input). The
two inclusions derive the omitted details. -/
theorem adjacentMaximizingSeams_eq (a b : ℕ) (f : RowProfiles (a + b + 1))
    (xy : TimeInterval) :
    adjacentMaximizingSeams a b f xy =
      {w | ∃ t : jumpSimplex (a + b + 1) xy,
        pathLength f xy t = lastPassage f xy ∧ t.val ⟨a, by omega⟩ = w} := by
  ext w
  constructor
  · rintro ⟨z, hzw, hz⟩
    -- Glue optimal tuples on the two disjoint row blocks at the seam.
    obtain ⟨l, hl, _⟩ := lastPassage_attained_ordinary
      (prefixRows (a := a) (b := b + 1) f) (xy.leftOfSeam z)
    obtain ⟨r, hr, _⟩ := lastPassage_attained_ordinary
      (adjacentRowSuffix (a := a) (b := b) f) (xy.rightOfSeam z)
    obtain ⟨t, htz, htl, htr⟩ := rejoin_jump_tuple xy z l r
    -- The split identity and the maximizing seam equality make the glue optimal.
    have hlen := pathLength_split_adjacent_rows f xy z t l r htl htz htr
    refine ⟨t, ?_, htz.trans hzw⟩
    rw [hlen, hl, hr, hz]
  · rintro ⟨t, ht, htw⟩
    -- Cut each full optimizer at its adjacent-row exit.
    obtain ⟨z, hzt, hz⟩ := maximizing_tuple_adjacent_cut a b f xy t ht
    exact ⟨z, hzt.trans htw, hz⟩

/-- The least and greatest adjacent seams are the cut coordinates of the
extremal full optimizers (`extremalOptimizer_spec`; DOV L:mono-path). -/
theorem adjacentMaximizingSeams_extrema (a b : ℕ) (f : RowProfiles (a + b + 1))
    (xy : TimeInterval) :
    IsLeast (adjacentMaximizingSeams a b f xy)
        ((leastOptimizer f xy).val ⟨a, by omega⟩) ∧
      IsGreatest (adjacentMaximizingSeams a b f xy)
        ((greatestOptimizer f xy).val ⟨a, by omega⟩) := by
  rw [adjacentMaximizingSeams_eq]
  have hs := extremalOptimizer_spec f xy
  constructor
  · refine ⟨⟨leastOptimizer f xy, hs.1, rfl⟩, ?_⟩
    rintro w ⟨t, ht, rfl⟩
    exact (hs.2.2 t ht).1 _
  · refine ⟨⟨greatestOptimizer f xy, hs.2.1, rfl⟩, ?_⟩
    rintro w ⟨t, ht, rfl⟩
    exact (hs.2.2 t ht).2 _

/-- Every maximizing seam between two ordered endpoint corners lies between
those corners' extremal seams (`extremalOptimizer_mono`; DOV L:mono-path and
P:geod-eqn). -/
theorem adjacentMaximizingSeams_corner_bound (a b : ℕ)
    (f : RowProfiles (a + b + 1)) (lo xy hi : TimeInterval)
    (hl₁ : lo.val.1 ≤ xy.val.1) (hl₂ : lo.val.2 ≤ xy.val.2)
    (hu₁ : xy.val.1 ≤ hi.val.1) (hu₂ : xy.val.2 ≤ hi.val.2)
    {w : ℝ} (hw : w ∈ adjacentMaximizingSeams a b f xy) :
    (leastOptimizer f lo).val ⟨a, by omega⟩ ≤ w ∧
      w ≤ (greatestOptimizer f hi).val ⟨a, by omega⟩ := by
  -- First bound the seam by the extrema at its own endpoints.
  have he := adjacentMaximizingSeams_extrema a b f xy
  -- Then move the two extremal coordinates to the opposite corners.
  exact ⟨((extremalOptimizer_mono f lo xy hl₁ hl₂).1 _).trans (he.1.2 hw),
    (he.2.2 hw).trans ((extremalOptimizer_mono f xy hi hu₁ hu₂).2 _)⟩

end PathLaws.DL

end
