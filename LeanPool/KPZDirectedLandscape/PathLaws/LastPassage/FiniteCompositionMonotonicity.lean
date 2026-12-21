/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.FiniteComposition.LastPassageCompCommonRow
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.FiniteLastPassage.LastPassageEqEndpointsSubSInfGapSum
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.FiniteLastPassage.GapSumRangeCompactBounded

/-! # Finite composition monotonicity -/

@[expose] public section

namespace PathLaws.DL

/-- The normalized prefix passage increases with the seam, the normalized suffix
passage decreases, and their sum recovers full passage by a supremum
(DOV Lemma 3.3, L:double-mono). -/
theorem lastPassage_double_mono (a b : ℕ) (f : RowProfiles (a + b))
    (xy : TimeInterval) :
    let h₁ := fun z : Set.Icc xy.val.1 xy.val.2 =>
      lastPassage (prefixRows (a := a) (b := b) f) (TimeInterval.leftOfSeam xy z) -
        f ⟨a, by omega⟩ z.val
    let h₂ := fun z : Set.Icc xy.val.1 xy.val.2 =>
      lastPassage (commonRowSuffix (a := a) (b := b) f)
          (TimeInterval.rightOfSeam xy z) + f ⟨a, by omega⟩ z.val
    lastPassage f xy = sSup (Set.range (fun z => h₁ z + h₂ z)) ∧
      Monotone h₁ ∧ Antitone h₂ := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · -- The shared row cancels, leaving the sealed common-row composition.
    have hcancel (z : Set.Icc xy.val.1 xy.val.2) :
        (lastPassage (prefixRows (a := a) (b := b) f) (xy.leftOfSeam z) -
          f ⟨a, by omega⟩ z.val) +
        (lastPassage (commonRowSuffix (a := a) (b := b) f) (xy.rightOfSeam z) +
          f ⟨a, by omega⟩ z.val) =
        lastPassage (prefixRows (a := a) (b := b) f) (xy.leftOfSeam z) +
          lastPassage (commonRowSuffix (a := a) (b := b) f) (xy.rightOfSeam z) := by
      ring
    simp_rw [hcancel]
    exact lastPassage_comp_common_row a b f xy
  · intro z w hzw
    change z.val ≤ w.val at hzw
    dsimp only
    -- Increasing the right endpoint preserves every prefix jump tuple.
    have hrange :
        Set.range (gapSum (prefixRows (a := a) (b := b) f) (xy := xy.leftOfSeam z)) ⊆
          Set.range (gapSum (prefixRows (a := a) (b := b) f)
            (xy := xy.leftOfSeam w)) := by
      rintro _ ⟨t, rfl⟩
      let u : jumpSimplex a (xy.leftOfSeam w) :=
        ⟨t.val, ⟨⟨t.property.1.1,
          fun i => (t.property.1.2 i).trans hzw⟩, t.property.2⟩⟩
      exact ⟨u, rfl⟩
    -- The infimum over the larger simplex can only decrease.
    obtain ⟨hne, _, _, _⟩ :=
      gapSum_range_compact_bounded (prefixRows (a := a) (b := b) f) (xy.leftOfSeam z)
    obtain ⟨_, _, _, hbelow⟩ :=
      gapSum_range_compact_bounded (prefixRows (a := a) (b := b) f) (xy.leftOfSeam w)
    have hinf := csInf_le_csInf hbelow hne hrange
    -- The terminal prefix row is the shared row; its seam value cancels.
    have hrow : prefixRows (a := a) (b := b) f (Fin.last a) =
        f ⟨a, by omega⟩ := rfl
    have hform (v : Set.Icc xy.val.1 xy.val.2) :
        lastPassage (prefixRows (a := a) (b := b) f) (xy.leftOfSeam v) -
            f ⟨a, by omega⟩ v.val =
          -(prefixRows (a := a) (b := b) f 0 xy.val.1) -
            sInf (Set.range (gapSum (prefixRows (a := a) (b := b) f)
              (xy := xy.leftOfSeam v))) := by
      rw [lastPassage_eq_endpoints_sub_sInf_gapSum]
      dsimp only [TimeInterval.leftOfSeam]
      rw [hrow]
      ring
    rw [hform z, hform w]
    exact sub_le_sub_left hinf _
  · intro z w hzw
    change z.val ≤ w.val at hzw
    dsimp only
    -- Decreasing the left endpoint preserves every suffix jump tuple.
    have hrange :
        Set.range (gapSum (commonRowSuffix (a := a) (b := b) f)
          (xy := xy.rightOfSeam w)) ⊆
          Set.range (gapSum (commonRowSuffix (a := a) (b := b) f)
            (xy := xy.rightOfSeam z)) := by
      rintro _ ⟨t, rfl⟩
      let u : jumpSimplex b (xy.rightOfSeam z) :=
        ⟨t.val, ⟨⟨fun i => hzw.trans (t.property.1.1 i),
          t.property.1.2⟩, t.property.2⟩⟩
      exact ⟨u, rfl⟩
    -- The infimum for the earlier seam is bounded by that for the later seam.
    obtain ⟨hne, _, _, _⟩ :=
      gapSum_range_compact_bounded (commonRowSuffix (a := a) (b := b) f)
        (xy.rightOfSeam w)
    obtain ⟨_, _, _, hbelow⟩ :=
      gapSum_range_compact_bounded (commonRowSuffix (a := a) (b := b) f)
        (xy.rightOfSeam z)
    have hinf := csInf_le_csInf hbelow hne hrange
    -- The initial suffix row is the shared row; only the final value remains.
    have hrow : commonRowSuffix (a := a) (b := b) f 0 =
        f ⟨a, by omega⟩ := by
      simp only [commonRowSuffix, Fin.val_zero, Nat.add_zero]
    have hform (v : Set.Icc xy.val.1 xy.val.2) :
        lastPassage (commonRowSuffix (a := a) (b := b) f) (xy.rightOfSeam v) +
            f ⟨a, by omega⟩ v.val =
          commonRowSuffix (a := a) (b := b) f (Fin.last b) xy.val.2 -
            sInf (Set.range (gapSum (commonRowSuffix (a := a) (b := b) f)
              (xy := xy.rightOfSeam v))) := by
      rw [lastPassage_eq_endpoints_sub_sInf_gapSum]
      dsimp only [TimeInterval.rightOfSeam]
      rw [hrow]
      ring
    rw [hform w, hform z]
    exact sub_le_sub_left hinf _

/-- Splitting at any seam in the closed time interval gives a sum bounded by
the full passage value (DOV E:triangle-ineq). -/
theorem lastPassage_common_row_le (a b : ℕ) (f : RowProfiles (a + b))
    (xy : TimeInterval) (z : Set.Icc xy.val.1 xy.val.2) :
    lastPassage (prefixRows (a := a) (b := b) f) (TimeInterval.leftOfSeam xy z) +
      lastPassage (commonRowSuffix (a := a) (b := b) f)
        (TimeInterval.rightOfSeam xy z) ≤ lastPassage f xy := by
  let h₁ := fun v : Set.Icc xy.val.1 xy.val.2 =>
    lastPassage (prefixRows (a := a) (b := b) f) (xy.leftOfSeam v) -
      f ⟨a, by omega⟩ v.val
  let h₂ := fun v : Set.Icc xy.val.1 xy.val.2 =>
    lastPassage (commonRowSuffix (a := a) (b := b) f) (xy.rightOfSeam v) +
      f ⟨a, by omega⟩ v.val
  obtain ⟨heq, hmono, hanti⟩ := lastPassage_double_mono a b f xy
  -- The endpoint values bound the normalized sum throughout the closed interval.
  let left : Set.Icc xy.val.1 xy.val.2 := ⟨xy.val.1, le_rfl, xy.property⟩
  let right : Set.Icc xy.val.1 xy.val.2 := ⟨xy.val.2, xy.property, le_rfl⟩
  have hbounded : BddAbove (Set.range (fun v => h₁ v + h₂ v)) := by
    refine ⟨h₁ right + h₂ left, ?_⟩
    rintro _ ⟨v, rfl⟩
    exact add_le_add (hmono v.property.2) (hanti v.property.1)
  -- Put the chosen seam below the supremum, then cancel its shared row value.
  have hseam : h₁ z + h₂ z ≤ lastPassage f xy := by
    rw [heq]
    exact le_csSup hbounded (Set.mem_range_self z)
  have hcancel : h₁ z + h₂ z =
      lastPassage (prefixRows (a := a) (b := b) f) (xy.leftOfSeam z) +
        lastPassage (commonRowSuffix (a := a) (b := b) f) (xy.rightOfSeam z) := by
    dsimp only [h₁, h₂]
    ring
  rw [hcancel] at hseam
  exact hseam

end PathLaws.DL

end
