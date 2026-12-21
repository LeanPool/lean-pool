/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.Transport.Slab

/-!
# Time stationarity of the slab laws

Clause 1 of `IsContinuumLandscapeLaw` (DOV Definition 1.4 (ii)) says the slab of a DOV
landscape between times `s < t` has the law of the unit sheet scaled to duration `t - s`.
Hence the slab law depends only on the duration. This file records that, for DOV slabs under
`P` and for host slices under `dovFieldLaw P`.
-/

public section

open MeasureTheory

namespace KPZIdentification.Existence

open KPZDirectedLandscape PathLaws.DL PathLaws.DL.Draft KPZIdentification.Transport

/-- The duration scaling depends only on the duration, not on the positivity proof. -/
theorem continuumLandscapeScaleSheet_congr {d d' : ℝ} (h : d = d') (hd : 0 < d) (hd' : 0 < d') :
    continuumLandscapeScaleSheet d hd = continuumLandscapeScaleSheet d' hd' := by
  subst h
  rfl

/-- DOV slabs over time intervals of equal length have the same law. -/
theorem map_continuumLandscapeSlab_eq_of_sub_eq
    {σ : ProbabilityMeasure C(ℝ × ℝ, ℝ)}
    {P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)}
    (hσP : IsContinuumLandscapeLaw σ P) {s t s' t' : ℝ} (hst : s < t) (hst' : s' < t')
    (hd : t - s = t' - s') :
    (P : Measure C(DirectedLandscapeDomain, ℝ)).map (continuumLandscapeSlab s t hst) =
      (P : Measure C(DirectedLandscapeDomain, ℝ)).map (continuumLandscapeSlab s' t' hst') := by
  rw [hσP.1 s t hst, hσP.1 s' t' hst',
    continuumLandscapeScaleSheet_congr hd (sub_pos.mpr hst) (sub_pos.mpr hst')]

/-- A DOV slab has the law of the slab from time `0` with the same duration. -/
theorem map_continuumLandscapeSlab_eq_zero
    {σ : ProbabilityMeasure C(ℝ × ℝ, ℝ)}
    {P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)}
    (hσP : IsContinuumLandscapeLaw σ P) {s t : ℝ} (hst : s < t) :
    (P : Measure C(DirectedLandscapeDomain, ℝ)).map (continuumLandscapeSlab s t hst) =
      (P : Measure C(DirectedLandscapeDomain, ℝ)).map
        (continuumLandscapeSlab 0 (t - s) (sub_pos.mpr hst)) :=
  map_continuumLandscapeSlab_eq_of_sub_eq hσP hst (sub_pos.mpr hst) (sub_zero _).symm

/-- Host slices of the transported law over time intervals of equal length have the same
law. -/
theorem map_fieldSlab_dovFieldLaw_eq_of_sub_eq
    {σ : ProbabilityMeasure C(ℝ × ℝ, ℝ)}
    {P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)}
    (hσP : IsContinuumLandscapeLaw σ P) {s t s' t' : ℝ} (hst : s < t) (hst' : s' < t')
    (hd : t - s = t' - s') :
    (dovFieldLaw P : Measure Field).map (fieldSlab s t hst) =
      (dovFieldLaw P : Measure Field).map (fieldSlab s' t' hst') := by
  rw [map_fieldSlab_dovFieldLaw, map_fieldSlab_dovFieldLaw,
    map_continuumLandscapeSlab_eq_of_sub_eq hσP hst hst' hd]

/-- The law of a host slice of the transported law is the scaled unit-sheet law. -/
theorem map_fieldSlab_dovFieldLaw_eq_scaleSheet
    {σ : ProbabilityMeasure C(ℝ × ℝ, ℝ)}
    {P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)}
    (hσP : IsContinuumLandscapeLaw σ P) {s t : ℝ} (hst : s < t) :
    (dovFieldLaw P : Measure Field).map (fieldSlab s t hst) =
      (σ : Measure C(ℝ × ℝ, ℝ)).map
        (continuumLandscapeScaleSheet (t - s) (sub_pos.mpr hst)) := by
  rw [map_fieldSlab_dovFieldLaw, hσP.1 s t hst]

end KPZIdentification.Existence

end
