/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Frozen.Defs.IncrementIndependent
public import LeanPool.KPZDirectedLandscape.Identification.Frozen.Defs.DovFieldLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.Headline.IsDirectedLandscapeLaw

import LeanPool.KPZDirectedLandscape.Identification.Transport.Independence

/-!
# EX1: the transported DOV law has independent increments

DOV Definition 1.4 (i) (clause 2 of `IsContinuumLandscapeLaw`) gives independence of the
slabs over finitely many time intervals that may share endpoints
(`s i ≤ t j ∨ s j ≤ t i`). The host's `increment_independent` asks for this only for pairwise
disjoint closed intervals, which is a special case; the slabs are moved to host slices by
`iIndepFun_fieldSlab_dovFieldLaw_iff`.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace KPZIdentification.Existence

open KPZDirectedLandscape PathLaws.DL PathLaws.DL.Draft KPZIdentification.Transport

/-- Disjoint closed intervals are separated: one ends no later than the other starts. -/
theorem separated_of_disjoint_Icc {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (h : Disjoint (Icc a b) (Icc c d)) : b ≤ c ∨ d ≤ a := by
  by_contra hne
  simp only [not_or, not_le] at hne
  obtain ⟨hcb, had⟩ := hne
  exact Set.disjoint_left.mp h
    (⟨le_max_left a c, max_le hab.le hcb.le⟩ : max a c ∈ Icc a b)
    (⟨le_max_right a c, max_le had.le hcd.le⟩ : max a c ∈ Icc c d)

/-- **EX1**, from the three clauses of DOV's Definition 1.4 with any unit-sheet law. -/
theorem increment_independent_dovFieldLaw_of_isContinuumLandscapeLaw
    {σ : ProbabilityMeasure C(ℝ × ℝ, ℝ)}
    {P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)}
    (hσP : IsContinuumLandscapeLaw σ P) : increment_independent (dovFieldLaw P) := by
  intro k s t hst hdisj
  have hsep : ∀ i j, i ≠ j → t i ≤ s j ∨ t j ≤ s i := fun i j hij =>
    separated_of_disjoint_Icc (hst i) (hst j) (hdisj hij)
  exact (iIndepFun_fieldSlab_dovFieldLaw_iff P s t hst).mpr (hσP.2.1 k s t hst hsep)

/-- **EX1.** The Dauvergne–Ortmann–Virág law carried to the field space has independent
increments in the host's sense. -/
theorem increment_independent_dovFieldLaw
    (P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)) (hP : IsDirectedLandscapeLaw P) :
    increment_independent (dovFieldLaw P) := by
  obtain ⟨_, _, hσP⟩ := hP
  exact increment_independent_dovFieldLaw_of_isContinuumLandscapeLaw hσP

end KPZIdentification.Existence

end
