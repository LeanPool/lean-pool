/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Frozen.Defs.MetricComposition
public import LeanPool.KPZDirectedLandscape.Identification.Frozen.Defs.DovFieldLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.Headline.IsDirectedLandscapeLaw

import LeanPool.KPZDirectedLandscape.Identification.Transport.Slab

/-!
# EX2: the transported DOV law satisfies metric composition

DOV Definition 1.4 (iii) (clause 3 of `IsContinuumLandscapeLaw`) gives, on one almost-sure
event, that for all `x, y` and times `t < r < s` every path through time `r` is bounded by
`L(x, t; y, s)` and some path attains it. An attained bound is a greatest element, hence a
least upper bound, which is the host's `metric_composition`.
-/

public section

open MeasureTheory Set

namespace KPZIdentification.Existence

open KPZDirectedLandscape PathLaws.DL PathLaws.DL.Draft KPZIdentification.Transport

/-- **EX2**, from the three clauses of DOV's Definition 1.4 with any unit-sheet law. -/
theorem metric_composition_dovFieldLaw_of_isContinuumLandscapeLaw
    {σ : ProbabilityMeasure C(ℝ × ℝ, ℝ)}
    {P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)}
    (hσP : IsContinuumLandscapeLaw σ P) : metric_composition (dovFieldLaw P) := by
  change ∀ᵐ K ∂(dovFieldLaw P : Measure Field), _
  rw [ae_dovFieldLaw_iff]
  filter_upwards [hσP.2.2] with g hg
  intro s u t x y hsu hut
  obtain ⟨hle, z, hz⟩ := hg x y s u t hsu hut
  refine IsGreatest.isLUB ⟨⟨z, hz⟩, ?_⟩
  rintro _ ⟨w, rfl⟩
  exact hle w

/-- **EX2.** The Dauvergne–Ortmann–Virág law carried to the field space satisfies the host's
almost-sure metric composition. -/
theorem metric_composition_dovFieldLaw
    (P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)) (hP : IsDirectedLandscapeLaw P) :
    metric_composition (dovFieldLaw P) := by
  obtain ⟨_, _, hσP⟩ := hP
  exact metric_composition_dovFieldLaw_of_isContinuumLandscapeLaw hσP

end KPZIdentification.Existence

end
