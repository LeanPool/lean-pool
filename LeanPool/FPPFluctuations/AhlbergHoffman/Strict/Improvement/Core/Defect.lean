/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Potential
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Excess

/-!
# The defect `D = Q_n - P(y) + P(x)` of a walk portion

Source: `eq:fb-defect` (Part V, (3.2)). For the portion of a parametrized walk between occurrence
coordinates
`a ≤ b`, `D = Q_n - P(b) + P(a)`, with the potential interpolated at the occurrences. The potential
takes values in
`[0, ∞]`; Lemma 3.1 (`calibration:construction`, proved separately) proves that it is finite at
every vertex on one full
event, where `toReal` is the identity. The defect is used only through statements that hold on that
event or in
expectation.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement

/-- `D = Q_n - P(b) + P(a)` on the occurrence interval `[a, b]` of a parametrized walk (Part V,
(3.2)).
-/
noncomputable def occurrenceDefect (h : Plane →L[ℝ] ℝ) (n : ℕ+) (ω : Config) (p : ParametrizedWalk)
    (a b : ℝ) : ℝ :=
  forwardExcess h n ω p a b - (occurrencePotential h n ω p b).toReal +
    (occurrencePotential h n ω p a).toReal

end AhlbergHoffman.Strict.Improvement
