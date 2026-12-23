/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Measure.LocalSigned.Defs
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.MutuallySingular
public import Mathlib.Topology.ContinuousMap.CompactlySupported

/-!
# Compactness of mass-bounded finite measures

On a compact metric space, the finite positive measures of mass at most `C` form a compact set in
the `FiniteMeasure` topology (`PLaplace.Radon.isCompact_mass_le`). This is the specialization of
Mathlib's `isCompact_setOfPred_finiteMeasure_le_of_compactSpace` to the standing binders of the
library (metric, locally compact, second countable, Borel).
-/

public section

open MeasureTheory Filter Topology
open scoped CompactlySupported

namespace PLaplace.Radon

variable {X : Type*} [MetricSpace X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

/-- On a compact space, finite positive measures of mass at most `C` form a compact set in the
`FiniteMeasure` topology (Mathlib
`isCompact_setOfPred_finiteMeasure_le_of_compactSpace`). -/
theorem isCompact_mass_le [CompactSpace X] (C : NNReal) :
    IsCompact {μ : FiniteMeasure X | μ.mass ≤ C} := by
  -- The standing binders `[LocallyCompactSpace X]` and `[SecondCountableTopology X]` are part
  -- of the frozen statement but not needed by Mathlib's lemma; record them to keep the
  -- unused-section-variable linter quiet without changing the statement.
  have _hloc : LocallyCompactSpace X := ‹LocallyCompactSpace X›
  have _hsep : SecondCountableTopology X := ‹SecondCountableTopology X›
  exact isCompact_setOfPred_finiteMeasure_le_of_compactSpace X C

end PLaplace.Radon

end
