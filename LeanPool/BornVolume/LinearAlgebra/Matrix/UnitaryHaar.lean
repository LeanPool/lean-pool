/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/

/- Modified by Lean Pool for integration and the pinned toolchain. -/

module

public import LeanPool.BornVolume.LinearAlgebra.Matrix.UnitaryCompact
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# The Haar probability measure on the matrix unitary group

`Matrix.unitaryGroup ι ℂ` is a compact Hausdorff topological group with a Borel structure
(`UnitaryCompact.lean`), so Mathlib's Haar measure exists on it. `unitaryHaarProb` is
`haarMeasure ⊤`, the Haar measure normalised to give the whole group mass `1`. Its two
instances come from Mathlib (`haarMeasure_self`, `isHaarMeasure_haarMeasure`).
-/

@[expose] public section

open MeasureTheory

namespace Matrix.UnitaryGroup

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The Haar probability measure on `U(N)`**: Mathlib's `haarMeasure ⊤`, the Haar measure
normalised so that the whole (compact) group has mass `1`. -/
noncomputable def unitaryHaarProb : Measure (Matrix.unitaryGroup ι ℂ) :=
  Measure.haarMeasure ⊤

/-- `unitaryHaarProb` is a probability measure: `haarMeasure K₀ K₀ = 1` at `K₀ = ⊤`. -/
instance instIsProbabilityMeasureUnitaryHaarProb :
    IsProbabilityMeasure (unitaryHaarProb : Measure (Matrix.unitaryGroup ι ℂ)) where
  measure_univ := by
    rw [unitaryHaarProb, ← TopologicalSpace.PositiveCompacts.coe_top]
    exact Measure.haarMeasure_self

/-- `unitaryHaarProb` is a Haar measure (Mathlib's `isHaarMeasure_haarMeasure`). -/
instance unitaryHaarProb_isHaarMeasure :
    Measure.IsHaarMeasure (unitaryHaarProb : Measure (Matrix.unitaryGroup ι ℂ)) :=
  inferInstanceAs (Measure.IsHaarMeasure (Measure.haarMeasure ⊤))

end Matrix.UnitaryGroup
