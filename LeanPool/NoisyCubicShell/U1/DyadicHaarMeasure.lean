/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! # Two-adic Haar probability -/

@[expose] public section

namespace U1.N5

open MeasureTheory TopologicalSpace
open scoped PadicInt

noncomputable section

instance dyadicMeasurableSpace : MeasurableSpace ℤ_[2] :=
  borel _

instance dyadicBorelSpace : BorelSpace ℤ_[2] :=
  ⟨rfl⟩

/-- The compact normalization set for the additive Haar probability. -/
def dyadicUniv : PositiveCompacts ℤ_[2]
    where
  carrier := Set.univ
  isCompact' := isCompact_univ
  interior_nonempty' := by simp

/-- Additive Haar on the compact two-adic integers, normalized on the whole group. -/
def dyadicHaarProbability : ProbabilityMeasure ℤ_[2] :=
  ⟨Measure.addHaarMeasure dyadicUniv, ⟨Measure.addHaarMeasure_self⟩⟩

end
end U1.N5
