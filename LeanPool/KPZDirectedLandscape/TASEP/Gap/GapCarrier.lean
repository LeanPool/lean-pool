/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Union
import Mathlib.Probability.ConditionalProbability

/-! Restricted counting measure and the finite window of forbidden TASEP sites. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
/-- Counting measure on labelled sites at or below their respective gap thresholds. -/
noncomputable def gapMeasure {m : ℕ} (a : Fin m → ℝ) : Measure (Fin m × ℤ) :=
  Measure.count.restrict {z | (z.2 : ℝ) ≤ a z.1}

open Classical in
noncomputable instance instSigmaFiniteGapMeasure {m : ℕ} (a : Fin m → ℝ) :
    SigmaFinite (gapMeasure a) := by
  unfold gapMeasure
  infer_instance

open Classical in
/-- The finite gap window cut off below at the integer `L`. -/
noncomputable def gapWindow {m : ℕ} (a : Fin m → ℝ) (L : ℤ) : Finset (Fin m × ℤ) :=
  Finset.univ.biUnion (fun i => (Finset.Icc L ⌊a i⌋).image (Prod.mk i))

open Classical in
theorem mem_gapWindow {m : ℕ} {a : Fin m → ℝ} {L : ℤ} {z : Fin m × ℤ} :
    z ∈ gapWindow a L ↔ L ≤ z.2 ∧ (z.2 : ℝ) ≤ a z.1 := by
  rcases z with ⟨i, x⟩
  simp [gapWindow, Int.le_floor]

end KPZDirectedLandscape.TASEP
