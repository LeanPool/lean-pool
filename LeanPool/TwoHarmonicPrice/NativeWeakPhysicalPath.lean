/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.C201PhysicalModel

public import LeanPool.TwoHarmonicPrice.NativeEulerPolygonalPathLaws
public import LeanPool.TwoHarmonicPrice.NativeTorusReversalEntropy

import Mathlib.Tactic.Abel

/-! # Physical coordinates of a continuous real lift -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped unitInterval

namespace C201.AppendixB.Path

theorem continuous_nativePhysicalTorusPath {d : ℕ} (period : Fin d → ℝ) :
    Continuous (nativePhysicalTorusPath period) := by
  apply Continuous.prodMk
  · exact (continuous_liftedPathTorusQuotient period).comp (continuous_eval_const (0 : I))
  · apply Continuous.subtype_mk
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : C(I, Fin d → ℝ) × I ↦ p.1 p.2 - p.1 0)
    exact continuous_eval.sub ((continuous_eval_const (0 : I)).comp continuous_fst)

theorem measurable_nativePhysicalTorusPath {d : ℕ} (period : Fin d → ℝ) :
    Measurable (nativePhysicalTorusPath period) :=
  (continuous_nativePhysicalTorusPath period).measurable

@[simp]
theorem nativePhysicalTorusPath_position {d : ℕ} (period : Fin d → ℝ)
    (p : C(NativePolygonalClock, Fin d → ℝ)) (r : I) :
    liftedPathPosition (liftedPathTorusQuotient period) (nativePhysicalTorusPath period p) r =
      liftedPathTorusQuotient period (p r) := by
  change
    liftedPathTorusQuotient period (p 0) + liftedPathTorusQuotient period (p r - p 0) =
      liftedPathTorusQuotient period (p r)
  rw [map_sub]
  abel

/-- Both path coordinates are read from the supplied process at their literal
physical dates. The second coordinate is an increment in the real cover. -/
theorem nativeWeakPhysicalWindowPath_readback {Ω : Type*} {d : ℕ} {a b : ℝ}
    (period : Fin d → ℝ) (ab : a ≤ b) (X : Icc a b → Ω → Fin d → ℝ) (ω : Ω)
    (hX : Continuous (X · ω)) (r : I) :
    (nativeWeakPhysicalWindowPath period ab X ω).1 =
        liftedPathTorusQuotient period (X ⟨a, left_mem_Icc.2 ab⟩ ω) ∧
      (nativeWeakPhysicalWindowPath period ab X ω).2.1 r =
        X (nativePolygonalPhysicalClock ab r) ω - X ⟨a, left_mem_Icc.2 ab⟩ ω := by
  have hstart : nativePolygonalPhysicalClock ab (0 : I) = ⟨a, left_mem_Icc.2 ab⟩ := by
    apply Subtype.ext
    change a + (b - a) * (0 : ℝ) = a
    rw [mul_zero, add_zero]
  constructor
  · change liftedPathTorusQuotient period (nativePolygonalLimitPath ab X ω 0) = _
    rw [nativePolygonalLimitPath_apply ab X ω hX, hstart]
  · change nativePolygonalLimitPath ab X ω r - nativePolygonalLimitPath ab X ω 0 = _
    simp only [nativePolygonalLimitPath_apply ab X ω hX, hstart]

end C201.AppendixB.Path
