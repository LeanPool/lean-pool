/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/

/- Adapted for Lean Pool from scottnarmstrong/KAM-dev at b6af80d73f92. -/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import LeanPool.FixedSunPlanetaryKAM.Frozen.Defs.IsDiophantine
public import LeanPool.FixedSunPlanetaryKAM.Frozen.Defs.HamiltonianVectorField
public import LeanPool.FixedSunPlanetaryKAM.Frozen.Defs.SymplecticForm
public import LeanPool.FixedSunPlanetaryKAM.Frozen.Planetary.Defs.PlaneLength

/-!
# Frozen definition `KAM.Planetary.IsNewtonSolution`

KAM-dev recorded this statement on 2026-10-27 (decision D20).
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped BigOperators

namespace KAM.Planetary

/-- The all-time Newton equations with collision exclusion and the gravitational constant `G`.
See equation (1) and §6.1 of Féjoz's January 2007 revision. -/
def IsNewtonSolution {N : ℕ} (G : ℝ) (mass : Fin N → ℝ)
    (Q V : ℝ → Fin N → (Fin 2 → ℝ)) : Prop :=
  (∀ t i j, i ≠ j → 0 < planeLength (Q t j - Q t i)) ∧
  (∀ t i, HasDerivAt (fun s => Q s i) (V t i) t) ∧
  (∀ t i, HasDerivAt (fun s => V s i)
    (∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
      (G * mass j / planeLength (Q t j - Q t i) ^ 3) • (Q t j - Q t i)) t)

end KAM.Planetary

end
