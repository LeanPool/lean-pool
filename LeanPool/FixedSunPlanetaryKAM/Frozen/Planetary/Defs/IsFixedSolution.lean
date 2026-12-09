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
# Frozen definition `KAM.Planetary.IsFixedSolution`

Owner-approved on 2026-10-27 (decision D20). This file is frozen: it is hashed in
`manifest/frozen-anchors.json`; any change needs an owner-approved versioned successor.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped BigOperators

namespace KAM.Planetary

/-- Genuine all-time fixed-center equations, obtained by differentiating Hfixed. -/
def IsFixedSolution {n : ℕ} (G m0 : ℝ) (m : Fin n → ℝ) (eps : ℝ)
    (Q V : ℝ → Fin n → (Fin 2 → ℝ)) : Prop :=
  (∀ t i, 0 < planeLength (Q t i)) ∧
  (∀ t i j, i ≠ j → 0 < planeLength (Q t j - Q t i)) ∧
  (∀ t i, HasDerivAt (fun s => Q s i) (V t i) t) ∧
  (∀ t i, HasDerivAt (fun s => V s i)
    ((-G * m0 / planeLength (Q t i) ^ 3) • Q t i +
      eps • ∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
        (G * m j / planeLength (Q t j - Q t i) ^ 3) • (Q t j - Q t i)) t)

end KAM.Planetary

end
