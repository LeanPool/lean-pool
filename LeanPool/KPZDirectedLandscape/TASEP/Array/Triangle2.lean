/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Array.Triangle
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Probability.ConditionalProbability

/-!
# Terminal determinant of a triangular array

The terminal determinant in BFPS (3.19) is kept generic in its column
functions. Equal terminal coordinates give equal rows of the determinant.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
/-- The determinant of the column functions evaluated along the terminal row. -/
noncomputable def arrayTerminalWeight {N : ℕ} (g : ℤ → Fin N → ℝ)
    (A : ParticleArray N) : ℝ :=
  (Matrix.of fun (i j : Fin N) => g (arrayTop A i) j).det

open Classical in
theorem arrayTerminalWeight_zero_of_collision {N : ℕ} (g : ℤ → Fin N → ℝ)
    (A : ParticleArray N) {i j : Fin N} (hij : i ≠ j) (h : arrayTop A i = arrayTop A j) :
    arrayTerminalWeight g A = 0 := by
  apply Matrix.det_zero_of_row_eq hij
  funext k
  exact congrArg (fun z => g z k) h

open Classical in
@[simp] theorem arrayTerminalWeight_empty (g : ℤ → Fin 0 → ℝ) (A : ParticleArray 0) :
    arrayTerminalWeight g A = 1 :=
  Matrix.det_isEmpty

end KPZDirectedLandscape.TASEP
