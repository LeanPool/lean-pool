/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Array.Constraints
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval
import Mathlib.Probability.ConditionalProbability

/-!
# Rectangles of triangular arrays

The finite spatial window of BFPS (3.20) bounds every coordinate in the
triangle by the same integer interval.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
/-- All arrays with coordinates in the closed interval from `L` to `U`. -/
noncomputable def rectangleArrays (N : ℕ) (L U : ℤ) : Finset (ParticleArray N) := by
  classical
  exact Fintype.piFinset (fun n : Fin N => Fintype.piFinset (fun _ : Fin (n.val + 1) => Finset.Icc L
    U))

open Classical in
@[simp] theorem mem_rectangleArrays {N : ℕ} {L U : ℤ} {A : ParticleArray N} :
    A ∈ rectangleArrays N L U ↔ ∀ n i, L ≤ A n i ∧ A n i ≤ U := by
  simp only [rectangleArrays, Fintype.mem_piFinset, Finset.mem_Icc]

end KPZDirectedLandscape.TASEP
