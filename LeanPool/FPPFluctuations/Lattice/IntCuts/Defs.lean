/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntCoordinates.Frame

/-! Walk decompositions and eligible cuts in the intrinsic chart. -/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

/-- Walk pieces between the successive faces of k strips of equal length. -/
structure IntCutWalks (N k : ℕ) where
  /-- Height of the walk on each cut, including the two endpoints. -/
  height : Fin (k + 1) → ℤ
  /-- Walk between the vertices of each pair of consecutive cuts. -/
  piece : ∀ j : Fin k, (latticeGraph 1).Walk
    (vtx ((j.val : ℤ) * N) (height j.castSucc))
    (vtx ((j.val : ℤ) * N + N) (height j.succ))

/-- The eligible steps of a fixed decomposition in the long-scale chart. -/
@[expose] noncomputable def intEligibleCuts (μ : PtNorm 1) (t b q w M : ℝ) (hw : 0 < w)
    {N k : ℕ} (W : IntCutWalks N k) (ω : Config 1) : Finset (Fin k) := by
  classical
  exact Finset.univ.filter fun j =>
    let a : ℤ := (j.val : ℤ) * N
    let x := vtx a (W.height j.castSucc)
    let y := vtx (a + N) (W.height j.succ)
    |intSpace t w hw y.1 (y.2 0) - intSpace t w hw x.1 (x.2 0)| ≤ M ∧
      -(M * q) ≤ (walkCost ω (W.piece j) : ℝ) - scLinear μ t b (y - x)

/-- A minimum-cost decomposition with bounded cuts and at least half the steps eligible. -/
@[expose] def intGoodCuts (μ : PtNorm 1) (t b q w M A : ℝ) (hw : 0 < w)
    (N k : ℕ) : Set (Config 1) :=
  {ω | ∃ W : IntCutWalks N k,
    W.height 0 = 0 ∧ W.height (Fin.last k) = round (((k * N : ℕ) : ℝ) * t) ∧
    (∑ j : Fin k, walkCost ω (W.piece j)) = passageTime ω 0
      (vtx (k * N : ℕ) (round (((k * N : ℕ) : ℝ) * t))) ∧
    (∀ j : Fin (k + 1), |intSpace t w hw ((j.val : ℤ) * N) (W.height j)| ≤
      A * (k : ℝ) ^ (1 / 5 : ℝ)) ∧
    k ≤ 2 * (intEligibleCuts μ t b q w M hw W ω).card}

end FPPLattice
