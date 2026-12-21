/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Boundary.Degree
public import LeanPool.KPZDirectedLandscape.TASEP.Config.Coordinates
public import LeanPool.KPZDirectedLandscape.TASEP.RightHit.RightWalk
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Probability.ConditionalProbability

/-! The boundary kernel and the recursion for strict hits in MQR (2.21) and (2.25). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
/-- The descending walk can hit at its starting point. Every point at or below
the terminal barrier is outside the range of any future strict hit. -/
noncomputable def strictHitSum (lower : ℤ) (reward : ℕ+ → ℤ → ℝ) :
    List ℤ → ℤ → ℝ
  | [], _ => 0
  | b :: bs, z =>
    if b < z then reward ⟨bs.length + 1, Nat.succ_pos _⟩ z
    else ∑ w ∈ Finset.Ioo lower z, qPower 1 z w * strictHitSum lower reward bs w

open Classical in
/-- The boundary modes, summed with the free geometric powers. -/
noncomputable def boundaryKernel {N : ℕ} (y : Config N) (n : Fin N) (x z : ℤ) : ℝ :=
  ∑ j ∈ Finset.Iic n, qPower (j.val + 1) x (y.val j) *
    (2 : ℝ) ^ z * boundaryPolynomial
      ((Finset.Ioc j n).sort (· ≥ ·) |>.map y.val) (y.val j) z

end KPZDirectedLandscape.TASEP
