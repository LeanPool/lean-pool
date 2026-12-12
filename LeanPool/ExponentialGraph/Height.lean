/-
Copyright (c) 2026 Quanyu Tang, Lei Wu, and Shenhao Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang, Lei Wu, and Shenhao Xu
-/

/- Modified by Lean Pool for its pinned Lean and Mathlib versions. -/

module

public import LeanPool.ExponentialGraph.TupleField
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Hypotheses
import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Basic
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Exp
import Mathlib.Tactic.Inclusion.Extension.Interval.BinarySplit
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Echelon.Zsqrtd

/-! # The height in the statement and the simple-field formula -/

public section

namespace ExponentialGraph
open IntermediateField
open scoped NumberField

/-- The height appearing in the statement is exactly the unnormalized logarithmic
height of the generator in `ℚ(z)`, divided by the degree of `ℚ(z)`. -/
theorem absLogHeight_eq_simple (z : {z : ℂ // IsIntegral ℚ z}) :
    letI : FiniteDimensional ℚ ℚ⟮(z : ℂ)⟯ := adjoin.finiteDimensional z.property
    letI : NumberField ℚ⟮(z : ℂ)⟯ := {}
    NumberField.absLogHeight₁ (z : ℂ) =
      Height.logHeight₁ (AdjoinSimple.gen ℚ (z : ℂ)) / (Module.finrank ℚ ℚ⟮(z : ℂ)⟯ : ℝ) := by
  let : FiniteDimensional ℚ ℚ⟮(z : ℂ)⟯ := adjoin.finiteDimensional z.property
  let : NumberField ℚ⟮(z : ℂ)⟯ := {}
  rw [NumberField.absLogHeight₁, NumberField.absMulHeight₁, dite_eq_left z.property,
    Real.log_rpow (Height.mulHeight₁_pos _), Height.logHeight₁_eq_log_mulHeight₁, div_eq_mul_inv,
    mul_comm]

/-- The maximum of the coordinate heights bounds each coordinate height. -/
theorem absLogHeight_le_maxHeight {n : ℕ} (γ : AlgebraicTuple n) (j : Vars n) :
    NumberField.absLogHeight₁ (γ j : ℂ) ≤ maxHeight γ := by
  exact Finite.le_ciSup_of_le j le_rfl

end ExponentialGraph
