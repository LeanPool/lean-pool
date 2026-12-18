/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Subdirect.Lower
public import Mathlib.Algebra.Lie.BaseChange
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Algebra.Rat

/-! # Real extension of horizontal functionals -/

@[expose] public section
noncomputable section

open scoped TensorProduct
namespace Chowla.Subdirect

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L]

/-- Real-linear extension of a rational functional. -/
def realForm (χ : L →ₗ[ℚ] ℚ) : (ℝ ⊗[ℚ] L) →ₗ[ℝ] ℝ :=
  (TensorProduct.AlgebraTensorModule.rid ℚ ℝ ℝ).toLinearMap.comp (χ.baseChange ℝ)

@[simp] theorem realForm_tmul (χ : L →ₗ[ℚ] ℚ) (r : ℝ) (x : L) :
    realForm χ (r ⊗ₜ[ℚ] x) = r * χ x := by
  change χ x • r = _
  rw [Rat.smul_def, mul_comm]

theorem realForm_lie {χ : L →ₗ[ℚ] ℚ} (h : Horizontal χ) (x y : ℝ ⊗[ℚ] L) :
    realForm χ ⁅x, y⁆ = 0 := by
  induction x using TensorProduct.inductionOn with
  | tmul r x =>
    induction y using TensorProduct.inductionOn with
    | tmul t y =>
      rw [LieAlgebra.ExtendScalars.bracket_tmul, realForm_tmul, h, Rat.cast_zero, mul_zero]
    | add y z hy hz => rw [lie_add, map_add, hy, hz, add_zero]
  | add x y hx hy => rw [add_lie, map_add, hx, hy, add_zero]

end Chowla.Subdirect
