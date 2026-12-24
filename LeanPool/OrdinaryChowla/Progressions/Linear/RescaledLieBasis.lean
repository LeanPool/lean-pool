/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Adapted from openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
-- Modified for Lean Pool and the Lean 4.36 module system.

module

public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Basis.SMul
public import Mathlib.Tactic

/-! # Rescaled Lie Basis -/

@[expose] public section
namespace OAI

section

namespace Erdos3

open Module

variable {ι L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- Basis obtained by dividing each vector `e i` by the positive scale `d i`. -/
noncomputable def inverseScaledBasis (e : Basis ι ℝ L) (d : ι → ℝ)
    (hd : ∀ i, 0 < d i) : Basis ι ℝ L :=
  e.unitsSMul (fun i => (Units.mk0 (d i) (hd i).ne')⁻¹)

theorem inverseScaledBasis_apply (e : Basis ι ℝ L) (d : ι → ℝ)
    (hd : ∀ i, 0 < d i) (i : ι) :
    inverseScaledBasis e d hd i = (d i)⁻¹ • e i := by
  simp only [inverseScaledBasis, Basis.unitsSMul_apply, Units.smul_def,
    Units.val_inv_eq_inv_val, Units.val_mk0]

theorem inverseScaledBasis_repr (e : Basis ι ℝ L) (d : ι → ℝ)
    (hd : ∀ i, 0 < d i) (x : L) (i : ι) :
    (inverseScaledBasis e d hd).repr x i = d i * e.repr x i := by
  simp only [inverseScaledBasis, Basis.repr_unitsSMul, inv_inv,
    Units.smul_def, Units.val_mk0, smul_eq_mul]

theorem inverseScaledBasis_bracket (e : Basis ι ℝ L) (d : ι → ℝ)
    (hd : ∀ i, 0 < d i)
    (hcompat : ∀ i j k, e.repr ⁅e i, e j⁆ k ≠ 0 → d k = d i * d j)
    (i j k : ι) :
    (inverseScaledBasis e d hd).repr
      ⁅inverseScaledBasis e d hd i, inverseScaledBasis e d hd j⁆ k =
        e.repr ⁅e i, e j⁆ k := by
  rw [inverseScaledBasis_repr, inverseScaledBasis_apply, inverseScaledBasis_apply]
  simp only [smul_lie, lie_smul, map_smul, Finsupp.smul_apply, smul_eq_mul]
  by_cases h : e.repr ⁅e i, e j⁆ k = 0
  · simp only [h, mul_zero]
  · rw [hcompat i j k h]
    field_simp [(hd i).ne', (hd j).ne']

end Erdos3

end

end OAI
