/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for this import.
-- Only scalar rotations in turns are needed for finite matrices.
module

public import LeanPool.WhiteheadAsphericity.OAI.GroupTheory.Kervaire.Imports

/-! Rotations and spectral calculations for finite-dimensional operators. -/

@[expose] public section

namespace OAI.KervaireSpectral
noncomputable section

/-- The complex unit obtained by rotating through the specified number of full turns. -/
def scalarRotation (x : ℝ) : ℂ := Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I)

@[simp] theorem scalarRotation_zero : scalarRotation 0 = 1 := by simp [scalarRotation]

@[simp] theorem norm_scalarRotation (x : ℝ) : ‖scalarRotation x‖ = 1 := by
  simp [scalarRotation, Complex.norm_exp]

@[simp] theorem scalarRotation_add (x y : ℝ) :
    scalarRotation (x+y) = scalarRotation x * scalarRotation y := by
  simp only [scalarRotation, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

@[simp] theorem star_scalarRotation (x : ℝ) : star (scalarRotation x) = scalarRotation (-x) := by
  unfold scalarRotation
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg,
    mul_neg, neg_mul]

theorem scalarRotation_unitary (x : ℝ) : scalarRotation x ∈ unitary ℂ := by
  rw [Unitary.mem_iff]
  simp only [star_scalarRotation, ← scalarRotation_add, neg_add_cancel, add_neg_cancel,
    scalarRotation_zero, and_self]

end
end OAI.KervaireSpectral
