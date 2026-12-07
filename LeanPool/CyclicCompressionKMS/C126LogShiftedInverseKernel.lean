/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.CyclicCompressionKMS.C126ResolventCompression
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Integral
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
public import Mathlib.LinearAlgebra.Matrix.Bilinear
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
Focused first-kernel probe, 2026-10-22. Only the scalar-kernel CFC identity
and rectangular isometry shift identities; no cutoff integral/log theorem.
-/

@[expose] public section

noncomputable section
open Matrix MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace C126LogCutoffDraft

variable {J K I : Type*} [Fintype J] [Fintype K] [Fintype I]
  [DecidableEq J] [DecidableEq K] [DecidableEq I]

/-- The shifted inverse at `x` minus the shifted inverse at one. -/
def kernel (t x : ℝ) : ℝ := (x + t)⁻¹ - (1 + t)⁻¹

/-- The matrix resolvent after subtracting the shifted scalar inverse times the identity. -/
def resolventKernel (X : Matrix I I ℂ) (t : ℝ) : Matrix I I ℂ :=
  (X + t • (1 : Matrix I I ℂ))⁻¹ - (1 + t)⁻¹ • (1 : Matrix I I ℂ)

omit [Fintype J] in
lemma compression_smul_one (V : Matrix K J ℂ) (hV : Vᴴ * V = 1) (r : ℝ) :
    Vᴴ * (r • (1 : Matrix K K ℂ)) * V = r • (1 : Matrix J J ℂ) := by
  simp [Matrix.mul_smul, Matrix.smul_mul, hV]

omit [Fintype J] in
lemma compression_shift (M : Matrix K K ℂ) (V : Matrix K J ℂ)
    (hV : Vᴴ * V = 1) (t : ℝ) :
    Vᴴ * (M + t • (1 : Matrix K K ℂ)) * V =
      Vᴴ * M * V + t • (1 : Matrix J J ℂ) := by
  rw [Matrix.mul_add, Matrix.add_mul, compression_smul_one V hV]

/-- First proposed focused compiler target. Only positive spectral
nonvanishing is new; inverse identification is an installed unconditional lemma. -/
lemma cfc_shifted_inverse_kernel (X : Matrix I I ℂ) (hX : X.PosDef)
    (t : ℝ) (ht : 0 ≤ t) :
    cfc (kernel t) X = resolventKernel X t := by
  have ha : IsSelfAdjoint X := hX.isHermitian
  have hn : ∀ x ∈ spectrum ℝ X, x + t ≠ 0 := by
    intro x hx
    rw [hX.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    exact ne_of_gt (add_pos_of_pos_of_nonneg (hX.eigenvalues_pos i) ht)
  have hc : ContinuousOn (fun x : ℝ => x + t) (spectrum ℝ X) :=
    (continuous_id.add continuous_const).continuousOn
  have hci : ContinuousOn (fun x : ℝ => (x + t)⁻¹) (spectrum ℝ X) :=
    hc.inv₀ hn
  have hi : cfc (fun x : ℝ => (x + t)⁻¹) X =
      (X + t • (1 : Matrix I I ℂ))⁻¹ := by
    rw [cfc_inv (fun x : ℝ => x + t) X hn hc ha,
      cfc_add_const t (fun x : ℝ => x) X continuous_id.continuousOn ha,
      cfc_id' ℝ X ha, Algebra.algebraMap_eq_smul_one,
      ← Matrix.nonsing_inv_eq_ringInverse]
  unfold kernel resolventKernel
  rw [cfc_sub (fun x : ℝ => (x + t)⁻¹) (fun _ : ℝ => (1 + t)⁻¹) X
    hci continuousOn_const, hi,
    cfc_const (1 + t)⁻¹ X ha, Algebra.algebraMap_eq_smul_one]



end C126LogCutoffDraft
