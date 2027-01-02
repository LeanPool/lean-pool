/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Frames.Defs
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Matrices for frames, and perturbation law interface
-/

noncomputable section
open MeasureTheory Filter
open scoped BigOperators ENNReal NNReal RealInnerProductSpace
open Topology
open OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.BSD.RADCOM.Gauss
open scoped Matrix Matrix.Norms.Frobenius

namespace OAI.NumberTheory.BSD.RADCOM.Frames
public section

/-- Real square matrices of size `m`. -/
abbrev Mat (m : ℕ) := Matrix (Fin m) (Fin m) ℝ

variable {m : ℕ}

theorem mat_norm_sq (H : Mat m) : ‖H‖ ^ 2 = ∑ i, ∑ j, H i j ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp

theorem mat_one_sq : ‖(1 : Mat m)‖ ^ 2 = (m : ℝ) := by
  rw [mat_norm_sq]
  simp [Matrix.one_apply]

theorem mat_vec_sq (u v : Half m) :
    ‖Matrix.vecMulVec u v‖ ^ 2 = (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
  rw [mat_norm_sq, dotProduct, dotProduct, Finset.sum_mul]
  simp only [Matrix.vecMulVec_apply, mul_pow, Finset.mul_sum]
  simp only [sq]

namespace MatMeasure

/-- The Borel measurable space on `Mat m`. -/
scoped instance : MeasurableSpace (Mat m) := borel _

scoped instance : BorelSpace (Mat m) := ⟨rfl⟩

end MatMeasure

open scoped MatMeasure

/-- Perturbation law in dimension n^16. -/
structure Noise (n : ℕ) (δ : ℝ) where
  /-- The perturbation probability measure on matrices of size `n^16`. -/
  μ : Measure (Mat (n^16))
  [prob : IsProbabilityMeasure μ]
  [nice : Nice μ]
  support : ∀ᵐ A ∂μ, (A - 1).PosSemidef ∧ ‖A‖ ^ 2 ≤ 16 * ((n^16 : ℕ) : ℝ)
  shift {H : Mat (n^16)} (hs : H.IsSymm) (hH : ‖H‖ ≤ 1/(n : ℝ)^14)
      {f : Mat (n^16) → ℝ} {M : ℝ} (hf : Continuous f)
      (hb : ∀ A, |f A| ≤ M) :
    |avg μ (fun A ↦ f (A + H)) - avg μ f| ≤ δ * M

attribute [instance] Noise.prob Noise.nice

/-- Existence of perturbation laws. -/
@[expose] def HasNoise : Prop :=
  ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
    ∀ n, 0 < n → 0 ≤ δ n ∧ Nonempty (Noise n (δ n))

end
end OAI.NumberTheory.BSD.RADCOM.Frames
