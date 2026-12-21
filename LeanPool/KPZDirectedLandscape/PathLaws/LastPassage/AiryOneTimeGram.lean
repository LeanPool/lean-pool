/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryKernelGaussianComplement
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Matrix.PosDef

/-!
The finite-square argument is adapted from Scott Armstrong,
`KPZDirectedLandscape/Airy/Gram/PositiveMatrices.lean`, at
https://github.com/scottnarmstrong/KPZ-directed-landscape/blob/9facc8a2301391f391fdee6c0897e3b1c270164c/lean/KPZDirectedLandscape/Airy/Gram/PositiveMatrices.lean.
SPDX-License-Identifier: Apache-2.0; see `docs/directed-landscape/ARMSTRONG-APACHE-2.0.txt`.
-/

@[expose] public section

namespace PathLaws

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

private theorem sample_sum_eq_integral {n : ℕ} (A : ℝ → ℝ)
    (hA : ∀ x y, IntegrableOn (fun u => A (x + u) * A (y + u)) (Ioi 0))
    (x a : Fin n → ℝ) :
    IntegrableOn (fun u => (∑ i, a i * A (x i + u)) ^ 2) (Ioi 0) ∧
    (∑ i, ∑ j, a i * (∫ u in Ioi (0 : ℝ), A (x i + u) * A (x j + u)) * a j) =
      ∫ u in Ioi (0 : ℝ), (∑ i, a i * A (x i + u)) ^ 2 := by
  -- Integrability of each weighted cell permits exchanging both finite sums and the integral.
  have hi (i j : Fin n) : IntegrableOn
      (fun u => a i * (A (x i + u) * A (x j + u)) * a j) (Ioi 0) :=
    ((hA (x i) (x j)).const_mul (a i)).mul_const (a j)
  -- Expand the square pointwise for the integrability transfer and integral identity.
  have hexpand (u : ℝ) : (∑ i, ∑ j, a i * (A (x i + u) * A (x j + u)) * a j) =
      (∑ i, a i * A (x i + u)) ^ 2 := by
    rw [pow_two, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hdouble : IntegrableOn
      (fun u => ∑ i, ∑ j, a i * (A (x i + u) * A (x j + u)) * a j) (Ioi 0) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j
  have hsquare : IntegrableOn (fun u => (∑ i, a i * A (x i + u)) ^ 2) (Ioi 0) := by
    apply hdouble.congr
    filter_upwards with u
    exact hexpand u
  refine ⟨hsquare, ?_⟩
  calc
    _ = ∑ i, ∑ j, ∫ u in Ioi (0 : ℝ),
        a i * (A (x i + u) * A (x j + u)) * a j := by
      simp only [integral_mul_const, integral_const_mul]
    _ = ∫ u in Ioi (0 : ℝ), ∑ i, ∑ j,
        a i * (A (x i + u) * A (x j + u)) * a j := by
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_finsetSum _ (fun j _ => hi i j)]
      · exact fun i _ => integrable_finsetSum _ fun j _ => hi i j
    _ = _ := by
      exact integral_congr_ae (Eventually.of_forall fun u => by
        dsimp only
        rw [hexpand])

/-- The physical Airy contour gives integrable spectral products and positive semidefinite
finite Gram matrices, following `physical_airyContour_nonpositive_clock` and Armstrong's
`Airy/Gram/PositiveMatrices.lean`. Their determinants are nonnegative. -/
theorem physical_airy_one_time_gram {n : ℕ} (x : Fin n → ℝ) :
    let A := fun u : ℝ => (2 * Real.pi)⁻¹ * ∫ t : ℝ,
      (Complex.exp ((1 + (t : ℂ)*Complex.I)^3/3 -
        (u : ℂ)*(1 + (t : ℂ)*Complex.I))).re
    let K := fun x y : ℝ => ∫ u in Ioi (0 : ℝ), A (x+u) * A (y+u)
    (∀ u : ℝ, Integrable (fun t : ℝ => (Complex.exp
      ((1 + (t : ℂ)*Complex.I)^3/3 - (u : ℂ)*(1 + (t : ℂ)*Complex.I))).re)) ∧
    (∀ s t : ℝ, IntegrableOn (fun u => A (s+u) * A (t+u)) (Ioi 0)) ∧
    (Matrix.of fun i j => K (x i) (x j)).PosSemidef ∧
    0 ≤ (Matrix.of fun i j => K (x i) (x j)).det := by
  -- The zero-clock specialization supplies the contour and product certificates.
  dsimp only
  let A := fun u : ℝ => (2 * Real.pi)⁻¹ * ∫ t : ℝ,
    (Complex.exp ((1 + (t : ℂ)*Complex.I)^3/3 -
      (u : ℂ)*(1 + (t : ℂ)*Complex.I))).re
  have hc := (physical_airyContour_nonpositive_clock (d := 0) le_rfl 0 0).1
  have hp (s t : ℝ) : IntegrableOn (fun u => A (s+u) * A (t+u)) (Ioi 0) := by
    simpa only [zero_mul, Real.exp_zero, one_mul] using
      (physical_airyContour_nonpositive_clock (d := 0) le_rfl s t).2.2.1
  change (∀ u : ℝ, Integrable (fun t : ℝ => (Complex.exp
    ((1 + (t : ℂ)*Complex.I)^3/3 - (u : ℂ)*(1 + (t : ℂ)*Complex.I))).re)) ∧
    (∀ s t : ℝ, IntegrableOn (fun u => A (s+u) * A (t+u)) (Ioi 0)) ∧
    (Matrix.of fun i j => ∫ u in Ioi (0 : ℝ), A (x i+u) * A (x j+u)).PosSemidef ∧
    0 ≤ (Matrix.of fun i j => ∫ u in Ioi (0 : ℝ), A (x i+u) * A (x j+u)).det
  -- Symmetry follows by commutativity; the quadratic form is an integral of a square.
  have hpsd : (Matrix.of fun i j => ∫ u in Ioi (0 : ℝ),
      A (x i+u) * A (x j+u)).PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, ?_⟩
    · ext i j
      simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
      exact integral_congr_ae (Eventually.of_forall fun u => mul_comm _ _)
    · intro a
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial, Finset.mul_sum,
        ← mul_assoc]
      rw [(sample_sum_eq_integral A hp x a).2]
      exact integral_nonneg fun u => sq_nonneg _
  -- Positive semidefinite real matrices have nonnegative determinant.
  exact ⟨hc, hp, hpsd, hpsd.det_nonneg⟩

end PathLaws
