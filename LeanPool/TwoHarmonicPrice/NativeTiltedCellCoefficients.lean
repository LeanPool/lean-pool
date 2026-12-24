/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.RCLike.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The literal positive-noise mobility and current of Appendix B's tilted cell

These are coefficients of the source's two-dimensional model. This module
checks their strict ellipticity, Brownian factor and physical energy density;
it does not assert existence, stationarity or a correlation resolvent law.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped Matrix

namespace C201.AppendixB.Cell

/-- The actual mobility at a point with density rho. -/
def tiltedCellMobility (rho m eps : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(m + eps) / rho, m / rho; m / rho, m / rho]

/-- The two equal current components in the cell. -/
def tiltedCellCurrent (rho b : ℝ) : Fin 2 → ℝ :=
  ![b / rho, b / rho]

/-- A rectangular-coordinate Brownian factor of the literal cell mobility. -/
def tiltedCellFactor (rho m eps : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.sqrt eps / Real.sqrt rho, Real.sqrt m / Real.sqrt rho;
    0, Real.sqrt m / Real.sqrt rho]

/-- The density times mobility is precisely the constant source matrix. -/
theorem tiltedCellMobility_density (rho m eps : ℝ) (hrho : rho ≠ 0) :
    rho • tiltedCellMobility rho m eps = !![m + eps, m; m, m] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tiltedCellMobility]
  all_goals field_simp [hrho]

/-- The density times current is the constant divergence-free flux. -/
theorem tiltedCellCurrent_density (rho b : ℝ) (hrho : rho ≠ 0) :
    rho • tiltedCellCurrent rho b = ![b, b] := by
  ext i
  fin_cases i <;> simp [tiltedCellCurrent]
  all_goals field_simp [hrho]

/-- The quadratic form splits into the visible positive noise and cell motion. -/
theorem tiltedCellMobility_quadratic (rho m eps : ℝ) (x : Fin 2 → ℝ) :
    dotProduct x ((tiltedCellMobility rho m eps).mulVec x) =
      (eps * (x 0) ^ 2 + m * (x 0 + x 1) ^ 2) / rho := by
  simp [tiltedCellMobility, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- Every positive smoothing and positive relative noise is strictly elliptic. -/
theorem tiltedCellMobility_posDef {rho m eps : ℝ} (hrho : 0 < rho) (hm : 0 < m)
    (heps : 0 < eps) : (tiltedCellMobility rho m eps).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [tiltedCellMobility, Matrix.conjTranspose]
  · intro x hx
    have hz : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hx
      ext i
      fin_cases i <;> simp [h]
    rw [star_trivial, tiltedCellMobility_quadratic]
    apply div_pos _ hrho
    rcases hz with h0 | h1
    · exact
        add_pos_of_pos_of_nonneg (mul_pos heps (sq_pos_of_ne_zero h0))
          (mul_nonneg hm.le (sq_nonneg _))
    · by_cases h0 : x 0 = 0
      · simpa [h0] using mul_pos hm (sq_pos_of_ne_zero h1)
      · exact
          add_pos_of_pos_of_nonneg (mul_pos heps (sq_pos_of_ne_zero h0))
            (mul_nonneg hm.le (sq_nonneg _))

/-- An explicit inverse, used only under the physical positive parameters. -/
theorem tiltedCellMobility_inv {rho m eps : ℝ} (hrho : rho ≠ 0) (hm : m ≠ 0)
    (heps : eps ≠ 0) :
    (tiltedCellMobility rho m eps)⁻¹ =
      !![rho / eps, -rho / eps; -rho / eps, rho * (m + eps) / (m * eps)] := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tiltedCellMobility, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals field_simp [hrho, hm, heps]
  all_goals ring

/-- The physical density-weighted inverse-mobility energy is independent of rho
and of the added positive relative noise. -/
theorem tiltedCellCurrent_energy {rho m eps b : ℝ} (hrho : rho ≠ 0) (hm : m ≠ 0)
    (heps : eps ≠ 0) :
    rho *
        dotProduct (tiltedCellCurrent rho b)
          (((tiltedCellMobility rho m eps)⁻¹).mulVec (tiltedCellCurrent rho b)) =
      b ^ 2 / m := by
  rw [tiltedCellMobility_inv hrho hm heps]
  simp [tiltedCellCurrent, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  field_simp [hrho, hm, heps]
  ring

/-- The literal Brownian coefficient has the required mobility covariance. -/
theorem tiltedCellFactor_mul_transpose {rho m eps : ℝ} (hrho : 0 < rho) (hm : 0 ≤ m)
    (heps : 0 ≤ eps) :
    tiltedCellFactor rho m eps * (tiltedCellFactor rho m eps).transpose =
      tiltedCellMobility rho m eps := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tiltedCellFactor, tiltedCellMobility, Matrix.mul_apply, Fin.sum_univ_two, ← pow_two,
      div_pow, Real.sq_sqrt hrho.le, Real.sq_sqrt hm, Real.sq_sqrt heps]
  ring

/-- The cell entropy-to-mobility limit has exactly the source's cost 4u²/l². -/
theorem tiltedCellCurrent_normalized_cost {m l u : ℝ} (hm : m ≠ 0) (hl : l ≠ 0) :
    (2 * m * u / l) ^ 2 / m ^ 2 = 4 * u ^ 2 / l ^ 2 := by
  field_simp [hm, hl]
  ring

end C201.AppendixB.Cell
