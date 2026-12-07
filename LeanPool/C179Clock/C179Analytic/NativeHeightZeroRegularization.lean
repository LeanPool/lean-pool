/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Analytic.NativeHeightCosh
public import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Native Height Zero Regularization

Support for the physical clock synchronization theorem. -/

open scoped UpperHalfPlane

namespace C179Analytic

/-- The exact native height cosh multiplied by the height coordinate, with
its removable singularity filled at zero. -/
@[expose] public noncomputable def b1NativeHeightRegularization (x : ℝ) (p : ℍ) (z : ℂ) : ℂ :=
  ((((x - p.re : ℝ) : ℂ) ^ 2) + z ^ 2 + (p.im : ℂ) ^ 2) / (2 * (p.im : ℂ))

/-- A local holomorphic square-root choice at height zero for the exact
native model. Both exponent branches have an analytic unit factor, showing
a first-order pole for the plus sign and a first-order zero for the minus
sign. This is local at zero, not a continuation from the physical basepoint. -/
public theorem native_heightCosh_local_regularization_at_zero (x : ℝ) (p : ℍ) :
    let Q := b1NativeHeightRegularization x p
    Q 0 = (((x - p.re) ^ 2 + p.im ^ 2) / (2 * p.im) : ℝ) ∧
    0 < (Q 0).re ∧ AnalyticAt ℂ Q 0 ∧
    (∀ z : ℂ, z ≠ 0 → z * b1NativeHeightCosh x p z = Q z) ∧
    ∃ S : ℂ → ℂ, AnalyticAt ℂ S 0 ∧ S 0 = Q 0 ∧
      (∀ z, S z ^ 2 = Q z ^ 2 - z ^ 2) ∧
      let A := fun z => Q z + S z
      A 0 ≠ 0 ∧ AnalyticAt ℂ A 0 ∧ AnalyticAt ℂ (fun z => (A z)⁻¹) 0 ∧
      ∀ z : ℂ, z ≠ 0 →
        b1NativeHeightCosh x p z + S z / z = A z / z ∧
        b1NativeHeightCosh x p z - S z / z = z * (A z)⁻¹ ∧
        (b1NativeHeightCosh x p z + S z / z) *
          (b1NativeHeightCosh x p z - S z / z) = 1 := by
  intro Q
  have him : 0 < p.im := p.im_pos
  have hcim : (p.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr him.ne'
  have hden : (2 : ℂ) * (p.im : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hcim
  have hQ0 : Q 0 = (((x - p.re) ^ 2 + p.im ^ 2) / (2 * p.im) : ℝ) := by
    simp [Q, b1NativeHeightRegularization, Complex.ofReal_div, Complex.ofReal_add,
      Complex.ofReal_mul, Complex.ofReal_pow]
  have hQpos : 0 < (Q 0).re := by
    rw [hQ0, Complex.ofReal_re]
    positivity
  have hQnz : Q 0 ≠ 0 := by
    intro hh
    simp [hh] at hQpos
  have hZ : AnalyticAt ℂ (fun z : ℂ => z) 0 := analyticAt_id
  have hQ : AnalyticAt ℂ Q 0 := by
    unfold Q b1NativeHeightRegularization
    exact ((analyticAt_const.add (hZ.pow 2)).add analyticAt_const).div analyticAt_const hden
  have hQc (z : ℂ) (hz : z ≠ 0) : z * b1NativeHeightCosh x p z = Q z := by
    dsimp [Q, b1NativeHeightRegularization, b1NativeHeightCosh]
    field_simp
  refine ⟨hQ0, hQpos, hQ, hQc, ?_⟩
  let U : ℂ → ℂ := fun z => (Q z ^ 2 - z ^ 2) / (Q 0) ^ 2
  have hU0 : U 0 = 1 := by simp [U, hQnz]
  have hUslit : U 0 ∈ Complex.slitPlane := by simp [hU0]
  have hU : AnalyticAt ℂ U 0 :=
    ((hQ.pow 2).sub (hZ.pow 2)).div analyticAt_const (pow_ne_zero _ hQnz)
  let S : ℂ → ℂ := fun z => Q 0 * U z ^ (1/2 : ℂ)
  have hS : AnalyticAt ℂ S 0 := analyticAt_const.mul (hU.cpow analyticAt_const hUslit)
  have hS0 : S 0 = Q 0 := by simp [S, hU0]
  have hSsq (z : ℂ) : S z ^ 2 = Q z ^ 2 - z ^ 2 := by
    dsimp [S]
    rw [mul_pow, show (U z ^ (1/2 : ℂ)) ^ (2 : ℕ) = U z by
      simpa only [one_div] using Complex.cpow_ofNat_inv_pow (U z) 2]
    dsimp [U]
    field_simp
  refine ⟨S, hS, hS0, hSsq, ?_⟩
  let A := fun z => Q z + S z
  change A 0 ≠ 0 ∧ AnalyticAt ℂ A 0 ∧ AnalyticAt ℂ (fun z => (A z)⁻¹) 0 ∧ _
  have hA0 : A 0 ≠ 0 := by
    change Q 0 + S 0 ≠ 0
    rw [hS0, ← two_mul]
    exact mul_ne_zero (by norm_num) hQnz
  have hA : AnalyticAt ℂ A 0 := hQ.add hS
  refine ⟨hA0, hA, hA.inv hA0, ?_⟩
  intro z hz
  have hprod : A z * (Q z - S z) = z ^ 2 := by
    change (Q z + S z) * (Q z - S z) = z ^ 2
    calc
      _ = Q z ^ 2 - S z ^ 2 := by ring
      _ = _ := by rw [hSsq]; ring
  have hAz : A z ≠ 0 := by
    intro h
    exact pow_ne_zero 2 hz (by simpa [h] using hprod.symm)
  have hc : b1NativeHeightCosh x p z = Q z / z :=
    (eq_div_iff hz).mpr (by rw [mul_comm]; exact hQc z hz)
  have hplus : b1NativeHeightCosh x p z + S z / z = A z / z := by
    rw [hc, ← add_div]
  have hminus : b1NativeHeightCosh x p z - S z / z = z * (A z)⁻¹ := by
    rw [hc, ← sub_div]
    field_simp
    linear_combination hprod
  refine ⟨hplus, hminus, ?_⟩
  rw [hplus, hminus]
  field_simp

end C179Analytic
