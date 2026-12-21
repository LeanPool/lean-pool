/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

/-
Copyright 2026 Yuchen Liao
SPDX-License-Identifier: Apache-2.0
-/
module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

import Mathlib.Tactic

/-! # Airy negative energy -/

@[expose] public section

namespace PathLaws

/-- Energy estimate for solutions of the transformed Airy ODE, used for the
negative Airy and derivative bounds in Dauvergne–Virág, Corollary 5.6. -/
theorem airy_normalized_energy_bounded (g h : ℝ → ℝ)
    (hg : ∀ x : ℝ, 0 < x → HasDerivAt g (Real.sqrt x * h x) x)
    (hh : ∀ x : ℝ, 0 < x →
      HasDerivAt h (-Real.sqrt x * (1 + 5 / (16 * x ^ 3)) * g x) x) :
    let E := fun x : ℝ => h x ^ 2 + (1 + 5 / (16 * x ^ 3)) * g x ^ 2
    ∀ x : ℝ, 1 ≤ x →
      E x ≤ E 1 ∧ |g x| ≤ Real.sqrt (E 1) ∧ |h x| ≤ Real.sqrt (E 1) := by
  let E := fun x : ℝ => h x ^ 2 + (1 + 5 / (16 * x ^ 3)) * g x ^ 2
  change ∀ x : ℝ, 1 ≤ x →
    E x ≤ E 1 ∧ |g x| ≤ Real.sqrt (E 1) ∧ |h x| ≤ Real.sqrt (E 1)
  have hEder : ∀ y : ℝ, 0 < y →
      HasDerivAt E (-15 / (16 * y ^ 4) * g y ^ 2) y := by
    intro y hy
    have hq : HasDerivAt (fun t : ℝ => 1 + 5 / (16 * t ^ 3))
        (-15 / (16 * y ^ 4)) y := by
      convert (hasDerivAt_const y (1 : ℝ)).add
        ((hasDerivAt_const y (5 / 16 : ℝ)).div
          (hasDerivAt_pow 3 y) (pow_ne_zero 3 hy.ne')) using 1
      · funext t
        simp only [Pi.add_apply, Pi.div_apply]
        ring
      · field_simp
        ring
    -- The two ODE derivative terms cancel, leaving only the derivative of q.
    convert ((hh y hy).pow 2).add (hq.mul ((hg y hy).pow 2)) using 1
    · simp only [Pi.pow_apply]
      ring
  have hEcont : ContinuousOn E (Set.Ioi 0) := by
    intro y hy
    exact (hEder y hy).continuousAt.continuousWithinAt
  have hEanti : AntitoneOn E (Set.Ioi 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi 0) hEcont
      (fun y hy => (hEder y (interior_subset hy)).differentiableAt.differentiableWithinAt)
    intro y hy
    have hypos : 0 < y := interior_subset hy
    rw [(hEder y hypos).deriv]
    have hcoef : -15 / (16 * y ^ 4) ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg
      · norm_num
      · positivity
    -- The remaining derivative is nonpositive since the square is nonnegative.
    exact mul_nonpos_of_nonpos_of_nonneg hcoef (sq_nonneg (g y))
  intro x hx
  have hxpos : 0 < x := by linarith
  -- Monotonicity compares the energy at x with its value at 1.
  have hEx : E x ≤ E 1 :=
    hEanti (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num)
      (show x ∈ Set.Ioi 0 from hxpos) hx
  have hqx : 1 ≤ 1 + 5 / (16 * x ^ 3) := by
    have : 0 ≤ 5 / (16 * x ^ 3) := by positivity
    linarith
  have hgx2 : g x ^ 2 ≤ E x := by
    have hprod : g x ^ 2 ≤ (1 + 5 / (16 * x ^ 3)) * g x ^ 2 := by
      have hmul := mul_nonneg (sub_nonneg.mpr hqx) (sq_nonneg (g x))
      nlinarith
    dsimp [E]
    nlinarith [sq_nonneg (h x)]
  have hhx2 : h x ^ 2 ≤ E x := by
    have hqnonneg : 0 ≤ 1 + 5 / (16 * x ^ 3) := by linarith
    have hprod := mul_nonneg hqnonneg (sq_nonneg (g x))
    dsimp [E]
    nlinarith
  -- Both squares are bounded by E(x) ≤ E(1). Taking square roots gives the absolute bounds.
  refine ⟨hEx, ?_, ?_⟩
  · calc
      |g x| = Real.sqrt (g x ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (E 1) := Real.sqrt_le_sqrt (hgx2.trans hEx)
  · calc
      |h x| = Real.sqrt (h x ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (E 1) := Real.sqrt_le_sqrt (hhx2.trans hEx)

end PathLaws
