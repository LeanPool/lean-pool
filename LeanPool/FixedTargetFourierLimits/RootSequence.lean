/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic

/-! The common sequence of cyclic Fourier points of order `n + 3`. -/

@[expose] public section

noncomputable section
open Filter
open scoped Topology

namespace C153.CommonPhysicalZeros

/-- The DRE1 root of unity of order `n+3`. -/
def rootZ (n : ℕ) : ℂ :=
  Complex.exp (((2 * Real.pi / ((n : ℝ) + 3) : ℝ) : ℂ) * Complex.I)

/-- The selected root of unity represented as a complex unit. -/
def rootUnit (n : ℕ) : ℂˣ := Units.mk0 (rootZ n) (Complex.exp_ne_zero _)

theorem rootZ_norm (n : ℕ) : ‖rootZ n‖ = 1 := by
  simp [rootZ, Complex.norm_exp, Complex.mul_re, Complex.div_im]

theorem rootZ_order (n : ℕ) : rootZ n ^ (n + 3) = 1 := by
  unfold rootZ
  rw [← Complex.exp_natCast_mul]
  have hden : ((n : ℝ) + 3) ≠ 0 := by positivity
  have hdenC : ((n : ℂ) + 3) ≠ 0 := by exact_mod_cast hden
  have harg :
      ((n + 3 : ℕ) : ℂ) *
          (((2 * Real.pi / ((n : ℝ) + 3) : ℝ) : ℂ) * Complex.I) =
        2 * (Real.pi : ℂ) * Complex.I := by
    push_cast
    field_simp [hdenC]
  rw [harg]
  exact Complex.exp_two_pi_mul_I

private def angle (n : ℕ) : ℝ := 2 * Real.pi / ((n : ℝ) + 3)

private theorem angle_pos (n : ℕ) : 0 < angle n := by
  unfold angle
  positivity

private theorem angle_lt_pi (n : ℕ) : angle n < Real.pi := by
  have hp := Real.pi_pos
  have hn : 3 ≤ (n : ℝ) + 3 := by
    have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  unfold angle
  apply (div_lt_iff₀ (by positivity : 0 < (n : ℝ) + 3)).2
  nlinarith

theorem _root_.C153.LocalAnalyticIdentity.rootZ_tendsto_one : Tendsto rootZ atTop (𝓝 (1 : ℂ)) := by
  have hd : Tendsto (fun n : ℕ => (n : ℝ) + 3) atTop atTop :=
    tendsto_atTop_add_const_right atTop 3 tendsto_natCast_atTop_atTop
  have ha : Tendsto angle atTop (𝓝 (0 : ℝ)) := by
    change Tendsto (fun n : ℕ => (2 * Real.pi) / ((n : ℝ) + 3)) atTop (𝓝 0)
    exact tendsto_const_nhds.div_atTop hd
  have hc : Tendsto (fun n => ((angle n : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) := by
    exact (Complex.continuous_ofReal.tendsto 0).comp ha
  have hm : Tendsto (fun n => ((angle n : ℝ) : ℂ) * Complex.I) atTop
      (𝓝 (0 : ℂ)) := by
    simpa using hc.mul (tendsto_const_nhds (x := Complex.I))
  have he := Complex.continuous_exp.continuousAt.tendsto.comp hm
  change Tendsto (fun n : ℕ =>
    Complex.exp (((2 * Real.pi / ((n : ℝ) + 3) : ℝ) : ℂ) * Complex.I))
    atTop (𝓝 (1 : ℂ))
  simpa only [Function.comp_def, angle, Complex.exp_zero] using he

theorem _root_.C153.LocalAnalyticIdentity.rootZ_ne_one (n : ℕ) : rootZ n ≠ 1 := by
  have hs : 0 < Real.sin (angle n) :=
    Real.sin_pos_of_pos_of_lt_pi (angle_pos n) (angle_lt_pi n)
  have him0 : (rootZ n).im = Real.sin (angle n) := by
    simpa only [rootZ, angle] using Complex.exp_ofReal_mul_I_im (angle n)
  intro h
  have him := congrArg Complex.im h
  have him' : Real.sin (angle n) = 0 := by
    simpa only [him0, Complex.one_im] using him
  exact (ne_of_gt hs) him'

end C153.CommonPhysicalZeros
