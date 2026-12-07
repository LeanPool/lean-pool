/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FixedTargetFourierLimits.TargetMargin
public import LeanPool.FixedTargetFourierLimits.LocalTargetLog

/-! Noisy Margin for the selected C153 scope. -/

@[expose] public section

open Filter Complex
open scoped Topology

namespace C153.NoisyMargin

/-- The complex unit-circle parametrization used to evaluate the noisy-shift branch. -/
noncomputable def ζ (θ : ℝ) : ℂ := Complex.exp ((θ : ℂ) * Complex.I)

theorem branch_on_circle (D θ : ℝ) (hlo : -Real.pi < θ)
    (hhi : θ ≤ Real.pi) :
    C153.LocalTargetLog.noisyShiftBranch D (ζ θ) =
      (D * (2 * Real.cos θ - 2) : ℝ) + (θ : ℂ) * Complex.I := by
  have hlog : Complex.log (ζ θ) = (θ : ℂ) * Complex.I := by
    apply Complex.log_exp
    · simpa using hlo
    · simpa using hhi
  have hinv : (ζ θ) ^ (-1 : ℤ) = Complex.exp ((-θ : ℝ) * Complex.I) := by
    simp [ζ, ← Complex.exp_neg]
  simp only [C153.LocalTargetLog.noisyShiftBranch, hlog, hinv]
  rw [show ζ θ = (Real.cos θ : ℂ) + Real.sin θ * Complex.I by
        simp [ζ, Complex.exp_mul_I]]
  rw [show Complex.exp ((-θ : ℝ) * Complex.I) =
        (Real.cos θ : ℂ) - Real.sin θ * Complex.I by
        calc
          _ = (Real.cos (-θ) : ℂ) + Real.sin (-θ) * Complex.I := by
            rw [Complex.exp_mul_I]
            simp
          _ = _ := by simp [Real.cos_neg, Real.sin_neg]; ring]
  push_cast
  ring

theorem real_component_hasDerivAt_zero (D : ℝ) :
    HasDerivAt (fun θ : ℝ => D * (2 * Real.cos θ - 2)) 0 0 := by
  convert ((Real.hasDerivAt_cos 0).const_mul (2 * D)).sub_const (2 * D) using 1
  · funext θ
    ring
  · simp

/-- The positive argument of the chosen root of unity of order `n + 3`. -/
noncomputable def angle (n : ℕ) : ℝ := 2 * Real.pi / ((n : ℝ) + 3)

/-- The real sector coefficient given by the cyclic quotient state count plus one. -/
def coeff (q n : ℕ) : ℝ :=
  (Fintype.card (ZMod (n + 3) × Fin q) + 1 : ℕ)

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

private theorem angle_tendsto : Tendsto angle atTop (𝓝 0) := by
  have hd : Tendsto (fun n : ℕ => (n : ℝ) + 3) atTop atTop :=
    tendsto_atTop_add_const_right atTop 3 tendsto_natCast_atTop_atTop
  change Tendsto (fun n : ℕ => (2 * Real.pi) / ((n : ℝ) + 3)) atTop (𝓝 0)
  exact tendsto_const_nhds.div_atTop hd

private theorem coeff_angle_bounded (q : ℕ) :
    IsBoundedUnder (· ≤ ·) atTop
      ((‖·‖) ∘ (fun n : ℕ => coeff q n * angle n)) := by
  apply isBoundedUnder_of
  refine ⟨2 * Real.pi * ((q : ℝ) + 1), ?_⟩
  intro n
  have hn : 0 < (n : ℝ) + 3 := by positivity
  have hq : 0 ≤ (q : ℝ) := by positivity
  have hp := Real.pi_pos
  have ha : 0 ≤ angle n := (angle_pos n).le
  have hc : 0 ≤ coeff q n := by unfold coeff; positivity
  have hnorm : ‖coeff q n * angle n‖ = coeff q n * angle n := by
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hc ha)]
  change ‖coeff q n * angle n‖ ≤ _
  rw [hnorm]
  simp only [coeff, Fintype.card_prod, ZMod.card, Fintype.card_fin,
    Nat.cast_add, Nat.cast_one] at *
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
  unfold angle
  rw [← mul_div_assoc]
  apply (div_le_iff₀ hn).2
  nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) + 2 by positivity)
    (show 0 ≤ 2 * Real.pi by positivity)]

theorem eventual_noisy_margin (D : ℝ) (q : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      coeff q n *
        (-(C153.LocalTargetLog.noisyShiftBranch D (ζ (angle n))).re) +
        |(C153.LocalTargetLog.noisyShiftBranch D (ζ (angle n))).im|
          < 2 * Real.pi := by
  have h := C153TargetMargin.eventual_strict_margin
    (fun θ : ℝ => D * (2 * Real.cos θ - 2)) (fun θ : ℝ => θ)
    angle (coeff q)
    (by simp) (real_component_hasDerivAt_zero D)
    (by simp) continuousAt_id
    angle_tendsto
    (Filter.Eventually.of_forall fun n => ne_of_gt (angle_pos n))
    (coeff_angle_bounded q)
  filter_upwards [h] with n hn
  have hf := branch_on_circle D (angle n)
    (lt_trans (neg_lt_zero.mpr Real.pi_pos) (angle_pos n)) (angle_lt_pi n).le
  have hre : (C153.LocalTargetLog.noisyShiftBranch D (ζ (angle n))).re =
      D * (2 * Real.cos (angle n) - 2) := by
    have := congrArg Complex.re hf
    simpa only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
      sub_zero, zero_mul, add_zero] using this
  have him : (C153.LocalTargetLog.noisyShiftBranch D (ζ (angle n))).im =
      angle n := by
    rw [hf]
    simp
  simpa only [hre, him] using hn

/-- The DRE1 noisy-shift target has the strict alias-exclusion margin with the
actual finite cyclic-quotient coefficient. The root order is m = n+3, so m≥3.
The inequality itself holds for every real D; the physical source uses D>0. -/
theorem eventual_noisy_shift_margin (D : ℝ) (q : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      ((Fintype.card (ZMod (n + 3) × Fin q) + 1 : ℕ) : ℝ) *
        (-(C153.LocalTargetLog.noisyShiftBranch D
          (Complex.exp (((2 * Real.pi / ((n : ℝ) + 3) : ℝ) : ℂ) * Complex.I))).re) +
        |(C153.LocalTargetLog.noisyShiftBranch D
          (Complex.exp (((2 * Real.pi / ((n : ℝ) + 3) : ℝ) : ℂ) * Complex.I))).im|
        < 2 * Real.pi := by
  simpa only [coeff, angle, ζ] using eventual_noisy_margin D q

theorem exp_branch_eq_noisy_shift_at_root (D : ℝ) (n : ℕ) :
    Complex.exp (C153.LocalTargetLog.noisyShiftBranch D
      (Complex.exp (((2 * Real.pi / ((n : ℝ) + 3) : ℝ) : ℂ) * Complex.I))) =
    C153.LocalTargetLog.noisyShiftTarget D
      (Complex.exp (((2 * Real.pi / ((n : ℝ) + 3) : ℝ) : ℂ) * Complex.I)) := by
  exact C153.LocalTargetLog.exp_noisyShiftBranch_eq_target D
    (Complex.exp_ne_zero _)

theorem root_order (n : ℕ) :
    (Complex.exp (((2 * Real.pi / ((n : ℝ) + 3) : ℝ) : ℂ) * Complex.I)) ^
      (n + 3) = 1 := by
  rw [← Complex.exp_nat_mul]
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


end C153.NoisyMargin
