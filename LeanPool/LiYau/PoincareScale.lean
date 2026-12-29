/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.IntrinsicA

/-! # Uniform exponential dependence of the same-ball Poincaré constant -/

@[expose] public section

open Real
namespace LiYau
noncomputable section

variable {A δ θ r q u : ℝ}

theorem vg_scale (hA : 0 < A) (hδ : 0 < δ) (hθ : 0 < θ) (hu : 0 ≤ u) (q b : ℝ) :
    vg A δ θ (q*(1+u)) (b*(1+u)) ≤ vg A δ θ q b * exp ((2*A/δ+b)*u) := by
  have i : (1+u)^2 ≤ exp u ^ 2 := by
    gcongr
    linarith [Real.add_one_le_exp u]
  have z : 0 ≤ δ/(4*θ)*q^2 := by positivity
  have j : 1 + δ / (4*θ) * (q*(1+u))^2 ≤ (1 + δ / (4*θ)*q^2) * (exp u)^2 := by
    rw [mul_pow,← mul_assoc,add_mul,one_mul]
    exact add_le_add (by nlinarith) (mul_le_mul_of_nonneg_left i z)
  unfold vg
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) j (by positivity : 0 ≤ A/δ))
      (by norm_num : (0:ℝ) ≤ 4)) (by positivity)) ?_
  rw [Real.mul_rpow (by positivity) (sq_nonneg _),← Real.exp_natCast_mul,← Real.exp_mul,
    mul_assoc (4:ℝ)]
  simp only [mul_assoc,← Real.exp_add]
  push_cast
  exact le_of_eq (by ring_nf)

/-- The product of the volume-comparison factors, with lower bound one. -/
def ballFactor (A δ θ : ℝ) :=
  max 1 (vg A δ θ (12*lam A δ) 3 * vg A δ θ 2 4)

/-- The coefficient controlling the curvature-dependent growth of the ball estimate. -/
def ballRate (A δ : ℝ) := 2*A/δ + 7

/-- The combined constant in the scale-dependent ball Poincaré inequality. -/
def ballConstant (A δ θ : ℝ) :=
  max (ballRate A δ) (8 * (4 * (1 + 2 * √A) / m0 A δ) * ballFactor A δ θ)


theorem ballRate_pos (hA : 0 < A) (hδ : 0 < δ) : 0 < ballRate A δ := by
  unfold ballRate
  positivity

theorem ballConstant_pos (hA : 0 < A) (hδ : 0 < δ) (θ : ℝ) : 0 < ballConstant A δ θ :=
  (ballRate_pos hA hδ).trans_le (le_max_left _ _)

theorem vg_pair (hA : 0 < A) (hδ : 0 < δ) (hθ : 0 < θ) (hu : 0 ≤ u) :
    vg A δ θ (12*lam A δ*(1+u)) (3*(1+u)) * vg A δ θ 2 (4*(1+u)) ≤
      ballFactor A δ θ * exp (ballRate A δ*u) := by
  have j : vg A δ θ 2 (4*(1+u)) = vg A δ θ 2 4 * exp (4*u) := by
    unfold vg
    rw [mul_assoc _ (exp _) (exp _),← Real.exp_add]
    ring_nf
  rw [j]
  have i := vg_pos (A := A) hδ hθ 2 4
  refine le_trans (mul_le_mul_of_nonneg_right (vg_scale hA hδ hθ hu (12*lam A δ) 3)
    (by positivity)) ?_
  rw [mul_mul_mul_comm,← Real.exp_add,show (2*A/δ+3)*u + 4*u = ballRate A δ*u by
    unfold ballRate; ring]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le

theorem poincare_factor (hA : 0 < A) (hδ : 0 < δ) (hθ : 0 < θ) (hu : 0 ≤ u)
    (hr : 0 < r) (hq : 1 ≤ q) :
    ENNReal.ofReal (8 * (4 * (1 + 2 * √A) / m0 A δ) * r) ^ q *
      (ENNReal.ofReal (vg A δ θ (12*lam A δ*(1+u)) (3*(1+u))) *
        ENNReal.ofReal (vg A δ θ 2 (4*(1+u)))) ≤
    ENNReal.ofReal (ballConstant A δ θ * r * exp (ballConstant A δ θ * u)) ^ q := by
  have i : 1 ≤ ballFactor A δ θ := le_max_left _ _
  have j := ballRate_pos hA hδ
  have k := m0_pos A δ
  have l : 1 ≤ ballFactor A δ θ * exp (ballRate A δ*u) :=
    one_le_mul_of_one_le_of_one_le i (Real.one_le_exp (by positivity))
  rw [← ENNReal.ofReal_mul (vg_pos hδ hθ _ _).le]
  refine le_trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal (vg_pair hA hδ hθ hu)) _) ?_
  have e := ENNReal.rpow_le_rpow_of_exponent_le (ENNReal.one_le_ofReal.mpr l) hq
  rw [ENNReal.rpow_one] at e
  refine le_trans (mul_le_mul_right e _) ?_
  rw [← ENNReal.mul_rpow_of_nonneg _ _ (by linarith : 0 ≤ q),← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.rpow_le_rpow _ (by linarith)
  apply ENNReal.ofReal_le_ofReal
  rw [← mul_assoc,mul_right_comm _ r]
  have h : ballRate A δ ≤ ballConstant A δ θ := le_max_left _ _
  have w := j.trans_le h
  exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) hr.le)
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h hu)) (exp_pos _).le (by positivity)

end
end LiYau
