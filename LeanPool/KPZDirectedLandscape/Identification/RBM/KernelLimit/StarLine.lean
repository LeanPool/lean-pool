/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.RBM.KernelLimit.Phase
public import LeanPool.KPZDirectedLandscape.Identification.RBM.TasepLimit.Defs
import LeanPool.KPZDirectedLandscape.Identification.RBM.KernelLimit.Recurrence
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# NQR's `ψ_n` as an integral over a vertical line

For `r > 0` and `n < T r²`,
`∫ z^n e^{T(z² − 1)/2 − w(z − 1)} dy = 2π e^{w − T/2} ψ_n(T, w)`, `z = r + iy`
(`integral_klPhase_vertical`). Both sides satisfy the same three-term recurrence in `n`.
-/

public section

open MeasureTheory Real

namespace KPZIdentification.RBM.KernelLimit

open KPZIdentification.RBM.Formula KPZIdentification.RBM.TasepLimit

theorem continuous_klPhase (T : ℝ) (n : ℕ) (w : ℝ) : Continuous (klPhase T n w) := by
  unfold klPhase
  fun_prop

theorem norm_klPhase_ofReal (T : ℝ) (n : ℕ) (w : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ‖klPhase T n w r‖ = r ^ n * Real.exp (T * (r ^ 2 - 1) / 2 - w * (r - 1)) := by
  rw [klPhase, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr,
    show (T : ℂ) * ((r : ℂ) ^ 2 - 1) / 2 - (w : ℂ) * ((r : ℂ) - 1) =
      ((T * (r ^ 2 - 1) / 2 - w * (r - 1) : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_exp_ofReal]

/-- Decay of the integrand along the vertical line. -/
theorem norm_klPhase_vertical_le (T : ℝ) (n : ℕ) (w : ℝ) {r : ℝ} (hr : 0 < r) (y : ℝ) :
    ‖klPhase T n w (r + y * Complex.I)‖ ≤
      ‖klPhase T n w r‖ * Real.exp (-((T - n / r ^ 2) / 2) * y ^ 2) := by
  rw [norm_klPhase_ofReal T n w hr.le, klPhase, norm_mul, norm_pow, Complex.norm_exp]
  have hz : ‖(r : ℂ) + y * Complex.I‖ ≤ r * Real.exp (y ^ 2 / (2 * r ^ 2)) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I, mul_pow, ← Real.exp_natCast_mul]
    have h := Real.add_one_le_exp (y ^ 2 / r ^ 2)
    have e : ((2 : ℕ) : ℝ) * (y ^ 2 / (2 * r ^ 2)) = y ^ 2 / r ^ 2 := by push_cast; field_simp
    rw [e]
    calc r ^ 2 + y ^ 2 = r ^ 2 * (y ^ 2 / r ^ 2 + 1) := by field_simp; ring
      _ ≤ _ := by gcongr
  have hre : ((T : ℂ) * (((r : ℂ) + y * Complex.I) ^ 2 - 1) / 2 -
      (w : ℂ) * ((r : ℂ) + y * Complex.I - 1)).re =
      T * (r ^ 2 - 1) / 2 - w * (r - 1) - T * y ^ 2 / 2 := by
    have : (T : ℂ) * (((r : ℂ) + y * Complex.I) ^ 2 - 1) / 2 -
        (w : ℂ) * ((r : ℂ) + y * Complex.I - 1) =
        ((T * (r ^ 2 - 1) / 2 - w * (r - 1) - T * y ^ 2 / 2 : ℝ) : ℂ) +
          ((T * r * y - w * y : ℝ) : ℂ) * Complex.I := by
      push_cast
      linear_combination (T : ℂ) * y ^ 2 / 2 * Complex.I_sq
    rw [this, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero,
      add_zero]
  rw [hre]
  calc ‖(r : ℂ) + y * Complex.I‖ ^ n *
        Real.exp (T * (r ^ 2 - 1) / 2 - w * (r - 1) - T * y ^ 2 / 2)
      ≤ (r * Real.exp (y ^ 2 / (2 * r ^ 2))) ^ n *
        Real.exp (T * (r ^ 2 - 1) / 2 - w * (r - 1) - T * y ^ 2 / 2) := by gcongr
    _ = r ^ n * Real.exp (T * (r ^ 2 - 1) / 2 - w * (r - 1)) *
        Real.exp (-((T - n / r ^ 2) / 2) * y ^ 2) := by
      rw [mul_pow, ← Real.exp_natCast_mul, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
      congr 2
      field_simp
      ring

theorem integrable_klPhase_vertical {T r : ℝ} (hr : 0 < r) {n : ℕ} (hn : (n : ℝ) < T * r ^ 2)
    (w : ℝ) : Integrable fun y : ℝ => klPhase T n w (r + y * Complex.I) := by
  have hb : 0 < (T - n / r ^ 2) / 2 := by
    have : (n : ℝ) / r ^ 2 < T := by rwa [div_lt_iff₀ (by positivity)]
    linarith
  refine ((integrable_exp_neg_mul_sq hb).const_mul ‖klPhase T n w r‖).mono' ?_
    (Filter.Eventually.of_forall fun y => norm_klPhase_vertical_le T n w hr y)
  exact ((continuous_klPhase T n w).comp (by fun_prop)).aestronglyMeasurable

private theorem kl_hasDerivAt_exp (T w r y : ℝ) :
    HasDerivAt (fun y : ℝ => Complex.exp ((T : ℂ) * (((r : ℂ) + y * Complex.I) ^ 2 - 1) / 2 -
        (w : ℂ) * ((r : ℂ) + y * Complex.I - 1)))
      (Complex.I * ((T : ℂ) * ((r : ℂ) + y * Complex.I) - w) *
        Complex.exp ((T : ℂ) * (((r : ℂ) + y * Complex.I) ^ 2 - 1) / 2 -
          (w : ℂ) * ((r : ℂ) + y * Complex.I - 1))) y := by
  have hz : HasDerivAt (fun y : ℝ => (r : ℂ) + y * Complex.I) Complex.I y := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const Complex.I).const_add (r : ℂ)
  have h1 := ((((hz.pow 2).sub_const 1).const_mul (T : ℂ)).div_const 2).sub
    ((hz.sub_const 1).const_mul (w : ℂ))
  refine h1.cexp.congr_deriv ?_
  simp only [Pi.sub_apply, Pi.pow_apply]
  push_cast
  ring

private theorem kl_hasDerivAt_line (r y : ℝ) :
    HasDerivAt (fun y : ℝ => (r : ℂ) + y * Complex.I) Complex.I y := by
  simpa using ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const Complex.I).const_add (r : ℂ)

/-- The recurrence of the line integrals, from integration by parts. -/
private theorem kl_vertical_rec {T r : ℝ} (hr : 0 < r) {n : ℕ}
    (hn : ((n + 2 : ℕ) : ℝ) < T * r ^ 2) (w : ℝ) :
    (T : ℂ) * ∫ y : ℝ, klPhase T (n + 2) w (r + y * Complex.I) =
      w * (∫ y : ℝ, klPhase T (n + 1) w (r + y * Complex.I)) -
        (n + 1) * ∫ y : ℝ, klPhase T n w (r + y * Complex.I) := by
  have hn1 : ((n + 1 : ℕ) : ℝ) < T * r ^ 2 := by push_cast at hn ⊢; linarith
  have hn0 : (n : ℝ) < T * r ^ 2 := by push_cast at hn; linarith
  have i2 := integrable_klPhase_vertical hr hn w
  have i1 := integrable_klPhase_vertical hr hn1 w
  have i0 := integrable_klPhase_vertical hr hn0 w
  have hd (y : ℝ) : HasDerivAt (fun y : ℝ => klPhase T (n + 1) w (r + y * Complex.I))
      (Complex.I * (((n : ℂ) + 1) * klPhase T n w (r + y * Complex.I) +
        T * klPhase T (n + 2) w (r + y * Complex.I) -
        w * klPhase T (n + 1) w (r + y * Complex.I))) y := by
    have h := ((kl_hasDerivAt_line r y).pow (n + 1)).mul (kl_hasDerivAt_exp T w r y)
    refine h.congr_deriv ?_
    simp only [Pi.pow_apply, klPhase, Nat.add_sub_cancel]
    push_cast
    ring
  have hint := ((i0.const_mul ((n : ℂ) + 1)).add (i2.const_mul (T : ℂ))).sub
    (i1.const_mul (w : ℂ))
  have h := integral_eq_zero_of_hasDerivAt_of_integrable hd (hint.const_mul Complex.I) i1
  have e : ∫ y : ℝ, (((n : ℂ) + 1) * klPhase T n w (r + y * Complex.I) +
        T * klPhase T (n + 2) w (r + y * Complex.I) - w * klPhase T (n + 1) w (r + y * Complex.I)) =
      (∫ y : ℝ, ((n : ℂ) + 1) * klPhase T n w (r + y * Complex.I)) +
        (∫ y : ℝ, (T : ℂ) * klPhase T (n + 2) w (r + y * Complex.I)) -
        ∫ y : ℝ, (w : ℂ) * klPhase T (n + 1) w (r + y * Complex.I) :=
    (integral_sub ((i0.const_mul _).add (i2.const_mul _)) (i1.const_mul _)).trans
      (congrArg (· - _) (integral_add (i0.const_mul _) (i2.const_mul _)))
  rw [integral_const_mul, e, integral_const_mul, integral_const_mul, integral_const_mul] at h
  have h' := (mul_eq_zero.mp h).resolve_left Complex.I_ne_zero
  linear_combination h'

private theorem kl_vertical_rec_one {T r : ℝ} (hr : 0 < r) (hn : ((1 : ℕ) : ℝ) < T * r ^ 2)
    (w : ℝ) : (T : ℂ) * ∫ y : ℝ, klPhase T 1 w (r + y * Complex.I) =
      w * ∫ y : ℝ, klPhase T 0 w (r + y * Complex.I) := by
  have hn0 : ((0 : ℕ) : ℝ) < T * r ^ 2 := by push_cast at hn ⊢; linarith
  have i1 := integrable_klPhase_vertical hr hn w
  have i0 := integrable_klPhase_vertical hr hn0 w
  have hd (y : ℝ) : HasDerivAt (fun y : ℝ => klPhase T 0 w (r + y * Complex.I))
      (Complex.I * (T * klPhase T 1 w (r + y * Complex.I) -
        w * klPhase T 0 w (r + y * Complex.I))) y := by
    convert kl_hasDerivAt_exp T w r y using 1
    · funext y
      simp [klPhase]
    · simp only [klPhase, pow_one, pow_zero, one_mul]
      ring
  have h := integral_eq_zero_of_hasDerivAt_of_integrable hd
    (((i1.const_mul (T : ℂ)).sub (i0.const_mul (w : ℂ))).const_mul Complex.I) i0
  rw [integral_const_mul, integral_sub (i1.const_mul _) (i0.const_mul _), integral_const_mul,
    integral_const_mul] at h
  have h' := (mul_eq_zero.mp h).resolve_left Complex.I_ne_zero
  linear_combination h'

private theorem kl_vertical_zero {T : ℝ} (hT : 0 < T) (r w : ℝ) :
    ∫ y : ℝ, klPhase T 0 w (r + y * Complex.I) =
      ((2 * π * (Real.exp (w - T / 2) * rbmHeat T w) : ℝ) : ℂ) := by
  have hTC : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
  have hq := integral_cexp_quadratic (b := ((-(T / 2) : ℝ) : ℂ))
    (by rw [Complex.ofReal_re]; linarith) (Complex.I * (T * r - w))
    ((T : ℂ) * (r ^ 2 - 1) / 2 - w * (r - 1))
  have hl (y : ℝ) : klPhase T 0 w (r + y * Complex.I) =
      Complex.exp (((-(T / 2) : ℝ) : ℂ) * y ^ 2 + Complex.I * (T * r - w) * y +
        ((T : ℂ) * (r ^ 2 - 1) / 2 - w * (r - 1))) := by
    rw [klPhase, pow_zero, one_mul]
    congr 1
    push_cast
    linear_combination (T : ℂ) * y ^ 2 / 2 * Complex.I_sq
  simp_rw [hl]
  rw [hq]
  have he : (T : ℂ) * (r ^ 2 - 1) / 2 - w * (r - 1) -
      (Complex.I * (T * r - w)) ^ 2 / (4 * ((-(T / 2) : ℝ) : ℂ)) =
      ((w - T / 2 + -w ^ 2 / (2 * T) : ℝ) : ℂ) := by
    rw [mul_pow, Complex.I_sq]
    push_cast
    field_simp
    ring
  have hs : ((π : ℂ) / -((-(T / 2) : ℝ) : ℂ)) ^ (1 / 2 : ℂ) =
      ((2 * π / Real.sqrt (2 * π * T) : ℝ) : ℂ) := by
    have e1 : (π : ℂ) / -((-(T / 2) : ℝ) : ℂ) = ((π / (T / 2) : ℝ) : ℂ) := by
      push_cast
      ring
    have e2 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [e1, e2, ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow]
    congr 1
    have h2 : 0 < Real.sqrt (2 * π * T) := Real.sqrt_pos.mpr (by positivity)
    rw [eq_div_iff h2.ne', ← Real.sqrt_mul (by positivity),
      show π / (T / 2) * (2 * π * T) = (2 * π) ^ 2 by field_simp]
    exact Real.sqrt_sq (by positivity)
  rw [he, hs, ← Complex.ofReal_exp, ← Complex.ofReal_mul, rbmHeat, Real.exp_add]
  congr 1
  ring

/-- NQR's `ψ_n` as a vertical contour integral of the critical phase. -/
theorem integral_klPhase_vertical {T r : ℝ} (hT : 0 < T) (hr : 0 < r) (w : ℝ) (n : ℕ)
    (hn : (n : ℝ) < T * r ^ 2) :
    ∫ y : ℝ, klPhase T n w (r + y * Complex.I) =
      ((2 * π * (Real.exp (w - T / 2) * rbmHermitePsi T n w) : ℝ) : ℂ) := by
  have hTC : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
  induction n using Nat.twoStepInduction with
  | zero => rw [kl_vertical_zero hT, rbmHermitePsi_zero]
  | one =>
    have h0 : ((0 : ℕ) : ℝ) < T * r ^ 2 := by push_cast at hn ⊢; linarith
    have h := kl_vertical_rec_one hr hn w
    rw [kl_vertical_zero hT] at h
    refine mul_left_cancel₀ hTC (h.trans ?_)
    rw [← rbmHermitePsi_zero, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    linear_combination -(2 * π * Real.exp (w - T / 2)) * rbmHermitePsi_one hT w
  | more n ih0 ih1 =>
    have hn1 : ((n + 1 : ℕ) : ℝ) < T * r ^ 2 := by push_cast at hn ⊢; linarith
    have hn0 : (n : ℝ) < T * r ^ 2 := by push_cast at hn; linarith
    have h := kl_vertical_rec hr hn w
    rw [ih0 hn0, ih1 hn1] at h
    refine mul_left_cancel₀ hTC (h.trans ?_)
    have e := rbmHermitePsi_succ_succ hT n w
    have e' : w * (2 * π * (Real.exp (w - T / 2) * rbmHermitePsi T (n + 1) w)) -
        (n + 1) * (2 * π * (Real.exp (w - T / 2) * rbmHermitePsi T n w)) =
        T * (2 * π * (Real.exp (w - T / 2) * rbmHermitePsi T (n + 2) w)) := by
      linear_combination -(2 * π * Real.exp (w - T / 2)) * e
    exact_mod_cast congrArg Complex.ofReal e'

end KPZIdentification.RBM.KernelLimit

end
