/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.RBM.Formula.GKernel
public import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Laplace transform of `∂^{−m}`

`∫_0^∞ v^m/m! e^{−vζ} dv = ζ^{−(m+1)}` for `Re ζ > 0`, and hence
`∫ ∂^{−(m+1)}(x, y) e^{(y − a)ζ} dy = ζ^{−(m+1)} e^{(x − a)ζ}`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace KPZIdentification.RBM.UniformBound

open KPZIdentification.RBM.Formula

private theorem ub_pow_mul_exp_le {s : ℝ} (hs : 0 < s) (m : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    v ^ m / (m.factorial : ℝ) * Real.exp (-(v * s)) ≤ (2 / s) ^ m * Real.exp (-(s / 2) * v) := by
  have h := Real.pow_div_factorial_le_exp _ (show 0 ≤ s / 2 * v by positivity) m
  have h1 : v ^ m / (m.factorial : ℝ) = (2 / s) ^ m * ((s / 2 * v) ^ m / (m.factorial : ℝ)) := by
    rw [mul_div_assoc', ← mul_pow]
    congr 2
    field_simp
  rw [h1, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc _ ≤ Real.exp (s / 2 * v) * Real.exp (-(v * s)) :=
        mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; ring_nf

theorem integrableOn_pow_mul_exp_neg_Ioi {s : ℝ} (hs : 0 < s) (m : ℕ) :
    IntegrableOn (fun v : ℝ => v ^ m / (m.factorial : ℝ) * Real.exp (-(v * s))) (Ioi 0) := by
  have hg : IntegrableOn (fun v : ℝ => (2 / s) ^ m * Real.exp (-(s / 2) * v)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by linarith : -(s / 2) < 0) 0).const_mul _
  refine hg.mono' (by fun_prop : Continuous _).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun v hv => ?_))
  have hv' : (0 : ℝ) ≤ v := (mem_Ioi.mp hv).le
  rw [Real.norm_of_nonneg (by positivity)]
  exact ub_pow_mul_exp_le hs m hv'

private noncomputable def ubLap (ζ : ℂ) (m : ℕ) (v : ℝ) : ℂ :=
  ((v ^ m / (m.factorial : ℝ) : ℝ) : ℂ) * Complex.exp (-(v * ζ))

private theorem ub_norm_lap (ζ : ℂ) (m : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    ‖ubLap ζ m v‖ = v ^ m / (m.factorial : ℝ) * Real.exp (-(v * ζ.re)) := by
  rw [ubLap, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), Complex.norm_exp,
    Complex.neg_re, Complex.re_ofReal_mul]

private theorem ub_continuous_lap (ζ : ℂ) (m : ℕ) : Continuous (ubLap ζ m) := by
  unfold ubLap
  fun_prop

private theorem ub_integrableOn_lap {ζ : ℂ} (hζ : 0 < ζ.re) (m : ℕ) :
    IntegrableOn (ubLap ζ m) (Ioi 0) :=
  (integrableOn_pow_mul_exp_neg_Ioi hζ m).mono' (ub_continuous_lap ζ m).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun _ hv =>
      (ub_norm_lap ζ m (mem_Ioi.mp hv).le).le))

private theorem ub_tendsto_lap {ζ : ℂ} (hζ : 0 < ζ.re) (m : ℕ) :
    Tendsto (ubLap ζ m) atTop (𝓝 0) := by
  have hb : Tendsto (fun v : ℝ => (2 / ζ.re) ^ m * Real.exp (-(ζ.re / 2) * v)) atTop (𝓝 0) := by
    have h := (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
      (show -(ζ.re / 2) < 0 by linarith))).const_mul ((2 / ζ.re) ^ m)
    rw [mul_zero] at h
    exact h
  refine squeeze_zero_norm' ?_ hb
  filter_upwards [eventually_ge_atTop 0] with v hv
  rw [ub_norm_lap ζ m hv]
  exact ub_pow_mul_exp_le hζ m hv

private theorem ub_hasDerivAt_exp (ζ : ℂ) (v : ℝ) :
    HasDerivAt (fun w : ℝ => Complex.exp (-(w * ζ))) (Complex.exp (-(v * ζ)) * -(1 * ζ)) v :=
  ((Complex.ofRealCLM.hasDerivAt (x := v)).mul_const ζ).neg.cexp

private theorem ub_integral_lap {ζ : ℂ} (hζ : 0 < ζ.re) (m : ℕ) :
    ∫ v in Ioi (0 : ℝ), ubLap ζ m v = (ζ ^ (m + 1))⁻¹ := by
  have hζ0 : ζ ≠ 0 := fun h => by simp [h] at hζ
  induction m with
  | zero =>
    have hder (v : ℝ) : HasDerivAt (fun w => -ζ⁻¹ * ubLap ζ 0 w) (ubLap ζ 0 v) v := by
      have h := (ub_hasDerivAt_exp ζ v).const_mul (-ζ⁻¹)
      convert h using 1
      · funext w; simp [ubLap]
      · simp only [ubLap, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
          Complex.ofReal_one, one_mul]
        field_simp
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' (fun v _ => hder v)
      (ub_integrableOn_lap hζ 0) ((ub_tendsto_lap hζ 0).const_mul (-ζ⁻¹))
    rw [h]
    simp [ubLap]
  | succ m ih =>
    have hder (v : ℝ) : HasDerivAt (fun w => -ζ⁻¹ * ubLap ζ (m + 1) w)
        (ubLap ζ (m + 1) v - ζ⁻¹ * ubLap ζ m v) v := by
      have hp : HasDerivAt (fun w : ℝ => w ^ (m + 1) / ((m + 1).factorial : ℝ))
          (v ^ m / (m.factorial : ℝ)) v := by
        refine ((hasDerivAt_pow (m + 1) v).div_const _).congr_deriv ?_
        rw [Nat.factorial_succ]
        push_cast
        have : (m.factorial : ℝ) ≠ 0 := by positivity
        field_simp
      refine ((hp.ofReal_comp.mul (ub_hasDerivAt_exp ζ v)).const_mul (-ζ⁻¹)).congr_deriv ?_
      unfold ubLap
      field_simp
      ring
    have hi := (ub_integrableOn_lap hζ m).const_mul ζ⁻¹
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' (fun v _ => hder v)
      ((ub_integrableOn_lap hζ (m + 1)).sub hi) ((ub_tendsto_lap hζ (m + 1)).const_mul (-ζ⁻¹))
    rw [integral_sub (ub_integrableOn_lap hζ (m + 1)) hi, integral_const_mul, ih] at h
    have h0 : ubLap ζ (m + 1) 0 = 0 := by simp [ubLap]
    simp only [h0, mul_zero, sub_zero] at h
    rw [sub_eq_zero] at h
    rw [h, pow_succ _ (m + 1), mul_inv, mul_comm]

private theorem ub_invDeriv_eq (m : ℕ) (x v : ℝ) :
    rbmInvDeriv (m + 1) x (x - v) =
      (Ioi (0 : ℝ)).indicator (fun v => v ^ m / (m.factorial : ℝ)) v := by
  unfold rbmInvDeriv
  simp only [indicator, mem_Ioi, sub_lt_self_iff, sub_sub_cancel, Nat.add_sub_cancel]

theorem integrable_rbmInvDeriv_mul_exp {s : ℝ} (hs : 0 < s) (m : ℕ) (x a : ℝ) :
    Integrable fun y => rbmInvDeriv (m + 1) x y * Real.exp (s * (y - a)) := by
  rw [← integrable_comp_sub_left _ x]
  have h := ((integrableOn_pow_mul_exp_neg_Ioi hs m).integrable_indicator
    measurableSet_Ioi).mul_const (Real.exp (s * (x - a)))
  refine h.congr (Eventually.of_forall fun v => ?_)
  dsimp only
  rw [ub_invDeriv_eq]
  by_cases hv : v ∈ Ioi (0 : ℝ)
  · rw [indicator_of_mem hv, indicator_of_mem hv, mul_assoc, ← Real.exp_add]
    ring_nf
  · rw [indicator_of_notMem hv, indicator_of_notMem hv, zero_mul, zero_mul]

theorem integral_rbmInvDeriv_mul_cexp {ζ : ℂ} (hζ : 0 < ζ.re) (m : ℕ) (x a : ℝ) :
    ∫ y, (rbmInvDeriv (m + 1) x y : ℂ) * Complex.exp ((y - a : ℝ) * ζ) =
      (ζ ^ (m + 1))⁻¹ * Complex.exp ((x - a : ℝ) * ζ) := by
  rw [← integral_sub_left_eq_self _ volume x, ← ub_integral_lap hζ m, ← integral_mul_const,
    ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  dsimp only
  rw [ub_invDeriv_eq]
  by_cases hv : v ∈ Ioi (0 : ℝ)
  · rw [indicator_of_mem hv, indicator_of_mem hv, ubLap, mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  · rw [indicator_of_notMem hv, indicator_of_notMem hv, Complex.ofReal_zero, zero_mul]

end KPZIdentification.RBM.UniformBound

end
