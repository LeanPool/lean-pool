/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.RBM.KernelLimit.StarLine
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import LeanPool.KPZDirectedLandscape.Identification.RBM.KernelLimit.Recurrence
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# NQR's `bar(ψ)_n` as an integral over a circle

`∫_{−π}^{π} (z^n e^{T(z² − 1)/2 − w(z − 1)})^{−1} dθ = 2π e^{T/2 − w} bar(ψ)_n(T, w)`, `z = ρ
e^{iθ}`
(`integral_inv_klPhase_circle`). Both sides satisfy the same three-term recurrence in `n`.
-/

public section

open MeasureTheory Real

namespace KPZIdentification.RBM.KernelLimit

open KPZIdentification.RBM.Formula KPZIdentification.RBM.TasepLimit

/-- The entire factor `e^{w(z − 1) − T(z² − 1)/2}`. -/
private noncomputable def klEnt (T w : ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((w : ℂ) * (z - 1) - (T : ℂ) * (z ^ 2 - 1) / 2)

private theorem kl_hasDerivAt_ent (T w : ℝ) (z : ℂ) :
    HasDerivAt (klEnt T w) ((w - T * z) * klEnt T w z) z := by
  have h1 := (((hasDerivAt_id z).sub_const 1).const_mul (w : ℂ)).sub
    (((((hasDerivAt_id z).pow 2).sub_const 1).const_mul (T : ℂ)).div_const 2)
  refine h1.cexp.congr_deriv ?_
  simp only [Pi.sub_apply, Pi.pow_apply, id_eq, klEnt]
  push_cast
  ring

private theorem kl_differentiable_ent (T w : ℝ) : Differentiable ℂ (klEnt T w) :=
  fun z => (kl_hasDerivAt_ent T w z).differentiableAt

private noncomputable def klC (T w ρ : ℝ) (n : ℕ) : ℂ :=
  ∮ z in C(0, ρ), (z ^ (n + 1))⁻¹ * klEnt T w z

private theorem kl_ci {T w ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) :
    CircleIntegrable (fun z => (z ^ n)⁻¹ * klEnt T w z) 0 ρ := by
  refine ContinuousOn.circleIntegrable hρ.le ?_
  refine ContinuousOn.mul (ContinuousOn.inv₀ (by fun_prop) fun z hz => ?_)
    (kl_differentiable_ent T w).continuous.continuousOn
  exact pow_ne_zero _ (ne_zero_of_mem_sphere hρ.ne' ⟨z, hz⟩)

private theorem klC_zero {T w ρ : ℝ} (hρ : 0 < ρ) :
    klC T w ρ 0 = 2 * π * Complex.I * klEnt T w 0 := by
  have hd : DifferentiableOn ℂ (klEnt T w) (Metric.closedBall 0 ρ) :=
    (kl_differentiable_ent T w).differentiableOn
  have h := hd.circleIntegral_sub_inv_smul (Metric.mem_ball_self hρ)
  simpa [klC] using h

private theorem klC_neg {T w ρ : ℝ} (hρ : 0 < ρ) :
    (∮ z in C(0, ρ), (z ^ 0)⁻¹ * klEnt T w z) = 0 := by
  simp only [pow_zero, inv_one, one_mul]
  exact Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hρ.le
    Set.countable_empty (kl_differentiable_ent T w).continuous.continuousOn
    fun z _ => kl_differentiable_ent T w z

private theorem kl_circle_rec {T w ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) :
    ((n : ℂ) + 1) * klC T w ρ (n + 1) =
      w * klC T w ρ n - T * ∮ z in C(0, ρ), (z ^ n)⁻¹ * klEnt T w z := by
  have hd : ∀ z ∈ Metric.sphere (0 : ℂ) ρ,
      HasDerivWithinAt (fun z => (z ^ (n + 1))⁻¹ * klEnt T w z)
        (-(((n : ℂ) + 1) * ((z ^ (n + 1 + 1))⁻¹ * klEnt T w z)) +
          (w * ((z ^ (n + 1))⁻¹ * klEnt T w z) - T * ((z ^ n)⁻¹ * klEnt T w z)))
        (Metric.sphere 0 ρ) z := by
    intro z hz
    have hz0 : z ≠ 0 := ne_zero_of_mem_sphere hρ.ne' ⟨z, hz⟩
    have h := (((hasDerivAt_id z).pow (n + 1)).inv (pow_ne_zero _ hz0)).mul
      (kl_hasDerivAt_ent T w z)
    refine (h.congr_deriv ?_).hasDerivWithinAt
    simp only [Pi.pow_apply, Pi.inv_apply, id_eq, Nat.add_sub_cancel]
    push_cast
    field_simp
    ring
  have h := circleIntegral.integral_eq_zero_of_hasDerivWithinAt hρ.le hd
  have i2 := (kl_ci (T := T) (w := w) hρ (n + 1 + 1))
  have i1 := (kl_ci (T := T) (w := w) hρ (n + 1))
  have i0 := (kl_ci (T := T) (w := w) hρ n)
  have e : (∮ z in C(0, ρ), (-(((n : ℂ) + 1) * ((z ^ (n + 1 + 1))⁻¹ * klEnt T w z)) +
        (w * ((z ^ (n + 1))⁻¹ * klEnt T w z) - T * ((z ^ n)⁻¹ * klEnt T w z)))) =
      -(((n : ℂ) + 1) * klC T w ρ (n + 1)) + (w * klC T w ρ n -
        T * ∮ z in C(0, ρ), (z ^ n)⁻¹ * klEnt T w z) := by
    have c2 := circleIntegral.integral_const_mul ((n : ℂ) + 1)
      (fun z => (z ^ (n + 1 + 1))⁻¹ * klEnt T w z) 0 ρ
    have c1 := circleIntegral.integral_const_mul (w : ℂ)
      (fun z => (z ^ (n + 1))⁻¹ * klEnt T w z) 0 ρ
    have c0 := circleIntegral.integral_const_mul (T : ℂ)
      (fun z => (z ^ n)⁻¹ * klEnt T w z) 0 ρ
    rw [klC, klC, ← c2, ← c1, ← c0]
    simp only [circleIntegral, smul_eq_mul] at *
    have j2 := (i2.out).const_mul ((n : ℂ) + 1)
    have j1 := (i1.out).const_mul (w : ℂ)
    have j0 := (i0.out).const_mul (T : ℂ)
    rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_sub,
      ← intervalIntegral.integral_add]
    · refine intervalIntegral.integral_congr fun θ _ => ?_
      ring
    · refine j2.neg.congr fun θ _ => ?_
      simp only [Pi.neg_apply, smul_eq_mul]
      ring
    · refine (j1.sub j0).congr fun θ _ => ?_
      simp only [smul_eq_mul]
      ring
    · refine j1.congr fun θ _ => ?_
      simp only [smul_eq_mul]
      ring
    · refine j0.congr fun θ _ => ?_
      simp only [smul_eq_mul]
      ring
  rw [e] at h
  linear_combination -h

private theorem klC_eq {T w ρ : ℝ} (hT : 0 < T) (hρ : 0 < ρ) (n : ℕ) :
    klC T w ρ n = 2 * π * Complex.I * klEnt T w 0 * (rbmHermitePsiBar T n w : ℂ) := by
  induction n using Nat.twoStepInduction with
  | zero => rw [klC_zero hρ, rbmHermitePsiBar_zero]; simp
  | one =>
    have h := kl_circle_rec (T := T) (w := w) hρ 0
    rw [klC_neg hρ, klC_zero hρ] at h
    rw [rbmHermitePsiBar_one hT]
    push_cast at h
    simp only [zero_add, one_mul, mul_zero, sub_zero] at h
    rw [h]
    ring
  | more n ih0 ih1 =>
    have h := kl_circle_rec (T := T) (w := w) hρ (n + 1)
    rw [← klC, ih0, ih1] at h
    have hne : (((n + 1 : ℕ) : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 1)
    refine mul_left_cancel₀ hne (h.trans ?_)
    have e := congrArg Complex.ofReal (rbmHermitePsiBar_succ_succ hT n w)
    push_cast at e ⊢
    linear_combination (-(2 * (π : ℂ) * Complex.I * klEnt T w 0)) * e

/-- NQR's `bar(ψ)_n` as a circle integral of the inverse critical phase. -/
theorem integral_inv_klPhase_circle {T ρ : ℝ} (hT : 0 < T) (hρ : 0 < ρ) (w : ℝ) (n : ℕ) :
    ∫ θ in (-π)..π, (klPhase T n w (ρ * Complex.exp (θ * Complex.I)))⁻¹ =
      ((2 * π * (Real.exp (T / 2 - w) * rbmHermitePsiBar T n w) : ℝ) : ℂ) := by
  have h := klC_eq (w := w) hT hρ n
  have hper : Function.Periodic
      (fun θ : ℝ => (klPhase T n w (ρ * Complex.exp (θ * Complex.I)))⁻¹) (2 * π) := by
    intro θ
    simp only
    congr 3
    have := Complex.exp_periodic (θ * Complex.I)
    rw [← this]
    congr 1
    push_cast
    ring
  have hshift := hper.intervalIntegral_add_eq (-π) 0
  rw [show -π + 2 * π = π by ring, zero_add] at hshift
  rw [hshift]
  have e : klC T w ρ n = Complex.I * ∫ θ in (0 : ℝ)..(2 * π),
      (klPhase T n w (ρ * Complex.exp (θ * Complex.I)))⁻¹ := by
    rw [klC, circleIntegral, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have hz : circleMap 0 ρ θ = ρ * Complex.exp (θ * Complex.I) := circleMap_zero ρ θ
    have hz0 : (ρ : ℂ) * Complex.exp (θ * Complex.I) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hρ.ne') (Complex.exp_ne_zero _)
    simp only [deriv_circleMap, smul_eq_mul, hz, klPhase, klEnt]
    set z := (ρ : ℂ) * Complex.exp (θ * Complex.I)
    rw [mul_inv, ← Complex.exp_neg, show -((T : ℂ) * (z ^ 2 - 1) / 2 - (w : ℂ) * (z - 1)) =
      (w : ℂ) * (z - 1) - (T : ℂ) * (z ^ 2 - 1) / 2 by ring]
    field_simp
    rw [pow_succ']
  rw [e] at h
  have hI := Complex.I_ne_zero
  refine mul_left_cancel₀ hI (h.trans ?_)
  have h0 : klEnt T w 0 = ((Real.exp (T / 2 - w) : ℝ) : ℂ) := by
    rw [klEnt, Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  rw [h0]
  push_cast
  ring

end KPZIdentification.RBM.KernelLimit

end
