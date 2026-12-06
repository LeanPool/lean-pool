/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.U22E.PolarCollar

/-! # Polar Collar Estimate -/

@[expose] public section

open Set MeasureTheory Metric
noncomputable section

namespace U22E.ExteriorCollar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- Uniform (unweighted) energy bounds on the translated rays imply the physical open
annulus estimate. The two fixed radii give the explicit Jacobian ratio, and the additive
error is paid once per unit of angular measure. -/
theorem annulus_le_of_uniform_rays (μ : Measure E) [μ.IsAddHaarMeasure]
    {f : E → ℂ} (hf : Continuous f) {a h A B : ℝ} (ha : 0 < a)
    (hh : 0 ≤ h) (hh1 : h ≤ 1) (hA : 0 ≤ A)
    (hExt : IntegrableOn (fun x ↦ ‖f x‖ ^ 2) {x : E | a < ‖x‖} μ)
    (hRay : ∀ ω : sphere (0:E) 1,
      (∫ t in 0..h, ‖f ((a+t) • (ω:E))‖^2) ≤
        A * (∫ t in (0:ℝ)..1, ‖f ((a+t) • (ω:E))‖^2) + B) :
    (∫ x in {x : E | a < ‖x‖ ∧ ‖x‖ < a+h}, ‖f x‖^2 ∂μ) ≤
      ((a+1)^(Module.finrank ℝ E - 1) * A / a^(Module.finrank ℝ E - 1)) *
        (∫ x in {x : E | a < ‖x‖}, ‖f x‖^2 ∂μ) +
      (a+1)^(Module.finrank ℝ E - 1) * B * μ.toSphere.real univ := by
  let n := Module.finrank ℝ E - 1
  let L := a^n
  let U := (a+1)^n
  let D := U*A/L
  let F (x : E) := ‖f x‖^2
  let H (ω : sphere (0:E) 1) (t : ℝ) := F ((a+t) • (ω:E))
  let W (s : ℝ) (ω : sphere (0:E) 1) := ∫ t in 0..s, (a+t)^n * H ω t
  have hF : Continuous F := hf.norm.pow 2
  have hL : 0 < L := pow_pos ha _
  have hU : 0 ≤ U := pow_nonneg (by linarith) n
  have hD : 0 ≤ D := div_nonneg (mul_nonneg hU hA) hL.le
  have hI (s : ℝ) : Integrable (W s) μ.toSphere := by
    have hc : Continuous (W s) := by
      apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      dsimp [Function.uncurry, H]
      fun_prop
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hbound (ω : sphere (0:E) 1) : W h ω ≤ D * W 1 ω + U * B := by
    have ht : Continuous (H ω) := by dsimp [H]; fun_prop
    have hn (t : ℝ) : 0 ≤ H ω t := sq_nonneg _
    have upper : W h ω ≤ U * (∫ t in 0..h, H ω t) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_mono_on hh
        (((continuous_const.add continuous_id).pow n |>.mul ht).intervalIntegrable _ _)
        ((continuous_const.mul ht).intervalIntegrable ..)
      intro t ht'
      apply mul_le_mul_of_nonneg_right _ (hn t)
      change (a+t)^n ≤ (a+1)^n
      exact pow_le_pow_left₀ (add_nonneg ha.le ht'.1) (by linarith [ht'.2]) n
    have lower : L * (∫ t in (0:ℝ)..1, H ω t) ≤ W 1 ω := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_mono_on zero_le_one
        ((continuous_const.mul ht).intervalIntegrable ..)
        (((continuous_const.add continuous_id).pow n |>.mul ht).intervalIntegrable _ _)
      intro t ht'
      apply mul_le_mul_of_nonneg_right _ (hn t)
      change a^n ≤ (a+t)^n
      exact pow_le_pow_left₀ ha.le (by linarith [ht'.1]) n
    calc
      _ ≤ U * (A*(∫ t in (0:ℝ)..1, H ω t) + B) :=
        upper.trans (mul_le_mul_of_nonneg_left (hRay ω) hU)
      _ = D * (L * (∫ t in (0:ℝ)..1, H ω t)) + U*B := by
        dsimp [D]; field_simp [hL.ne']
      _ ≤ _ := by gcongr
  have hmono : (∫ ω, W h ω ∂μ.toSphere) ≤
      D * (∫ ω, W 1 ω ∂μ.toSphere) + U*B * μ.toSphere.real univ := by
    calc
      _ ≤ ∫ ω, (D * W 1 ω + U * B) ∂μ.toSphere :=
        integral_mono (hI _) (((hI 1).const_mul _).add (integrable_const _)) hbound
      _ = _ := by rw [integral_add ((hI 1).const_mul _) (integrable_const _),
                    integral_const_mul, integral_const]; simp [smul_eq_mul, mul_comm]
  have hsmall : (∫ x in {x : E | a < ‖x‖ ∧ ‖x‖ < a+h}, F x ∂μ) ≤
      ∫ x in {x : E | a < ‖x‖ ∧ ‖x‖ ≤ a+h}, F x ∂μ :=
    setIntegral_mono_set (hExt.mono_set (fun x hx ↦ hx.1))
      (.of_forall (fun x ↦ sq_nonneg _)) (.of_forall (fun x hx ↦ ⟨hx.1, hx.2.le⟩))
  have hlarge : (∫ x in {x : E | a < ‖x‖ ∧ ‖x‖ ≤ a+1}, F x ∂μ) ≤
      ∫ x in {x : E | a < ‖x‖}, F x ∂μ := setIntegral_mono_set hExt
    (.of_forall (fun x ↦ sq_nonneg _)) (.of_forall (fun x hx ↦ hx.1))
  rw [annulus_integral_polar μ hF ha hh] at hsmall
  rw [annulus_integral_polar μ hF ha zero_le_one] at hlarge
  exact (hsmall.trans hmono).trans
    (add_le_add (mul_le_mul_of_nonneg_left hlarge hD) le_rfl)

end U22E.ExteriorCollar
