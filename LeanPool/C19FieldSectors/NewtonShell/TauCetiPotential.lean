/-
Copyright (c) 2027 Greg D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Greg D. Partin
-/
module

public import LeanPool.C19FieldSectors.NewtonShell.Theorem
public import LeanPool.C19FieldSectors.Stage2.SolidBallClock
public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.ShellPotential
public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.BallPotential

/- Source: https://github.com/gpartin/LeanGravityDerivation/blob/262e3f14a3e433575b586b8e726c35ebc2654e47/LeanGravityDerivation/NewtonShell/TauCetiPotential.lean (MIT upstream; new pool contribution under Apache 2.0). -/

/-! The native weak clock readout approaches the independently defined Euclidean
Newtonian potential, with its coefficient fixed by measured cell energy and the
prepared reference clock. No general relativistic metric or acceleration is asserted. -/
@[expose] public section

namespace LeanEinstein.Stage2.NewtonShell
noncomputable section
open Filter Topology Set MeasureTheory BigOperators
open scoped Stage2 ENNReal
open Stage1Native Stage1Native.SharedAction V37WeakSourceBalance

/-- In dimension three the external fundamental solution has the native inverse
radius shape, with the surface measure giving the exact normalization. -/
theorem tau_kernel_three (y : PhysicalSpace) :
    (4 * Real.pi) * TauCeti.newtonianKernel 3 y = ‖y‖⁻¹ := by
  have e := TauCeti.toSphere_real_univ_mul_newtonianKernel (n := 3) y
  change surface.real univ * TauCeti.newtonianKernel 3 y = _ at e
  rw [measureReal_def, surface_univ, ENNReal.toReal_ofReal (by positivity)] at e
  norm_num [Real.rpow_neg_one] at e
  exact e

/-- Exact measured-energy normalization, not a fitted potential strength. -/
theorem tau_measured_normalization (m : ℝ) :
    clockCoefficient (measuredMass m) * (4 * Real.pi) = χref⁻¹ * m := by
  unfold clockCoefficient measuredMass
  field_simp [background_interior.2.1.ne', Real.pi_ne_zero]

/-- The native live shell readout is the imported integral, before either
implementation evaluates the spherical integral. -/
theorem native_shell_to_tau_integral {R : ℝ} (hR : 0 < R) (a : ℕ → ℝ)
    (ha : ∀ n, 0 < a n) (mesh : Tendsto a atTop (𝓝 0)) (t : ℕ)
    (y : PhysicalSpace) (hy : ‖y‖ ≠ R) :
    0 < shellMass ∧ (∀ n,
      (∑ i ∈ cover R (a n), cellEnergy (shellProfile R (a n)) (a n) t i) = shellMass) ∧
    Tendsto (fun n => readShell R a t n y) atTop
      (𝓝 (χref⁻¹ * ∫ x : UnitSphere,
        TauCeti.newtonianKernel 3 (y - R • (x : Space)) ∂surface)) := by
  have mass := matched_measured_mass a ha mesh t hR.le
  refine ⟨mass.1, fun n => (mass.2 n).1, ?_⟩
  have hc := native_clock_limit surface (shellPosition R) (shellPosition_measurable R)
    R (shellPosition_norm hR.le) a ha mesh t y hy
  change Tendsto (fun n => readShell R a t n y) atTop _ at hc
  have eq : clockCoefficient (12 * D / χref) *
      (∫ x : UnitSphere, ‖y - shellPosition R x‖⁻¹ ∂surface) =
      χref⁻¹ * ∫ x : UnitSphere,
        TauCeti.newtonianKernel 3 (y - R • (x : Space)) ∂surface := by
    simp_rw [← tau_kernel_three]
    rw [integral_const_mul, ← mul_assoc]
    have hn := tau_measured_normalization 1
    simpa [measuredMass, shellPosition] using congrArg
      (fun c : ℝ => c * ∫ x : UnitSphere,
        TauCeti.newtonianKernel 3 (y - R • (x : Space)) ∂surface) hn
  rw [eq] at hc
  exact hc

/-- The two distinct shell regimes follow from TauCeti's independent shell
integration; the native surface itself remains excluded by the refinement. -/
theorem native_tau_shell_regimes {R : ℝ} (hR : 0 < R) (a : ℕ → ℝ)
    (ha : ∀ n, 0 < a n) (mesh : Tendsto a atTop (𝓝 0)) (t : ℕ)
    (y z : PhysicalSpace) (hy : ‖y‖ < R) (hz : R < ‖z‖) :
    Tendsto (fun n => readShell R a t n y) atTop (𝓝 (χref⁻¹ * R⁻¹)) ∧
    Tendsto (fun n => readShell R a t n z) atTop (𝓝 (χref⁻¹ * ‖z‖⁻¹)) := by
  have iy := TauCeti.integral_newtonianKernel_sub_smul_sphere (n := 3)
    (by norm_num) y hR.le
  have iz := TauCeti.integral_newtonianKernel_sub_smul_sphere (n := 3)
    (by norm_num) z hR.le
  change (∫ x : UnitSphere, TauCeti.newtonianKernel 3
    (y - R • (x : Space)) ∂surface) = _ at iy
  change (∫ x : UnitSphere, TauCeti.newtonianKernel 3
    (z - R • (x : Space)) ∂surface) = _ at iz
  norm_num [Real.rpow_neg_one, max_eq_right hy.le] at iy
  norm_num [Real.rpow_neg_one, max_eq_left hz.le] at iz
  exact ⟨by simpa only [iy] using (native_shell_to_tau_integral hR a ha mesh t y hy.ne).2.2,
    by simpa only [iz] using (native_shell_to_tau_integral hR a ha mesh t z hz.ne').2.2⟩

/-- The boundary of a positive-radius Euclidean ball has zero volume, so the
native closed source and external open-ball potential use the same measure. -/
theorem native_ball_source_eq_tau {R : ℝ} (hR : 0 < R) :
    ballSource R = volume.restrict (Metric.ball (0 : PhysicalSpace) R) := by
  unfold ballSource
  apply Measure.restrict_congr_set
  symm
  rw [← Metric.closedBall_sdiff_sphere]
  exact sdiff_null_ae_eq_self (volume.addHaar_sphere_of_ne_zero (0 : PhysicalSpace) hR.ne')

/-- The freely evolved native solid-ball preparation carries positive measured
energy and its limiting readout equals the external volume potential. -/
theorem native_ball_to_tau_integral {R : ℝ} (hR : 0 < R) (a : ℕ → ℝ)
    (ha : ∀ n, 0 < a n) (mesh : Tendsto a atTop (𝓝 0)) (t : ℕ) :
    0 < measuredMass ((ballSource R).real univ) ∧
    Tendsto (fun n => ∑ i ∈ cover R (a n),
      cellEnergy (bodyProfile (ballSource R) (ballPosition R) R (a n)) (a n) t i)
      atTop (𝓝 (measuredMass ((ballSource R).real univ))) ∧
    ∀ y : PhysicalSpace, Tendsto (fun n => cellDent
      (bodyProfile (ballSource R) (ballPosition R) R (a n))
      (a n) t (cellOf (a n) y)) atTop
      (𝓝 (χref⁻¹ * ∫ x in Metric.ball (0 : PhysicalSpace) R,
        TauCeti.newtonianKernel 3 (y - x))) := by
  have hc := massive_ball_clock R hR a ha mesh t
  unfold SolidBallClock at hc
  refine ⟨hc.1, hc.2.2.1, fun y => ?_⟩
  have h := hc.2.2.2.1 y
  have eq : (∫ x, (12 * D / χref) / (4 * Real.pi * (12 * D) * ‖y - x‖)
      ∂ballSource R) = χref⁻¹ * ∫ x in Metric.ball (0 : PhysicalSpace) R,
        TauCeti.newtonianKernel 3 (y - x) := by
    calc
      _ = ∫ x, clockCoefficient (12 * D / χref) * ‖y - x‖⁻¹ ∂ballSource R := by
        apply integral_congr_ae
        filter_upwards with x
        unfold clockCoefficient
        ring
      _ = _ := by
        simp_rw [← tau_kernel_three,
          ← mul_assoc (clockCoefficient (12 * D / χref)) (4 * Real.pi)]
        have hn := tau_measured_normalization 1
        simp only [measuredMass, mul_one] at hn
        rw [hn, integral_const_mul, native_ball_source_eq_tau hR]
  rw [eq] at h
  exact h

/-- The native solid ball therefore has the independently integrated quadratic
interior potential, including a positive finite centre rather than an assumed
inverse-radius singularity there. -/
theorem native_tau_ball_interior {R : ℝ} (hR : 0 < R) (a : ℕ → ℝ)
    (ha : ∀ n, 0 < a n) (mesh : Tendsto a atTop (𝓝 0)) (t : ℕ)
    (y : PhysicalSpace) (hy : ‖y‖ ≤ R) :
    Tendsto (fun n => cellDent (bodyProfile (ballSource R) (ballPosition R) R (a n))
      (a n) t (cellOf (a n) y)) atTop
      (𝓝 (χref⁻¹ * (R ^ 2 / 3 + (R ^ 2 - ‖y‖ ^ 2) / 6))) := by
  have e := TauCeti.setIntegral_ball_newtonianKernel_sub_of_norm_sub_le (n := 3)
    (by norm_num) (x := y) (c := (0 : PhysicalSpace)) (by simpa using hy)
  norm_num at e
  simpa only [e] using (native_ball_to_tau_integral hR a ha mesh t).2.2 y

/-- At the centre of a nonempty ball the limit is explicitly positive. -/
theorem native_tau_ball_center_positive {R : ℝ} (hR : 0 < R) (a : ℕ → ℝ)
    (ha : ∀ n, 0 < a n) (mesh : Tendsto a atTop (𝓝 0)) (t : ℕ) :
    0 < χref⁻¹ * (R ^ 2 / 2) ∧
    Tendsto (fun n => cellDent (bodyProfile (ballSource R) (ballPosition R) R (a n))
      (a n) t (cellOf (a n) 0)) atTop (𝓝 (χref⁻¹ * (R ^ 2 / 2))) := by
  refine ⟨by positivity, ?_⟩
  have h := native_tau_ball_interior hR a ha mesh t 0 (by simpa using hR.le)
  norm_num at h
  convert h using 3 <;> ring

/-- Exterior decay for the positive measured-energy solid ball is obtained
from the imported volume-potential integral, with its actual mass. -/
theorem native_tau_ball_exterior {R : ℝ} (hR : 0 < R) (a : ℕ → ℝ)
    (ha : ∀ n, 0 < a n) (mesh : Tendsto a atTop (𝓝 0)) (t : ℕ)
    (y : PhysicalSpace) (hy : R ≤ ‖y‖) :
    Tendsto (fun n => cellDent (bodyProfile (ballSource R) (ballPosition R) R (a n))
      (a n) t (cellOf (a n) y)) atTop
      (𝓝 (clockCoefficient (measuredMass ((ballSource R).real univ)) * ‖y‖⁻¹)) := by
  have e := TauCeti.setIntegral_ball_newtonianKernel_sub_of_le_norm_sub
    (n := 3) (x := y) (c := (0 : PhysicalSpace)) (by simpa using hy)
  rw [sub_zero] at e
  have hm : (ballSource R).real univ = volume.real (Metric.ball (0 : PhysicalSpace) R) := by
    rw [native_ball_source_eq_tau hR, measureReal_def, Measure.restrict_apply_univ,
      measureReal_def]
  have h := (native_ball_to_tau_integral hR a ha mesh t).2.2 y
  rw [e, ← hm] at h
  rw [← tau_kernel_three, ← mul_assoc, tau_measured_normalization]
  simpa only [mul_assoc] using h

end
end LeanEinstein.Stage2.NewtonShell
