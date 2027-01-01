/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Moshinsky.Aperture
public import LeanPool.C19Talbot.SpatialRate

/-! # Fourier preparations and committed C19 observations -/

@[expose] public section

open Complex MeasureTheory Filter Set C19Talbot C19Wigner C19SpeedLimit
open scoped Topology Interval

namespace Moshinsky
noncomputable section

/-- The Gaussian-regularized aperture spectrum, including inverse transform
normalization. These weights depend only on the preparation. -/
def spectralDensity (d width k : ℝ) : ℂ :=
  angularNormalization * exp (-(d : ℂ) * (k : ℂ)^2) * apertureSpectrum width k

/-- The positive branch's quadratic plane-wave factor in angular units. -/
def oscillator (t x k : ℝ) : ℂ := unitPhase (k*x + t*k^2)

theorem continuous_apertureSpectrum (width : ℝ) : Continuous (apertureSpectrum width) := by
  unfold apertureSpectrum
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  unfold Function.uncurry
  fun_prop

theorem continuous_spectralDensity (d width : ℝ) : Continuous (spectralDensity d width) :=
  (continuous_const.mul (by fun_prop :
    Continuous fun k : ℝ => exp (-(d : ℂ) * (k : ℂ)^2))).mul (continuous_apertureSpectrum width)

theorem continuous_oscillator (t x : ℝ) : Continuous (oscillator t x) := by
  unfold oscillator unitPhase
  fun_prop

theorem oscillator_norm (t x k : ℝ) : ‖oscillator t x k‖ = 1 := unitPhase_norm _

theorem apertureSpectrum_norm_le {width : ℝ} (hw : 0 ≤ width) (k : ℝ) :
    ‖apertureSpectrum width k‖ ≤ width := by
  unfold apertureSpectrum
  have hb (y : ℝ) : ‖exp (I * (y : ℂ) * (k : ℂ))‖ ≤ 1 := by
    simp [Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  exact (intervalIntegral.norm_integral_le_of_norm_le_const fun y _ => hb y).trans_eq
    (by simp [abs_of_nonneg hw])

theorem spectralDensity_integrable {width d : ℝ} (hw : 0 ≤ width) (hd : 0 < d) :
    Integrable (spectralDensity d width) := by
  refine ((integrable_exp_neg_mul_sq hd).const_mul
    (‖angularNormalization‖ * width)).mono'
      (continuous_spectralDensity d width).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun k => by
    unfold spectralDensity
    rw [norm_mul, norm_mul, Complex.norm_exp]
    have hh : (-(d : ℂ) * (k : ℂ)^2).re = -d*k^2 := by
      simp [pow_two, Complex.mul_re, Complex.mul_im]
    rw [hh]
    calc
      _ ≤ ‖angularNormalization‖ * Real.exp (-d*k^2) * width :=
        mul_le_mul_of_nonneg_left (apertureSpectrum_norm_le hw k) (by positivity)
      _ = _ := by ring

/-- The aperture's regularized propagation is the integral of its
prepared Fourier coefficients against the same quadratic phase. -/
theorem dampedAperture_eq_density (d t width x : ℝ) :
    dampedAperture d t width x = ∫ k : ℝ, spectralDensity d width k * oscillator t x k := by
  unfold dampedAperture
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun k => by
    unfold spectralDensity oscillator unitPhase spectralParameter
    push_cast
    rw [show -(↑d - I * ↑t : ℂ) * (k : ℂ)^2 =
      -(d : ℂ) * (k : ℂ)^2 + I * (t : ℂ) * (k : ℂ)^2 by ring,
      show I * ((k : ℂ) * (x : ℂ) + (t : ℂ) * (k : ℂ)^2) =
        I * (x : ℂ) * (k : ℂ) + I * (t : ℂ) * (k : ℂ)^2 by ring]
    rw [Complex.exp_add, Complex.exp_add]
    ring

/-- Physical angular-frequency cells have width step and integer labels
offset from origin. -/
def node (step : ℝ) (origin : ℤ) (i : ℕ) : ℝ := step * ((origin : ℝ) + i)

/-- Each coefficient is the spectral integral over one cell. The
sampling nodes are signed harmonics supported by the native packet. -/
def cellWeight (A : ℝ → ℂ) (step : ℝ) (origin : ℤ) {n : ℕ} (i : Fin n) : ℂ :=
  ∫ k in node step origin i.val..node step origin (i.val+1), A k

/-- The finite Fourier sum associated with those cells. -/
def spectralQuadrature (A : ℝ → ℂ) (step : ℝ) (origin : ℤ) (n : ℕ) (t x : ℝ) : ℂ :=
  ∑ i : Fin n, cellWeight A step origin i * oscillator t x (node step origin i.val)

private theorem cell_band_eq_sum {A : ℝ → ℂ} (hA : Continuous A)
    (step : ℝ) (origin : ℤ) (n : ℕ) (t x : ℝ) :
    (∫ k in node step origin 0..node step origin n, A k * oscillator t x k) =
      ∑ i : Fin n, ∫ k in node step origin i.val..node step origin (i.val+1),
        A k * oscillator t x k := by
  let g (i : ℕ) := ∫ k in node step origin i..node step origin (i+1), A k * oscillator t x k
  change _ = ∑ i : Fin n, g i.val
  rw [Fin.sum_univ_eq_sum_range]
  exact (intervalIntegral.sum_integral_adjacent_intervals fun _ _ =>
    (hA.mul (continuous_oscillator t x)).intervalIntegrable _ _).symm

/-- A pointwise phase-error bound on each cell propagates through
integration without assuming factorization of the wave or its spectrum. -/
theorem spectralQuadrature_error {A : ℝ → ℂ} (hA : Continuous A) {step : ℝ} (hs : 0 ≤ step)
    (origin : ℤ) (n : ℕ) (t x E : ℝ)
    (he : ∀ i : Fin n, ∀ k ∈ Icc (node step origin i.val) (node step origin (i.val+1)),
      ‖oscillator t x (node step origin i.val) - oscillator t x k‖ ≤ E) :
    ‖spectralQuadrature A step origin n t x -
        (∫ k in node step origin 0..node step origin n, A k * oscillator t x k)‖ ≤
      E * ∫ k in node step origin 0..node step origin n, ‖A k‖ := by
  rw [cell_band_eq_sum hA]
  unfold spectralQuadrature cellWeight
  rw [← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  rw [← intervalIntegral.sum_integral_adjacent_intervals
    (fun _ _ => hA.norm.intervalIntegrable _ _), Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum
  intro i _
  let lo := node step origin i.val
  let hi := node step origin (i.val+1)
  have hle : lo ≤ hi := by
    unfold lo hi node
    gcongr
    omega
  have ha : IntervalIntegrable (fun k => A k * oscillator t x lo) volume lo hi :=
    (hA.mul continuous_const).intervalIntegrable _ _
  have hb : IntervalIntegrable (fun k => A k * oscillator t x k) volume lo hi :=
    (hA.mul (continuous_oscillator t x)).intervalIntegrable _ _
  rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_sub ha hb]
  simp_rw [← mul_sub]
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.norm_integral_le_of_norm_le hle ?_
    ((continuous_const.mul hA.norm).intervalIntegrable lo hi)
  exact Filter.Eventually.of_forall fun k hk => by
    rw [norm_mul, mul_comm E]
    exact mul_le_mul_of_nonneg_left (he i k (Ioc_subset_Icc_self hk)) (norm_nonneg _)

/-- On each cell, the error is at most its width times the largest
phase derivative allowed by the endpoints and observation coordinates. -/
theorem oscillator_cell_error {step : ℝ} (hs : 0 ≤ step) (origin : ℤ) (n : ℕ)
    (t x R : ℝ) (hr : ∀ i : Fin n, ∀ k ∈ Icc (node step origin i.val)
      (node step origin (i.val+1)), |k| ≤ R) :
    ∀ i : Fin n, ∀ k ∈ Icc (node step origin i.val) (node step origin (i.val+1)),
      ‖oscillator t x (node step origin i.val) - oscillator t x k‖ ≤
        step * (|x| + 2*|t| * R) := by
  intro i k hk
  let a := node step origin i.val
  have hright : node step origin (i.val+1) = a + step := by
    dsimp [node, a]
    push_cast
    ring
  have ha : |a| ≤ R := hr i a ⟨le_rfl, hk.1.trans hk.2⟩
  have hka : |a-k| ≤ step := by
    rw [abs_of_nonpos (sub_nonpos.mpr hk.1)]
    have hh := hk.2
    rw [hright] at hh
    linarith
  have hb : |k| ≤ R := hr i k hk
  apply (unitPhase_sub_le _ _).trans
  rw [show a*x+t*a^2 - (k*x+t*k^2) = (a-k)*(x+t*(a+k)) by ring, abs_mul]
  refine mul_le_mul hka ?_ (abs_nonneg _) hs
  refine (abs_add_le ..).trans ?_
  rw [abs_mul]
  have hab : |a+k| ≤ 2*R := (abs_add_le ..).trans (by linarith)
  have := mul_le_mul_of_nonneg_left hab (abs_nonneg t)
  nlinarith

/-- The temporal and spatial change of units between the native Talbot
chart and the physical angular-frequency cell width. -/
def observedSlowTime (h step t : ℝ) : ℝ := t * step^2 / kineticCoefficient h

/-- Physical position read from the native lattice sample. -/
def physicalLocation (L : ℕ) (step : ℝ) (x : ℤ) : ℝ := gridSpacing L * x / step

theorem quadrature_eq_quadraticPacket {h step : ℝ} (hs : StableBand h) (hp : step ≠ 0)
    (L n : ℕ) (origin x : ℤ) (A : ℝ → ℂ) (t : ℝ) :
    spectralQuadrature A step origin n t (physicalLocation L step x) =
      quadraticPacket (fun i : Fin n => origin + i.val) (cellWeight A step origin)
        (observedSlowTime h step t * kineticCoefficient h) (gridSpacing L * x) := by
  unfold spectralQuadrature quadraticPacket
  apply Finset.sum_congr rfl
  intro i _
  unfold oscillator node physicalLocation observedSlowTime
  rw [div_mul_cancel₀ _ (kinetic_pos hs).ne']
  push_cast
  rw [C19Talbot.unitPhase_add, ← mul_assoc]
  have hspace : step * ((origin : ℝ) + i.val) * (gridSpacing L * (x : ℝ) / step) =
      ((origin : ℝ) + i.val) * (gridSpacing L * (x : ℝ)) := by
    field_simp
  have htime : t * (step * ((origin : ℝ) + i.val))^2 =
      t * step^2 * ((origin : ℝ) + i.val)^2 := by ring
  rw [hspace, htime]

/-- Actual integer-tick C19 error against the Fourier integral of a
frequency window. The two bounds are inherited dispersion and clock error,
plus the independently controlled spectral quadrature error. -/
private theorem native_fourier_window_error {h step t : ℝ} (hs : StableBand h) (hp : 0 < step)
    (ht : 0 ≤ t) (L : ℕ) [NeZero L] (n : ℕ) (origin x : ℤ) (j : Fin 2)
    {A : ℝ → ℂ} (hA : Continuous A) (R : ℝ)
    (hr : ∀ i : Fin n, ∀ k ∈ Icc (node step origin i.val) (node step origin (i.val+1)), |k| ≤ R) :
    let m := fun i : Fin n => origin + i.val
    let a := cellWeight A step origin (n := n)
    let τ := observedSlowTime h step t
    let y := physicalLocation L step x
    ‖nativeEnvelope L h m a (atTick h (gridSpacing L) τ) j x -
      (∫ k in node step origin 0..node step origin n, A k * oscillator t y k)‖ ≤
      τ * envelopeError h (gridSpacing L) m a + h * gridSpacing L^2 * clockWeight h m a +
        (step * (|y| + 2*|t| * R)) * ∫ k in node step origin 0..node step origin n, ‖A k‖ := by
  dsimp only
  have hτ : 0 ≤ observedSlowTime h step t :=
    div_nonneg (mul_nonneg ht (sq_nonneg _)) (kinetic_pos hs).le
  have hpkt := nativeEnvelope_bound L hs (fun i : Fin n => origin + i.val)
    (cellWeight A step origin) j x hτ le_rfl
  rw [← quadrature_eq_quadraticPacket hs hp.ne'] at hpkt
  have hquad := spectralQuadrature_error hA hp.le origin n t (physicalLocation L step x) _
    (oscillator_cell_error hp.le origin n t _ R hr)
  exact (norm_sub_le_norm_sub_add_norm_sub ..).trans (add_le_add hpkt hquad)

end
end Moshinsky
