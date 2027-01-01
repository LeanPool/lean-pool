/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from the MIT-licensed gpartin/LeanYoungInterferenceDerivation at
commit 10e8896db4a4d934de3435f08cfe0b53704e27ae.
-/

module

public import LeanPool.C19YoungInterference.OutgoingScreen
public import TauCeti.Analysis.PDE.Helmholtz.Kernel

/-!
# Independent outgoing Helmholtz kernel comparison

The native prepared time-domain spherical traces use a positive frequency
and a common detector reference. We compare their exact tone amplitudes
to Tau Ceti's independently formalized three-dimensional outgoing kernel,
at the actual native displacement. The native measured screen limit is
transported through this equality, not replaced by an assumed PDE.
-/

@[expose] public section

namespace YoungInterference.HelmholtzComparison

open PeriodicSampling Screen ScreenPlacement MeasureTheory Filter
open scoped Topology
noncomputable section

/-- The Euclidean vector of the actual native coordinate displacement. -/
def displacement (x y : Point) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (x - y)

theorem norm_displacement (x y : Point) :
    ‖displacement x y‖ = separation x y := by
  rw [EuclideanSpace.norm_eq]
  simp [displacement, separation, Real.norm_eq_abs, sq_abs]

private theorem phasor_exp (t : ℝ) :
    phasor t = Complex.exp (Complex.I * (t : ℂ)) := by
  rw [mul_comm, Complex.exp_ofReal_mul_I]
  apply Complex.ext <;> simp only [phasor, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, mul_one, mul_zero, add_zero, zero_add, sub_zero]

/-- One actual native outgoing trace equals the independent Helmholtz
kernel, with the explicit normalization 4π and the original pulse tone. -/
theorem outgoing_tone_eq_helmholtz (omega c : ℝ) (ho : 0 < omega) (hc : 0 < c)
    (x y : Point) (hr : 0 < separation x y) (g : ℝ → ℂ) :
    tone omega (outgoingTrace c (separation x y) g) =
      (4 * (Real.pi : ℂ)) *
        TauCeti.helmholtzKernel (EuclideanSpace ℝ (Fin 3))
          (omega/c) (displacement x y) * tone omega g := by
  have hk : 0 < omega/c := div_pos ho hc
  have hx : displacement x y ≠ 0 := by
    intro hz
    have he := norm_displacement x y
    rw [hz, norm_zero] at he
    linarith
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  have hker := TauCeti.helmholtzKernel_of_finrank_eq_three hdim hk hx
  rw [outgoingTone, hker, norm_displacement]
  rw [show omega * (separation x y/c) = (omega/c) * separation x y by ring, phasor_exp]
  push_cast
  rw [← mul_assoc Complex.I]
  have hr' : (separation x y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hr', hpi]

private theorem pair_tone_as_sum (omega c r0 r1 sign : ℝ) (g : ℝ → ℂ)
    (hg : Integrable (toneIntegrand omega g)) :
    tone omega (pairTrace c r0 r1 sign g) =
      tone omega (outgoingTrace c r0 g) + (sign : ℂ) * tone omega (outgoingTrace c r1 g) := by
  have h0 := outgoing_integrable omega c r0 g hg
  have h1 := (outgoing_integrable omega c r1 g hg).const_mul (sign : ℂ)
  have he (t : ℝ) : toneIntegrand omega (pairTrace c r0 r1 sign g) t =
      toneIntegrand omega (outgoingTrace c r0 g) t +
        (sign : ℂ) * toneIntegrand omega (outgoingTrace c r1 g) t := by
    simp only [toneIntegrand, pairTrace]
    ring
  change (∫ t, toneIntegrand omega (pairTrace c r0 r1 sign g) t) = _
  simp_rw [he]
  rw [integral_add h0 h1, integral_const_mul]
  rfl

/-- The external two-source kernel amplitude in the actual native
coordinate positions, including the original relative launch sign. -/
def kernelPairTone (omega c : ℝ) (x y0 y1 : Point) (sign : ℝ)
    (g : ℝ → ℂ) : ℂ :=
  (4 * (Real.pi : ℂ)) *
    (TauCeti.helmholtzKernel (EuclideanSpace ℝ (Fin 3)) (omega/c) (displacement x y0) +
      (sign : ℂ) *
        TauCeti.helmholtzKernel (EuclideanSpace ℝ (Fin 3)) (omega/c) (displacement x y1)) *
    tone omega g

theorem pair_tone_eq_helmholtz (omega c : ℝ) (ho : 0 < omega) (hc : 0 < c)
    (x y0 y1 : Point) (hr0 : 0 < separation x y0) (hr1 : 0 < separation x y1)
    (sign : ℝ) (g : ℝ → ℂ) (hg : Integrable (toneIntegrand omega g)) :
    tone omega (pairTrace c (separation x y0) (separation x y1) sign g) =
      kernelPairTone omega c x y0 y1 sign g := by
  rw [pair_tone_as_sum omega c _ _ sign g hg,
    outgoing_tone_eq_helmholtz omega c ho hc x y0 hr0 g,
    outgoing_tone_eq_helmholtz omega c ho hc x y1 hr1 g]
  unfold kernelPairTone
  ring

/-- Actual external-kernel screen power at the same native positions and
the same inverse screen distance used in the native measured limit. -/
def kernelScreenPower (omega c R d s sign : ℝ) (g : ℝ → ℂ) : ℝ :=
  Complex.normSq (kernelPairTone omega c (detectorPoint R s) (portPoint d)
    (portPoint (-d)) sign g / ((R⁻¹ : ℝ) : ℂ))

theorem kernel_screen_power_eq_native (omega c R d s sign : ℝ)
    (ho : 0 < omega) (hc : 0 < c) (hR : 0 < R) (hs : |s| ≤ 1)
    (hz : |d * R⁻¹ / 2| < 1) (g : ℝ → ℂ) (hg : Integrable (toneIntegrand omega g)) :
    kernelScreenPower omega c R d s sign g =
      Complex.normSq (tone omega g) * Screen.intensity d s (omega/c) R⁻¹ sign := by
  have hb0 := (radius_bounds (by simpa only [abs_neg] using hz.le :
    |-(d*R⁻¹/2)| ≤ 1) hs).1
  have hb1 := (radius_bounds hz.le hs).1
  have hn0 : 0 < radius (-(d*R⁻¹/2)) s := by rw [abs_neg] at hb0; linarith
  have hn1 : 0 < radius (d*R⁻¹/2) s := by linarith
  have hr0 : 0 < separation (detectorPoint R s) (portPoint d) := by
    rw [distance_positive_port R d s hR hs]
    exact mul_pos hR hn0
  have hr1 : 0 < separation (detectorPoint R s) (portPoint (-d)) := by
    rw [distance_negative_port R d s hR hs]
    exact mul_pos hR hn1
  unfold kernelScreenPower
  rw [← pair_tone_eq_helmholtz omega c ho hc _ _ _ hr0 hr1 sign g hg,
    distance_positive_port R d s hR hs, distance_negative_port R d s hR hs]
  have hh := localTracePower omega c d s R⁻¹ sign g (inv_pos.mpr hR) hs hz hg
  dsimp only at hh
  rw [div_inv_eq_mul, div_inv_eq_mul] at hh
  simpa only [mul_comm (radius (-(d*R⁻¹/2)) s) R,
    mul_comm (radius (d*R⁻¹/2) s) R] using hh

open Native Amplitude Refinement Window ScreenPulse PulseReference LocalScreen OutgoingScreen

/-- The original actual measured screen family has the independently
formalized kernel power as its exact same refinement limit. -/
theorem native_screen_family_helmholtz (R d s sign : ℝ)
    (hR : |d| / 2 + 16 ≤ R) (hs : |s| ≤ 1) :
    let h := clockRatio
    let L := extent R d
    let omega : ℝ := 1/10
    let f := fun m => sample (N := meshSize m) h L (shot L R d s sign (origin R d))
    (∀ m, Tendsto (fun a => observedPower (screenDetector h L omega m (detectorSite m)) h a R⁻¹
      (f m 0) (f m 1)) (𝓝[≠] 0)
      (𝓝 (Complex.normSq ((screenDetector h L omega m (detectorSite m)).tangentRecord h
        (f m 0) (f m 1) / ((R⁻¹ : ℝ) : ℂ))))) ∧
    Tendsto (fun m => Complex.normSq ((screenDetector h L omega m (detectorSite m)).tangentRecord h
      (f m 0) (f m 1) / ((R⁻¹ : ℝ) : ℂ))) atTop
      (𝓝 (kernelScreenPower omega speed R d s sign signal)) := by
  dsimp only
  have hd := abs_nonneg d
  have hRp : 0 < R := by linarith
  have hz : |d*R⁻¹/2| < 1 := by
    rw [show d*R⁻¹/2 = (d/2)/R by ring, abs_div, abs_div, abs_of_nonneg hRp.le]
    rw [show |(2:ℝ)| = 2 by norm_num]
    exact (div_lt_iff₀ hRp).2 (by linarith)
  rw [kernel_screen_power_eq_native (1/10) speed R d s sign
    (by norm_num) speed_pos hRp hs hz signal (reference_integrable _)]
  exact screen_family R d s sign hR hs

/-- The explicit native midline at R=17 and distinct ports d=2 has
positive constructive and exactly zero destructive normalized power in
the same independent kernel comparison. -/
theorem kernel_screen_midline_controls :
    0 < kernelScreenPower (1/10) speed 17 2 0 1 signal ∧
      kernelScreenPower (1/10) speed 17 2 0 (-1) signal = 0 := by
  have he (sign : ℝ) := kernel_screen_power_eq_native (1/10) speed 17 2 0 sign
    (by norm_num) speed_pos (by norm_num) (by norm_num) (by norm_num)
    signal (reference_integrable _)
  rw [he 1, he (-1)]
  let r := radius (2*(17:ℝ)⁻¹/2) 0
  have hr : 0 < r := by
    dsimp [r, radius]
    positivity
  have hrEq : radius (-(2*(17:ℝ)⁻¹/2)) 0 = r := by
    dsimp [r, radius]
    congr 1
    ring
  have hrEq' : radius (2*(17:ℝ)⁻¹/2) 0 = r := rfl
  have hgap : pathDifference 2 0 (17:ℝ)⁻¹ = 0 := by simp [pathDifference]
  have hp : amplitude 2 0 ((1/10)/speed) (17:ℝ)⁻¹ 1 =
      2 * ((r⁻¹ : ℝ) : ℂ) := by
    simp only [amplitude, hrEq, hrEq', hgap, mul_zero, phasor_zero,
      Complex.ofReal_one, one_mul, mul_one]
    ring
  have hm : amplitude 2 0 ((1/10)/speed) (17:ℝ)⁻¹ (-1) = 0 := by
    simp only [amplitude, hrEq, hrEq', hgap, mul_zero, phasor_zero,
      Complex.ofReal_neg, Complex.ofReal_one, mul_one]
    ring
  have ht : tone (1/10) signal ≠ 0 := by
    intro h
    have hn := nonzero_tone
    rw [h, Complex.zero_re] at hn
    exact (lt_irrefl 0) hn
  have hn : 2 * ((r⁻¹ : ℝ) : ℂ) ≠ 0 := mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr (inv_ne_zero hr.ne'))
  constructor
  · rw [Screen.intensity, hp]
    exact mul_pos (Complex.normSq_pos.mpr ht) (Complex.normSq_pos.mpr hn)
  · rw [Screen.intensity, hm]
    simp

end
end YoungInterference.HelmholtzComparison
