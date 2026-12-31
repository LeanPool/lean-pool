/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Bessel.TransverseFubini
public import LeanPool.C19Bessel.SineChartIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # AngleScaling for the finite-width cubic Bessel profile -/

@[expose] public section

namespace C19Bessel

open MeasureTheory Ehrenfest
open scoped Interval


/-- Rescale both coordinates of a nested interval integral, retaining the
two Jacobian factors. This identity is independent of the wave model. -/
theorem double_interval_scale (g : ℝ → ℝ → ℂ) (a b c : ℝ) :
    c • (c • ∫ x in a..b, ∫ y in a..b, g (c * x) (c * y)) =
    ∫ θ in c * a..c * b, ∫ φ in c * a..c * b, g θ φ := by
  calc
    _ = c • (∫ x in a..b, c • ∫ y in a..b, g (c * x) (c * y)) := by
      rw [intervalIntegral.integral_smul]
    _ = c • (∫ x in a..b, ∫ φ in c * a..c * b, g (c * x) φ) := by
      simp_rw [intervalIntegral.smul_integral_comp_mul_left]
    _ = ∫ θ in c * a..c * b, ∫ φ in c * a..c * b, g θ φ := by
      exact intervalIntegral.smul_integral_comp_mul_left
        (fun θ => ∫ φ in c * a..c * b, g θ φ) c

/-- The same declared smooth radial taper in angular coordinates. -/
noncomputable def preparedAngleIntegrand
    (site : Stage1Native.SharedAction.CubicSite) (θ φ : ℝ) : ℂ :=
  C19Airy.phase (θ * (site 0 : ℝ) + φ * (site 1 : ℝ)) *
  ((Real.smoothTransition
      ((Real.sin θ ^ 2 + Real.sin φ ^ 2 - (1 / 32 : ℝ) ^ 2) /
        ((1 / 8 : ℝ) ^ 2 - (1 / 32 : ℝ) ^ 2)) *
    Real.smoothTransition
      (((9 / 256 : ℝ) ^ 2 - (Real.sin θ ^ 2 + Real.sin φ ^ 2)) /
        (9 / 256 : ℝ) ^ 2)) : ℂ)

theorem prepared_radial_plane_is_angle
    (site : Stage1Native.SharedAction.CubicSite) (x y : ℝ) :
    preparedRadialPlaneIntegrand site (x,y) =
      preparedAngleIntegrand site (2 * Real.pi * x) (2 * Real.pi * y) := by
  simp only [preparedRadialPlaneIntegrand, preparedAngleIntegrand,
    preparedRadialTaper, Complex.ofReal_mul]

/-- The actual prepared transverse integral has an exact angular-coordinate
representation with both `2π` measure factors. -/
theorem prepared_transverse_angle_integral
    (site : Stage1Native.SharedAction.CubicSite) :
    (2 * Real.pi : ℝ) • ((2 * Real.pi : ℝ) •
      (∫ p in (Set.Icc (-(1 / 25 : ℝ)) (1 / 25) ×ˢ
          Set.Icc (-(1 / 25 : ℝ)) (1 / 25)),
        preparedRadialPlaneIntegrand site p ∂(volume.prod volume))) =
    ∫ θ in (2 * Real.pi) * (-(1 / 25 : ℝ))..(2 * Real.pi) * (1 / 25 : ℝ),
      ∫ φ in (2 * Real.pi) * (-(1 / 25 : ℝ))..(2 * Real.pi) * (1 / 25 : ℝ),
        preparedAngleIntegrand site θ φ := by
  rw [prepared_transverse_radial_nested_interval]
  simp_rw [prepared_radial_plane_is_angle]
  exact double_interval_scale (preparedAngleIntegrand site)
    (-(1 / 25 : ℝ)) (1 / 25 : ℝ) (2 * Real.pi)

/-- On the scaled angular integration square, the *actual* taper is zero
outside the smaller angle square used by the sine substitution. -/
theorem prepared_angle_integrand_support
    (site : Stage1Native.SharedAction.CubicSite) (θ φ : ℝ)
    (hθ : θ ∈ Set.Icc ((2 * Real.pi) * (-(1 / 25 : ℝ)))
      ((2 * Real.pi) * (1 / 25 : ℝ)))
    (hφ : φ ∈ Set.Icc ((2 * Real.pi) * (-(1 / 25 : ℝ)))
      ((2 * Real.pi) * (1 / 25 : ℝ)))
    (hn : preparedAngleIntegrand site θ φ ≠ 0) :
    |θ| ≤ (1 / 25 : ℝ) ∧ |φ| ≤ (1 / 25 : ℝ) := by
  have hw : preparedSineRadialWeight
      (Real.sin θ ^ 2 + Real.sin φ ^ 2) ≠ 0 := by
    by_contra hz
    have heq : preparedAngleIntegrand site θ φ =
        C19Airy.phase (θ * (site 0 : ℝ) + φ * (site 1 : ℝ)) *
          (preparedSineRadialWeight
            (Real.sin θ ^ 2 + Real.sin φ ^ 2) : ℂ) := by
      simp only [preparedAngleIntegrand, preparedSineRadialWeight,
        Complex.ofReal_mul]
    apply hn
    rw [heq, hz]
    simp
  have hs := (prepared_sine_radial_weight_shell hw).2
  have hband (t : ℝ)
      (ht : t ∈ Set.Icc ((2 * Real.pi) * (-(1 / 25 : ℝ)))
        ((2 * Real.pi) * (1 / 25 : ℝ))) :
      |t| ≤ (9 / 32 : ℝ) := by
    apply abs_le.mpr
    constructor <;> nlinarith [ht.1, ht.2, Real.pi_lt_d2]
  have haθ := angle_sq_le_sine_sq (hband θ hθ)
  have haφ := angle_sq_le_sine_sq (hband φ hφ)
  constructor
  · have hsq : θ ^ 2 ≤ (1 / 25 : ℝ) ^ 2 := by
      nlinarith [hs, haθ, sq_nonneg (Real.sin φ)]
    simpa using (sq_le_sq.mp hsq)
  · have hsq : φ ^ 2 ≤ (1 / 25 : ℝ) ^ 2 := by
      nlinarith [hs, haφ, sq_nonneg (Real.sin θ)]
    simpa using (sq_le_sq.mp hsq)

theorem wide_sine_bound :
    0 < Real.sin (2 * Real.pi / 25) ∧
      Real.sin (2 * Real.pi / 25) < 1 := by
  have hβ : 0 < 2 * Real.pi / 25 := by positivity
  have hβpi : 2 * Real.pi / 25 < Real.pi := by
    nlinarith [Real.pi_pos]
  have hβone : 2 * Real.pi / 25 < 1 := by
    nlinarith [Real.pi_lt_d2]
  exact ⟨Real.sin_pos_of_pos_of_lt_pi hβ hβpi,
    (Real.sin_le hβ.le).trans_lt hβone⟩

/-- Exact sine substitution on the *full* angular interval reached by the
prepared Brillouin-square scaling. Its radial taper vanishes outside the
smaller occupied band, but no support restriction is needed for this identity. -/
theorem wide_sine_chart_interval_integral (h : ℝ → ℂ)
    (hh : Continuous h) :
    (∫ u in -(Real.sin (2 * Real.pi / 25))..Real.sin (2 * Real.pi / 25),
      ((1 / Real.sqrt (1 - u ^ 2) : ℝ) • h (Real.arcsin u))) =
    ∫ θ in -(2 * Real.pi / 25)..(2 * Real.pi / 25), h θ := by
  let σ : ℝ := Real.sin (2 * Real.pi / 25)
  have hσ : 0 < σ ∧ σ < 1 := wide_sine_bound
  have hb (u : ℝ) (hu : u ∈ Set.uIcc (-σ) σ) :
      -1 < u ∧ u < 1 := by
    rw [Set.uIcc_of_le (by linarith [hσ.1])] at hu
    constructor <;> linarith [hu.1, hu.2, hσ.2]
  have hd (u : ℝ) (hu : u ∈ Set.uIcc (-σ) σ) :
      HasDerivAt Real.arcsin (1 / Real.sqrt (1 - u ^ 2)) u := by
    obtain ⟨hlo,hhi⟩ := hb u hu
    exact Real.hasDerivAt_arcsin (by linarith) (by linarith)
  have hc : ContinuousOn (fun u : ℝ => 1 / Real.sqrt (1 - u ^ 2))
      (Set.uIcc (-σ) σ) := by
    intro u hu
    obtain ⟨hlo,hhi⟩ := hb u hu
    have hpos : 0 < 1 - u ^ 2 := by nlinarith
    have hsqrt : Real.sqrt (1 - u ^ 2) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
    have hcont : ContinuousAt (fun v : ℝ => 1 / Real.sqrt (1 - v ^ 2)) u := by
      fun_prop (disch := assumption)
    exact hcont.continuousWithinAt
  have hβ : -(Real.pi/2) ≤ 2 * Real.pi / 25 ∧
      2 * Real.pi / 25 ≤ Real.pi/2 := by
    constructor <;> nlinarith [Real.pi_pos]
  have hplus : Real.arcsin σ = 2 * Real.pi / 25 :=
    Real.arcsin_sin hβ.1 hβ.2
  have hminus : Real.arcsin (-σ) = -(2 * Real.pi / 25) := by
    have hnegsin : -σ = Real.sin (-(2 * Real.pi / 25)) := by
      simp only [σ, Real.sin_neg]
    rw [hnegsin]
    exact Real.arcsin_sin (by nlinarith [Real.pi_pos])
      (by nlinarith [Real.pi_pos])
  convert intervalIntegral.integral_deriv_smul_comp' hd hc hh.continuousOn using 1
  · rfl
  · rw [hminus, hplus]

/-- Apply the wide exact substitution separately to both transverse
coordinates, without omitting either square-root Jacobian. -/
theorem wide_sine_chart_double_integral (g : ℝ → ℝ → ℂ)
    (hrow : ∀ θ, Continuous (g θ))
    (hcol : Continuous (fun θ =>
      ∫ φ in -(2 * Real.pi / 25)..(2 * Real.pi / 25), g θ φ)) :
    (∫ u in -(Real.sin (2 * Real.pi / 25))..Real.sin (2 * Real.pi / 25),
      ((1 / Real.sqrt (1 - u ^ 2) : ℝ) •
        (∫ v in -(Real.sin (2 * Real.pi / 25))..Real.sin (2 * Real.pi / 25),
          ((1 / Real.sqrt (1 - v ^ 2) : ℝ) •
            g (Real.arcsin u) (Real.arcsin v))))) =
    ∫ θ in -(2 * Real.pi / 25)..(2 * Real.pi / 25),
      ∫ φ in -(2 * Real.pi / 25)..(2 * Real.pi / 25), g θ φ := by
  have hinner (u : ℝ) :
      (∫ v in -(Real.sin (2 * Real.pi / 25))..Real.sin (2 * Real.pi / 25),
        ((1 / Real.sqrt (1 - v ^ 2) : ℝ) •
          g (Real.arcsin u) (Real.arcsin v))) =
      ∫ φ in -(2 * Real.pi / 25)..(2 * Real.pi / 25),
        g (Real.arcsin u) φ :=
    wide_sine_chart_interval_integral (g (Real.arcsin u)) (hrow _)
  simp_rw [hinner]
  exact wide_sine_chart_interval_integral
    (fun θ => ∫ φ in -(2 * Real.pi / 25)..(2 * Real.pi / 25), g θ φ) hcol

set_option maxHeartbeats 1000000 in
-- The two-variable continuity and integral reductions need this budget.
private theorem prepared_angle_integrand_continuous
    (site : Stage1Native.SharedAction.CubicSite) :
    Continuous (fun p : ℝ × ℝ => preparedAngleIntegrand site p.1 p.2) := by
  unfold preparedAngleIntegrand C19Airy.phase
  fun_prop (disch := norm_num)

set_option maxHeartbeats 1000000 in
-- The two-variable continuity and integral reductions need this budget.
/-- The two hypotheses of the wide sine change of variables hold for the
actual smooth prepared angular integrand. -/
theorem prepared_angle_integrand_continuity
    (site : Stage1Native.SharedAction.CubicSite) :
    (∀ θ, Continuous (preparedAngleIntegrand site θ)) ∧
    Continuous (fun θ => ∫ φ in -(2 * Real.pi / 25)..(2 * Real.pi / 25),
      preparedAngleIntegrand site θ φ) := by
  have hc := prepared_angle_integrand_continuous site
  constructor
  · intro θ
    have hmap : Continuous (fun φ : ℝ => (θ, φ)) :=
      continuous_const.prodMk continuous_id
    simpa only [Function.comp_def, Prod.fst, Prod.snd] using hc.comp hmap
  · have hset : Continuous (fun θ =>
        ∫ φ in Set.Icc (-(2 * Real.pi / 25)) (2 * Real.pi / 25),
          preparedAngleIntegrand site θ φ) :=
      continuous_parametric_integral_of_continuous hc isCompact_Icc
    convert hset using 1
    funext θ
    rw [integral_Icc_eq_integral_Ioc]
    exact (intervalIntegral.integral_of_le
      (f := fun φ : ℝ => preparedAngleIntegrand site θ φ) (by
      nlinarith [Real.pi_pos] :
      (-(2 * Real.pi / 25)) ≤ (2 * Real.pi / 25)))

/-- The exact prepared angular integral equals a two-coordinate sine-plane
integral with both Jacobians and the original radial taper retained. -/
theorem prepared_angle_integral_sine_chart
    (site : Stage1Native.SharedAction.CubicSite) :
    (∫ θ in -(2 * Real.pi / 25)..(2 * Real.pi / 25),
      ∫ φ in -(2 * Real.pi / 25)..(2 * Real.pi / 25),
        preparedAngleIntegrand site θ φ) =
    ∫ u in -(Real.sin (2 * Real.pi / 25))..Real.sin (2 * Real.pi / 25),
      ((1 / Real.sqrt (1 - u ^ 2) : ℝ) •
        (∫ v in -(Real.sin (2 * Real.pi / 25))..Real.sin (2 * Real.pi / 25),
          ((1 / Real.sqrt (1 - v ^ 2) : ℝ) •
            preparedAngleIntegrand site (Real.arcsin u) (Real.arcsin v)))) := by
  obtain ⟨hrow,hcol⟩ := prepared_angle_integrand_continuity site
  exact (wide_sine_chart_double_integral
    (preparedAngleIntegrand site) hrow hcol).symm

/-- The sine-plane readout of the exact prepared ring, with both Jacobians. -/
noncomputable def preparedSinePlaneIntegral
    (site : Stage1Native.SharedAction.CubicSite) : ℂ :=
  ∫ u in -(Real.sin (2 * Real.pi / 25))..Real.sin (2 * Real.pi / 25),
    ((1 / Real.sqrt (1 - u ^ 2) : ℝ) •
      (∫ v in -(Real.sin (2 * Real.pi / 25))..Real.sin (2 * Real.pi / 25),
        ((1 / Real.sqrt (1 - v ^ 2) : ℝ) •
          preparedAngleIntegrand site (Real.arcsin u) (Real.arcsin v))))

/-- Exact preparation-to-sine equality for the transverse integral. -/
theorem prepared_transverse_sine_chart
    (site : Stage1Native.SharedAction.CubicSite) :
    (2 * Real.pi : ℝ) • ((2 * Real.pi : ℝ) •
      (∫ p in (Set.Icc (-(1 / 25 : ℝ)) (1 / 25) ×ˢ
          Set.Icc (-(1 / 25 : ℝ)) (1 / 25)),
        preparedRadialPlaneIntegrand site p ∂(volume.prod volume))) =
    preparedSinePlaneIntegral site := by
  rw [prepared_transverse_angle_integral]
  have hlow : (2 * Real.pi) * (-(1 / 25 : ℝ)) = -(2 * Real.pi / 25) := by ring
  have hhigh : (2 * Real.pi) * (1 / 25 : ℝ) = 2 * Real.pi / 25 := by ring
  rw [hlow, hhigh]
  exact prepared_angle_integral_sine_chart site

/-- The *literal native prepared packet* equals its axial factor times the
sine-plane integral, with the two `2π` measure factors still explicit. -/
theorem prepared_ring_initial_sine_chart (dt : ℝ)
    (site : Stage1Native.SharedAction.CubicSite) :
    (2 * Real.pi : ℝ) • ((2 * Real.pi : ℝ) •
      packetAt dt (narrowForwardRing (9 / 256)) 0 site) =
    (∫ z : ℝ, preparedAxialFactor site z
      ∂(volume.restrict (Set.Ioc (-(1 / 2 : ℝ)) (1 / 2)))) *
      preparedSinePlaneIntegral site := by
  rw [prepared_ring_initial_radial_square]
  let A : ℂ := ∫ z : ℝ, preparedAxialFactor site z
    ∂(volume.restrict (Set.Ioc (-(1 / 2 : ℝ)) (1 / 2)))
  let T : ℂ := ∫ p in (Set.Icc (-(1 / 25 : ℝ)) (1 / 25) ×ˢ
      Set.Icc (-(1 / 25 : ℝ)) (1 / 25)),
    preparedRadialPlaneIntegrand site p ∂(volume.prod volume)
  have ht : (2 * Real.pi : ℝ) • ((2 * Real.pi : ℝ) • T) =
      preparedSinePlaneIntegral site := prepared_transverse_sine_chart site
  change (2 * Real.pi : ℝ) • ((2 * Real.pi : ℝ) • (A * T)) =
    A * preparedSinePlaneIntegral site
  rw [← ht]
  calc
    (2 * Real.pi : ℝ) • ((2 * Real.pi : ℝ) • (A * T)) =
        (2 * Real.pi : ℝ) • (A * ((2 * Real.pi : ℝ) • T)) := by
      exact congrArg ((2 * Real.pi : ℝ) • ·)
        (mul_smul_comm (2 * Real.pi : ℝ) A T).symm
    _ = A * ((2 * Real.pi : ℝ) • ((2 * Real.pi : ℝ) • T)) := by
      exact (mul_smul_comm (2 * Real.pi : ℝ) A
        ((2 * Real.pi : ℝ) • T)).symm

end C19Bessel
