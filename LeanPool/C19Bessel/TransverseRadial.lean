/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Bessel.TransverseSupport
public import Mathlib.Analysis.Real.Pi.Bounds

/-! # TransverseRadial for the finite-width cubic Bessel profile -/

@[expose] public section

namespace C19Bessel

open Ehrenfest C19Airy MeasureTheory

/-- The two smooth radial factors of the actual narrow preparation, with
the chart gates kept outside this definition. -/
noncomputable def preparedRadialTaper (p : ℝ × ℝ) : ℝ :=
  Real.smoothTransition
    ((Real.sin (2 * Real.pi * p.1) ^ 2 + Real.sin (2 * Real.pi * p.2) ^ 2 -
      (1 / 32 : ℝ) ^ 2) / ((1 / 8 : ℝ) ^ 2 - (1 / 32 : ℝ) ^ 2)) *
  Real.smoothTransition
    (((9 / 256 : ℝ) ^ 2 -
      (Real.sin (2 * Real.pi * p.1) ^ 2 + Real.sin (2 * Real.pi * p.2) ^ 2)) /
      (9 / 256 : ℝ) ^ 2)

/-- On the supported central square, a nonzero outer radial taper forces
both transverse chart gates to equal one. The bound is derived from the
prepared outer radius and the existing sine/angle inequality. -/
theorem transverse_chart_gates_one_of_outer_nonzero (p : ℝ × ℝ)
    (hp : p ∈ Set.Icc (-(1 / 25 : ℝ)) (1 / 25) ×ˢ
      Set.Icc (-(1 / 25 : ℝ)) (1 / 25))
    (ho : Real.smoothTransition
      (((9 / 256 : ℝ) ^ 2 -
        (Real.sin (2 * Real.pi * p.1) ^ 2 + Real.sin (2 * Real.pi * p.2) ^ 2)) /
        (9 / 256 : ℝ) ^ 2) ≠ 0) :
    C19Airy.chartGate (1 / 8) (1 / 4)
      (C19Airy.phase (2 * Real.pi * p.1)) = 1 ∧
    C19Airy.chartGate (1 / 8) (1 / 4)
      (C19Airy.phase (2 * Real.pi * p.2)) = 1 := by
  have hr : Real.sin (2 * Real.pi * p.1) ^ 2 +
      Real.sin (2 * Real.pi * p.2) ^ 2 < (9 / 256 : ℝ) ^ 2 := by
    have hd : 0 < ((9 / 256 : ℝ) ^ 2 -
        (Real.sin (2 * Real.pi * p.1) ^ 2 + Real.sin (2 * Real.pi * p.2) ^ 2)) /
        (9 / 256 : ℝ) ^ 2 := by
      by_contra hn
      exact ho (Real.smoothTransition.zero_of_nonpos (le_of_not_gt hn))
    have hsq : (0 : ℝ) < (9 / 256 : ℝ) ^ 2 := by norm_num
    exact sub_pos.mp ((div_pos_iff_of_pos_right hsq).mp hd)
  have hgate (t : ℝ) (ht : |t| ≤ (1 / 25 : ℝ))
      (hpart : Real.sin (2 * Real.pi * t) ^ 2 ≤
        Real.sin (2 * Real.pi * p.1) ^ 2 + Real.sin (2 * Real.pi * p.2) ^ 2) :
      C19Airy.chartGate (1 / 8) (1 / 4)
        (C19Airy.phase (2 * Real.pi * t)) = 1 := by
    have htheta : |2 * Real.pi * t| ≤ (9 / 32 : ℝ) := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      have hm := mul_le_mul_of_nonneg_left ht
        (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      nlinarith [Real.pi_lt_d2]
    have ha := angle_sq_le_sine_sq htheta
    have hsmall : |2 * Real.pi * t| ≤ (1 / 8 : ℝ) := by
      have hs : (2 * Real.pi * t) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
        nlinarith [hr, hpart, ha]
      exact (sq_le_sq.mp hs).trans_eq (by norm_num)
    exact C19Airy.chartGate_angle_plateau (1 / 8) (1 / 4)
      (2 * Real.pi * t) (by norm_num) (by norm_num) hsmall
  constructor
  · exact hgate p.1 (abs_le.mpr hp.1)
      (by nlinarith [sq_nonneg (Real.sin (2 * Real.pi * p.2))])
  · exact hgate p.2 (abs_le.mpr hp.2)
      (by nlinarith [sq_nonneg (Real.sin (2 * Real.pi * p.1))])

/-- The prepared transverse integrand is exactly a phase times the radial
taper on the supported square. If the outer taper vanishes, both sides
vanish; otherwise the preceding theorem removes the transverse chart gates. -/
theorem prepared_transverse_radial_on_small_square
    (site : Stage1Native.SharedAction.CubicSite) (p : ℝ × ℝ)
    (hp : p ∈ Set.Icc (-(1 / 25 : ℝ)) (1 / 25) ×ˢ
      Set.Icc (-(1 / 25 : ℝ)) (1 / 25)) :
    preparedTransverseFactor site ![p.1,p.2] =
      C19Airy.phase ((2 * Real.pi * p.1) * (site 0 : ℝ) +
        (2 * Real.pi * p.2) * (site 1 : ℝ)) *
      (preparedRadialTaper p : ℂ) := by
  by_cases ho : Real.smoothTransition
      (((9 / 256 : ℝ) ^ 2 -
        (Real.sin (2 * Real.pi * p.1) ^ 2 + Real.sin (2 * Real.pi * p.2) ^ 2)) /
        (9 / 256 : ℝ) ^ 2) = 0
  · simp [preparedTransverseFactor, preparedRadialTaper, ho]
  · obtain ⟨h0,h1⟩ := transverse_chart_gates_one_of_outer_nonzero p hp ho
    unfold preparedTransverseFactor preparedRadialTaper
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [h0, h1]
    simp only [Complex.ofReal_one, mul_one, Complex.ofReal_mul]
    ring

/-- The transverse factor of the *actual* prepared ring is an ordinary
planar Fourier integral of its declared smooth radial taper. The original
Brillouin measure and chart gates are removed only after support is proved. -/
theorem prepared_transverse_integral_radial_square
    (site : Stage1Native.SharedAction.CubicSite) :
    (∫ p : ℝ × ℝ, preparedTransverseFactor site ![p.1,p.2]
      ∂((volume.restrict (Set.Ioc (-(1 / 2 : ℝ)) (1 / 2))).prod
        (volume.restrict (Set.Ioc (-(1 / 2 : ℝ)) (1 / 2))))) =
    ∫ p in (Set.Icc (-(1 / 25 : ℝ)) (1 / 25) ×ˢ
        Set.Icc (-(1 / 25 : ℝ)) (1 / 25)),
      C19Airy.phase ((2 * Real.pi * p.1) * (site 0 : ℝ) +
        (2 * Real.pi * p.2) * (site 1 : ℝ)) *
      (preparedRadialTaper p : ℂ) ∂(volume.prod volume) := by
  rw [prepared_transverse_integral_planar_square]
  apply setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc)
  intro p hp
  exact prepared_transverse_radial_on_small_square site p hp

/-- The literal prepared native packet, rather than a surrogate ideal ring,
is an axial factor times the certified transverse radial integral. -/
theorem prepared_ring_initial_radial_square (dt : ℝ)
    (site : Stage1Native.SharedAction.CubicSite) :
    packetAt dt (narrowForwardRing (9 / 256)) 0 site =
      (∫ z : ℝ, preparedAxialFactor site z
        ∂(volume.restrict (Set.Ioc (-(1 / 2 : ℝ)) (1 / 2)))) *
      (∫ p in (Set.Icc (-(1 / 25 : ℝ)) (1 / 25) ×ˢ
          Set.Icc (-(1 / 25 : ℝ)) (1 / 25)),
        C19Airy.phase ((2 * Real.pi * p.1) * (site 0 : ℝ) +
          (2 * Real.pi * p.2) * (site 1 : ℝ)) *
        (preparedRadialTaper p : ℂ) ∂(volume.prod volume)) := by
  rw [prepared_ring_initial_integral_factors,
    prepared_transverse_pair_integral,
    prepared_transverse_integral_radial_square]

/-- The declared radial taper has no nonzero tails outside the tighter
angular chart square, even after the transverse chart gates are removed. -/
theorem prepared_radial_taper_angle_support
    (site : Stage1Native.SharedAction.CubicSite) (p : ℝ × ℝ)
    (hp : p ∈ Set.Icc (-(1 / 25 : ℝ)) (1 / 25) ×ˢ
      Set.Icc (-(1 / 25 : ℝ)) (1 / 25))
    (hw : preparedRadialTaper p ≠ 0) :
    |2 * Real.pi * p.1| ≤ (1 / 25 : ℝ) ∧
      |2 * Real.pi * p.2| ≤ (1 / 25 : ℝ) := by
  have hphase : C19Airy.phase ((2 * Real.pi * p.1) * (site 0 : ℝ) +
      (2 * Real.pi * p.2) * (site 1 : ℝ)) ≠ 0 := by
    intro hz
    have hn := C19Airy.norm_phase
      ((2 * Real.pi * p.1) * (site 0 : ℝ) +
        (2 * Real.pi * p.2) * (site 1 : ℝ))
    rw [hz, norm_zero] at hn
    norm_num at hn
  have hcast : (preparedRadialTaper p : ℂ) ≠ 0 := by
    exact_mod_cast hw
  have ht : preparedTransverseFactor site ![p.1,p.2] ≠ 0 := by
    rw [prepared_transverse_radial_on_small_square site p hp]
    exact mul_ne_zero hphase hcast
  have hv : ∀ a : Fin 2,
      ![p.1,p.2] a ∈ Set.Ioc (-(1 / 2 : ℝ)) (1 / 2) := by
    intro a
    fin_cases a
    · simpa using (show p.1 ∈ Set.Ioc (-(1 / 2 : ℝ)) (1 / 2) by
        exact ⟨by nlinarith [hp.1.1], by nlinarith [hp.1.2]⟩)
    · simpa using (show p.2 ∈ Set.Ioc (-(1 / 2 : ℝ)) (1 / 2) by
        exact ⟨by nlinarith [hp.2.1], by nlinarith [hp.2.2]⟩)
  simpa only [Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] using
    prepared_transverse_angle_support site ![p.1,p.2] hv ht

end C19Bessel
