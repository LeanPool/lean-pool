/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19Ehrenfest.Motion
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Explicit long-wave error for the surviving lattice observables -/

@[expose] public section

namespace Ehrenfest

noncomputable section

open LeanEinstein.V37Substrate MeasureTheory
open scoped ComplexConjugate

/-- A band condition on nonzero spectral weight, expressed in radians per
lattice site. The existential lift avoids an arbitrary real representative at
the periodic seam. -/
def InBand (F : Spectrum) (r : ℝ) : Prop :=
  ∀ x : Torus, F x ≠ 0 → ∃ u, toTorus u = x ∧ ∀ a, |radians u a| ≤ r

private theorem sin_linear_error (x : ℝ) : |Real.sin x - x| ≤ |x|^3 / 6 := by
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx, abs_of_nonpos (sub_nonpos.mpr (Real.sin_le hx))]
    linarith [Real.sin_ge_sub_cube hx]
  · have hneg : 0 ≤ -x := by linarith
    have h := Real.sin_ge_sub_cube hneg
    rw [Real.sin_neg] at h
    rw [abs_of_nonpos (by linarith : x ≤ 0),
      abs_of_nonneg (by linarith [Real.sin_le hneg, Real.sin_neg x] : 0 ≤ Real.sin x - x)]
    linarith

private theorem coordinate_le_one (a : Fin 3) (d : C19Neighbor) :
    |(c19Coord a d : ℝ)| ≤ 1 := by
  change |(LeanDirac.c19Coord a d : ℝ)| ≤ 1
  fin_cases a <;> fin_cases d <;> norm_num [LeanDirac.c19Coord]

theorem momentum_calibration (u : Fin 3 → ℝ) (a : Fin 3) (r : ℝ) (hr : 0 ≤ r)
    (hu : ∀ b, |radians u b| ≤ r) :
    |momentumSymbol a (toTorus u) - radians u a| ≤ 3 * r ^ 3 := by
  let e (d : C19Neighbor) := LeanDirac.c19PhaseAngle (radians u) d
  have hf (d : C19Neighbor) : (bond d (toTorus u)).im = Real.sin (e d) := by
    rw [bond_on_lift, LeanDirac.c19Character, mul_comm Complex.I, Complex.exp_ofReal_mul_I]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero,
      zero_add, e]
  have hl : (∑ d : C19Neighbor, c19Weight d * (c19Coord a d : ℝ) * e d) =
      12 * radians u a :=
    LeanDirac.c19_linear_axis_moment (radians u) a
  unfold momentumSymbol
  simp_rw [hf]
  have hid :
      (∑ d : C19Neighbor, c19Weight d * (c19Coord a d : ℝ) * Real.sin (e d)) / 12 -
          radians u a =
      (∑ d : C19Neighbor, c19Weight d * (c19Coord a d : ℝ) * (Real.sin (e d) - e d)) / 12 := by
    rw [show radians u a = (∑ d : C19Neighbor, c19Weight d * (c19Coord a d : ℝ) * e d) / 12 by
      rw [hl]; ring, ← sub_div, ← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro d _
    ring
  rw [hid, abs_div, abs_of_nonneg (by norm_num : 0 ≤ (12 : ℝ))]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 12)).2
  calc
    |∑ d : C19Neighbor, c19Weight d * (c19Coord a d : ℝ) *
      (Real.sin (e d) - e d)| ≤ ∑ d : C19Neighbor, |c19Weight d * (c19Coord a d : ℝ) *
        (Real.sin (e d) - e d)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d : C19Neighbor, c19Weight d * ((2 * r) ^ 3 / 6) := by
      apply Finset.sum_le_sum
      intro d _
      have hw : 0 ≤ c19Weight d := (LeanDirac.c19_weight_positive d).le
      have ha : |e d| ≤ 2 * r := LeanDirac.c19_phase_angle_abs_le_two_mul _ _ hr hu d
      have hb : |Real.sin (e d) - e d| ≤ (2 * r) ^ 3 / 6 :=
        (sin_linear_error _).trans (div_le_div_of_nonneg_right (by gcongr) (by norm_num))
      rw [abs_mul, abs_mul, abs_of_nonneg hw, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hw
      exact (mul_le_mul_of_nonneg_right (coordinate_le_one a d) (abs_nonneg _)).trans
        (by simpa using hb)
    _ ≤ 3 * r ^ 3 * 12 := by
      rw [← Finset.sum_mul, weight_sum]
      nlinarith [pow_nonneg hr 3]

private theorem spatial_small (u : Fin 3 → ℝ) (r : ℝ) (hr : 0 ≤ r)
    (hu : ∀ a, |radians u a| ≤ r) :
    spatial (toTorus u) ≤ 96 * r ^ 2 := by
  unfold spatial
  calc
    _ ≤ ∑ d : C19Neighbor, c19Weight d * ((2 * r) ^ 2) := by
      apply Finset.sum_le_sum
      intro d _
      have hd := LeanDirac.c19_phase_angle_abs_le_two_mul (radians u) r hr hu d
      apply mul_le_mul_of_nonneg_left _ (LeanDirac.c19_weight_positive d).le
      rw [bond_on_lift, LeanDirac.c19Character, mul_comm Complex.I, Complex.exp_ofReal_mul_I]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
      let z := LeanDirac.c19PhaseAngle (radians u) d
      have hz : |Real.sin (z / 2)| ≤ |z / 2| := Real.abs_sin_le_abs
      have hs := (sq_le_sq.mpr hz)
      have hc := Real.cos_two_mul (z / 2)
      rw [show 2 * (z / 2)=z by ring] at hc
      have hh : z ^ 2 ≤ (2 * r) ^ 2 := sq_le_sq.mpr (by simpa [abs_of_nonneg hr] using hd)
      nlinarith [Real.sin_sq_add_cos_sq (z / 2)]
    _ = _ := by rw [← Finset.sum_mul, weight_sum]; ring

private theorem inverse_rate_error (dt : ℝ) (ht : 0 < dt) (hsmall : dt ≤ 1 / 25)
    (u : Fin 3 → ℝ) (r : ℝ) (hr : 0 ≤ r) (hu : ∀ a, |radians u a| ≤ r) :
    |(rate dt (toTorus u))⁻¹ - (19 : ℝ)⁻¹| ≤ r ^ 2 + 15 * dt ^ 2 := by
  let x := toTorus u
  let K := energySq x
  let R := rate dt x
  have hh := step_stable_small dt ht hsmall
  have hR : 0 < R := rate_positive dt hh x
  have hK0 : 361 ≤ K := by
    unfold K energySq
    norm_num [chi0]
    linarith [spatial_nonneg x]
  have hK1 : K ≤ 457 := energySq_le x
  have hdt : dt ^ 2 ≤ (1 / 25 : ℝ) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hsmall) (show 0 ≤ 1 / 25 + dt by positivity)]
  have hpr : dt ^ 2 * K ≤ (1 / 25 : ℝ) ^ 2 * 457 :=
    mul_le_mul hdt hK1 (by linarith) (by positivity)
  have hRs : R ^ 2 = K * (1 - dt ^ 2 * K / 4) :=
    Real.sq_sqrt (rate_nonneg dt hh x)
  have hR10 : 10 ≤ R := by
    have hL : K * (7 / 10 : ℝ) ≤ K * (1 - dt ^ 2 * K / 4) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith
  have hDb : 3610 ≤ R * 19 * (R + 19) := by nlinarith [sq_nonneg R]
  have hG : |R ^ 2 - 361| ≤ 96 * r ^ 2 + (457 ^ 2 / 4) * dt ^ 2 := by
    rw [hRs, show K * (1-dt ^ 2 * K / 4) - 361 = spatial x - (K ^ 2 / 4) * dt ^ 2 by
      unfold K energySq; norm_num [chi0]; ring]
    have hk : K ^ 2 ≤ (457 : ℝ) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hK1) (show 0 ≤ 457 + K by linarith)]
    have hk' : (K ^ 2 / 4) * dt ^ 2 ≤ (457 ^ 2 / 4) * dt ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    have htri : |spatial x - (K ^ 2 / 4) * dt ^ 2| ≤ |spatial x| + |(K ^ 2 / 4) * dt ^ 2| := by
      simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (spatial x) 0 ((K ^ 2 / 4) * dt ^ 2)
    exact htri.trans (by
      have hnon : 0 ≤ (K ^ 2 / 4) * dt ^ 2 := by positivity
      rw [abs_of_nonneg (spatial_nonneg _), abs_of_nonneg hnon]
      exact add_le_add (spatial_small u r hr hu) hk')
  have he : R⁻¹ - (19 : ℝ)⁻¹ = -(R ^ 2-361) / (R * 19 * (R + 19)) := by
    have hplus : R + 19 ≠ 0 := (show 0 < R + 19 by positivity).ne'
    field_simp [hR.ne', hplus]
    ring
  change |R⁻¹ - (19 : ℝ)⁻¹| ≤ _
  rw [he, abs_div, abs_neg, abs_of_pos (show 0 < R * 19 * (R + 19) by positivity)]
  apply (div_le_iff₀ (by positivity)).2
  refine hG.trans ?_
  calc
    96 * r ^ 2 + (457 ^ 2 / 4) * dt ^ 2 ≤ (r ^ 2 + 15 * dt ^ 2) * 3610 := by
      nlinarith [sq_nonneg r, sq_nonneg dt]
    _ ≤ _ := mul_le_mul_of_nonneg_left hDb (by positivity)

/-- Pointwise group-velocity error against the calibrated native phase
momentum. Spatial and temporal errors vanish separately. -/
theorem velocity_error (dt r : ℝ) (ht : 0 < dt) (hsmall : dt ≤ 1 / 25) (hr : 0 ≤ r)
    (u : Fin 3 → ℝ) (hu : ∀ a, |radians u a| ≤ r) (a : Fin 3) :
    |velocity dt a (toTorus u) - (12 / 19 : ℝ) * momentumSymbol a (toTorus u)| ≤
      12 * (r + 3 * r ^ 3) * (r ^ 2 + 15 * dt ^ 2) := by
  let p := momentumSymbol a (toTorus u)
  have hp := abs_sub_le p (radians u a) 0
  simp only [sub_zero] at hp
  have hpb : |p| ≤ r + 3 * r ^ 3 := by
    linarith [momentum_calibration u a r hr hu, hu a]
  change |12 * p / rate dt (toTorus u) - (12 / 19 : ℝ) * p| ≤ _
  rw [show 12 * p / rate dt (toTorus u) - (12 / 19 : ℝ) * p =
    12 * p * ((rate dt (toTorus u))⁻¹ - (19 : ℝ)⁻¹) by ring, abs_mul, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 12)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hpb (by norm_num))
    (inverse_rate_error dt ht hsmall u r hr hu) (abs_nonneg _) (by positivity)

/-- The quantitative continuum comparison for the actual moving centroid and
the actual conserved lattice momentum, in the native long-wave chart. -/
theorem continuum_displacement_bound (dt r : ℝ) (ht : 0 < dt) (hd : dt ≤ 1 / 25)
    (hr : 0 ≤ r) {a : Fin 3} {F : Spectrum} (S : AxisSmooth a F)
    (hF : 0 < weight F) (hb : InBand F r) (n : ℕ) :
    |center a (packetAt dt F n) - center a (packetAt dt F 0) -
      (n : ℝ) * dt * (12 / 19 : ℝ) * meanMomentum a (packetAt dt F n)| ≤
      (n : ℝ) * dt * (12 * (r + 3 * r ^ 3) * (r ^ 2 + 15 * dt ^ 2)) := by
  let B := 12 * (r + 3 * r ^ 3) * (r ^ 2 + 15 * dt ^ 2)
  let hs := step_stable_small dt ht hd
  let D (x : Torus) := velocity dt a x - (12 / 19 : ℝ) * momentumSymbol a x
  have hcont : Continuous D :=
    (continuous_velocity dt hs a).sub (continuous_const.mul (continuous_momentumSymbol a))
  have hf : Continuous (fun x => Complex.normSq (F x)) :=
    Complex.continuous_normSq.comp F.continuous
  have hI : |∫ x : Torus, Complex.normSq (F x) * D x| ≤ weight F * B := by
    calc
      _ ≤ ∫ x : Torus, |Complex.normSq (F x) * D x| := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (f := fun x : Torus => Complex.normSq (F x) * D x)
      _ ≤ ∫ x : Torus, Complex.normSq (F x) * B := by
        apply integral_mono (continuous_integrable ((hf.mul hcont).abs))
          (continuous_integrable (hf.mul continuous_const))
        intro x
        by_cases h : F x = 0
        · simp [h]
        · obtain ⟨u, rfl, hu⟩ := hb x h
          change |Complex.normSq (F (toTorus u)) * D (toTorus u)| ≤
            Complex.normSq (F (toTorus u)) * B
          rw [abs_mul, abs_of_nonneg (Complex.normSq_nonneg _)]
          exact mul_le_mul_of_nonneg_left (velocity_error dt r ht hd hr u hu a)
            (Complex.normSq_nonneg _)
      _ = _ := by rw [integral_mul_const]; rfl
  have hm :
      mean F (velocity dt a) - (12 / 19 : ℝ) * mean F (momentumSymbol a) =
        (∫ x : Torus, Complex.normSq (F x) * D x) / weight F := by
    have he (x : Torus) : Complex.normSq (F x) * D x =
        Complex.normSq (F x) * velocity dt a x -
          (12 / 19 : ℝ) * (Complex.normSq (F x) * momentumSymbol a x) := by
      unfold D
      ring
    unfold mean
    simp_rw [he]
    have hvel : Integrable (fun x : Torus => Complex.normSq (F x) * velocity dt a x) :=
      continuous_integrable (hf.mul (continuous_velocity dt hs a))
    have hmom : Integrable (fun x : Torus =>
        (12 / 19 : ℝ) * (Complex.normSq (F x) * momentumSymbol a x)) :=
      continuous_integrable (continuous_const.mul (hf.mul (continuous_momentumSymbol a)))
    rw [integral_sub hvel hmom, integral_const_mul]
    ring
  rw [lattice_motion dt hs S n, lattice_momentum_conserved dt hs F a n]
  rw [show center a (packetAt dt F 0) + (n : ℝ) * dt * mean F (velocity dt a) -
      center a (packetAt dt F 0) - (n : ℝ) * dt * (12 / 19 : ℝ) * mean F (momentumSymbol a) =
    ((n : ℝ) * dt) * (mean F (velocity dt a) - (12 / 19 : ℝ) * mean F (momentumSymbol a)) by ring]
  rw [hm, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) * dt), abs_div, abs_of_pos hF]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (div_le_iff₀ hF).2
  change _ ≤ B * weight F
  rw [mul_comm]
  exact hI

/-- Under the Schrödinger zoom, a wave-number band of radius `h * R` in native
coordinates keeps the same resolved radius `R`. After division by the
observed elapsed slow time the drift-rate error is uniform in the number of
steps and goes to zero as spatial scale and the centered time step decrease. -/
theorem scaled_drift_bound (h R dt : ℝ) (hh : 0 < h) (hR : 0 ≤ R) (ht : 0 < dt)
    (hd : dt ≤ 1 / 25) {a : Fin 3} {F : Spectrum} (S : AxisSmooth a F)
    (hF : 0 < weight F) (hb : InBand F (h * R)) {n : ℕ} (hn : 0 < n) :
    |h * (center a (packetAt dt F n) - center a (packetAt dt F 0)) /
        (h ^ 2 * ((n : ℝ) * dt)) -
      (12 / 19 : ℝ) * (meanMomentum a (packetAt dt F n) / h)| ≤
      12 * (R + 3 * h ^ 2 * R ^ 3) * (h ^ 2 * R ^ 2 + 15 * dt ^ 2) := by
  have htime : 0 < (n : ℝ) * dt := mul_pos (by exact_mod_cast hn) ht
  have hden : 0 < h * ((n : ℝ) * dt) := mul_pos hh htime
  have bound := continuum_displacement_bound dt (h * R) ht hd (mul_nonneg hh.le hR)
    S hF hb n
  let X := center a (packetAt dt F n) - center a (packetAt dt F 0)
  let P := meanMomentum a (packetAt dt F n)
  change |h * X / (h ^ 2 * ((n : ℝ) * dt)) - (12 / 19 : ℝ) * (P / h)| ≤ _
  rw [show h * X / (h ^ 2 * ((n : ℝ) * dt)) - (12 / 19 : ℝ) * (P / h) =
      (X - (n : ℝ) * dt * (12 / 19 : ℝ) * P) / (h * ((n : ℝ) * dt)) by
    field_simp [hh.ne', htime.ne']]
  rw [abs_div, abs_of_pos hden]
  apply (div_le_iff₀ hden).2
  convert bound using 1
  ring

end

end Ehrenfest
