/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187MehlerHermiteMoment
public import LeanPool.C187.C187PassBMehler

/-! The one-coordinate harmonic heat kernel with kinetic coefficient one half. -/

@[expose] public section

open MeasureTheory Real

namespace C187.PassB

noncomputable section

/-- Undo the ground-state transform of the displacement Mehler transition and
rescale its variance to that of a single oscillator coordinate. -/
def harmonicMehlerAxis (ω t x y : ℝ) : ℝ :=
  exp (-ω * t / 2 - ω * x ^ 2 / 2 + ω * y ^ 2 / 2) *
    (Real.sqrt 2 * Mehler.axis ω t (Real.sqrt 2 * x) (Real.sqrt 2 * y))

private theorem harmonicMehlerAxis_orbital_subst {ω t : ℝ} (hω : 0 < ω) (ht : 0 < t)
    (x z : ℝ) (n : ℕ) :
    let q := Mehler.drift ω t
    let s := Mehler.scale ω t
    let y := q * x + Real.sqrt s * z
    harmonicMehlerAxis ω t x y * hermiteOrbital ω n y =
      (exp (-ω * t / 2 - ω * x ^ 2 / 2) / (Real.sqrt s * Real.sqrt (2 * π))) *
        (mehlerHermiteValue n (q * (Real.sqrt (2 * ω) * x) +
          (Real.sqrt (2 * ω) * Real.sqrt s) * z) * hermiteMehlerGaussian z) := by
  dsimp only
  let q := Mehler.drift ω t
  let s := Mehler.scale ω t
  let y := q * x + Real.sqrt s * z
  have hs : 0 < s := Mehler.scale_pos hω ht
  have hπ : 0 < π := Real.pi_pos
  have hDisp : q * (Real.sqrt 2 * x) - Real.sqrt 2 * y = -(Real.sqrt 2 * Real.sqrt s * z) := by
    dsimp only [y]
    ring
  have hExp : -((-(Real.sqrt 2 * Real.sqrt s * z)) ^ 2) / (4 * s) = -z ^ 2 / 2 := by
    rw [neg_sq (Real.sqrt 2 * Real.sqrt s * z), mul_pow, mul_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt hs.le]
    field_simp
    ring
  have hArg : Real.sqrt (2 * ω) * y = q * (Real.sqrt (2 * ω) * x) +
      (Real.sqrt (2 * ω) * Real.sqrt s) * z := by dsimp only [y]; ring
  have hGround : exp (-ω * t / 2 - ω * x ^ 2 / 2 + ω * y ^ 2 / 2) *
      exp (-ω / 2 * y ^ 2) = exp (-ω * t / 2 - ω * x ^ 2 / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  change harmonicMehlerAxis ω t x y * hermiteOrbital ω n y = _
  unfold harmonicMehlerAxis Mehler.axis Mehler.density hermiteOrbital
  change exp (-ω * t / 2 - ω * x ^ 2 / 2 + ω * y ^ 2 / 2) *
      (Real.sqrt 2 * (exp (-(q * (Real.sqrt 2 * x) - Real.sqrt 2 * y) ^ 2 / (4 * s)) /
        Real.sqrt s / (2 * Real.sqrt π))) *
      (mehlerHermiteValue n (Real.sqrt (2 * ω) * y) * exp (-ω / 2 * y ^ 2)) = _
  rw [hDisp, hExp, hArg, hermiteMehlerGaussian]
  have hConst : Real.sqrt 2 / (Real.sqrt s * (2 * Real.sqrt π)) =
      1 / (Real.sqrt s * Real.sqrt (2 * π)) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    field_simp [Real.sqrt_ne_zero'.mpr hs, Real.sqrt_ne_zero'.mpr hπ]
    nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    _ = (exp (-ω * t / 2 - ω * x ^ 2 / 2 + ω * y ^ 2 / 2) * exp (-ω / 2 * y ^ 2)) *
        (Real.sqrt 2 / (Real.sqrt s * (2 * Real.sqrt π))) *
        (mehlerHermiteValue n (q * (Real.sqrt (2 * ω) * x) +
          Real.sqrt (2 * ω) * Real.sqrt s * z) * exp (-z ^ 2 / 2)) := by ring
    _ = _ := by rw [hGround, hConst]; ring

private theorem integral_harmonicMehler_axis_pair {ω t : ℝ} (hω : 0 < ω) (ht : 0 < t)
    (x : ℝ) (n : ℕ) :
    Integrable (fun y => harmonicMehlerAxis ω t x y * hermiteOrbital ω n y) ∧
    (∫ y, harmonicMehlerAxis ω t x y * hermiteOrbital ω n y) =
      exp (-t * ((n : ℝ) + 1 / 2) * ω) * hermiteOrbital ω n x := by
  let q := Mehler.drift ω t
  let s := Mehler.scale ω t
  let σ := Real.sqrt s
  let a := Real.sqrt (2 * ω)
  let b := a * σ
  let C := exp (-ω * t / 2 - ω * x ^ 2 / 2) / (σ * Real.sqrt (2 * π))
  let F (y : ℝ) := harmonicMehlerAxis ω t x y * hermiteOrbital ω n y
  have hs : 0 < s := Mehler.scale_pos hω ht
  have hσ : 0 < σ := Real.sqrt_pos.2 hs
  have hMass : (∫ z, hermiteMehlerGaussian z) = Real.sqrt (2 * π) := by
    have h := integral_gaussian (1 / 2 : ℝ)
    convert h using 1
    · apply integral_congr_ae
      refine ae_of_all volume fun z => ?_
      change exp (-z ^ 2 / 2) = exp (-(1 / 2 : ℝ) * z ^ 2)
      congr 1
      ring
    · congr 1
      ring
  have hVar : b ^ 2 + q ^ 2 = 1 := by
    change (a * σ) ^ 2 + (Mehler.drift ω t) ^ 2 = 1
    rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * ω), Real.sq_sqrt hs.le,
      Mehler.drift, pow_two, ← Real.exp_add]
    change (2 * ω) * ((1 - exp (-(2 * ω) * t)) / (2 * ω)) + exp (-ω * t + -ω * t) = 1
    rw [show -ω * t + -ω * t = -(2 * ω) * t by ring]
    field_simp
    ring
  have hSub (z : ℝ) : F (q * x + σ * z) =
      C * (mehlerHermiteValue n (q * (a * x) + b * z) * hermiteMehlerGaussian z) :=
    harmonicMehlerAxis_orbital_subst hω ht x z n
  have hInt : Integrable (fun z => F (q * x + σ * z)) :=
    ((integrable_mehlerHermiteMoment (q * (a * x)) b n).const_mul C).congr
      (ae_of_all volume fun z => (hSub z).symm)
  have hScale := (integrable_comp_mul_left_iff (fun y => F (q * x + y)) hσ.ne').mp hInt
  have hTrans := measurePreserving_add_left (volume : Measure ℝ) (-(q * x))
  refine ⟨(hTrans.integrable_comp_of_integrable hScale).congr ?_, ?_⟩
  · exact ae_of_all volume fun y => by change F (q * x + (-(q * x) + y)) = F y; congr 1; ring
  · change (∫ y, F y) = _
    have hChange : (∫ z, F (q * x + σ * z)) = σ⁻¹ * (∫ y, F y) := by
      rw [Measure.integral_comp_mul_left (fun y => F (q * x + y)) σ,
        integral_add_left_eq_self, abs_of_pos (inv_pos.mpr hσ), smul_eq_mul]
    have hResult : (∫ y, F y) = σ * (C * mehlerHermiteMoment (q * (a * x)) b n) := by
      have hApply : (∫ z, F (q * x + σ * z)) = C * mehlerHermiteMoment (q * (a*x)) b n := by
        rw [mehlerHermiteMoment, ← integral_const_mul]
        exact integral_congr_ae (ae_of_all volume hSub)
      calc
        _ = σ * (σ⁻¹ * (∫ y, F y)) := by rw [← mul_assoc, mul_inv_cancel₀ hσ.ne', one_mul]
        _ = _ := congrArg (σ * ·) (hChange.symm.trans hApply)
    rw [hResult, mehlerHermiteMoment_eq hVar, hMass]
    have hExp : exp (-ω * t / 2 - ω * x ^ 2 / 2) * q ^ n =
        exp (-t * ((n : ℝ) + 1 / 2) * ω) * exp (-ω / 2 * x ^ 2) := by
      dsimp only [q, Mehler.drift]
      rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    have hCancel : σ * C * Real.sqrt (2 * π) = exp (-ω * t / 2 - ω * x ^ 2 / 2) := by
      dsimp only [C]
      field_simp [hσ.ne', Real.sqrt_ne_zero'.mpr (by positivity : 0 < 2 * π)]
    change σ * (C * (Real.sqrt (2 * π) * q ^ n * mehlerHermiteValue n (a * x))) =
      exp (-t * ((n : ℝ) + 1 / 2) * ω) * (mehlerHermiteValue n (a * x) * exp (-ω / 2 * x ^ 2))
    calc
      _ = (σ * C * Real.sqrt (2 * π)) * q ^ n * mehlerHermiteValue n (a * x) := by ring
      _ = _ := by rw [hCancel, hExp]; ring

/-- Positive-frequency harmonic Mehler action on the literal normalized Hermite orbital. -/
theorem harmonicMehlerAxis_normalizedHermite {ω t : ℝ} (hω : 0 < ω) (ht : 0 < t)
    (n : ℕ) (x : ℝ) :
    Integrable (fun y => harmonicMehlerAxis ω t x y * normalizedHermiteOrbital ω n y) ∧
    (∫ y, harmonicMehlerAxis ω t x y * normalizedHermiteOrbital ω n y) =
      exp (-t * (((n : ℝ) + 1 / 2) * ω)) * normalizedHermiteOrbital ω n x := by
  have h := integral_harmonicMehler_axis_pair hω ht x n
  let c := Real.sqrt (Real.sqrt ω) / Real.sqrt ((n.factorial : ℝ) * Real.sqrt π)
  have hn (y : ℝ) : normalizedHermiteOrbital ω n y = c * hermiteOrbital ω n y := rfl
  simp_rw [hn, mul_left_comm (harmonicMehlerAxis ω t x _)]
  refine ⟨h.1.const_mul c, ?_⟩
  rw [integral_const_mul, h.2]
  ring_nf

end

end C187.PassB


namespace C187.PassB

/-- Ground-state Mehler transport in the standardized normal coordinate. -/
theorem harmonicMehlerAxis_ground_subst {ω t : ℝ} (hω : 0 < ω) (ht : 0 < t)
    (x z : ℝ) :
    let q := Mehler.drift ω t
    let s := Mehler.scale ω t
    let y := q * x + Real.sqrt s * z
    harmonicMehlerAxis ω t x y * Real.exp (-ω / 2 * y ^ 2) =
      (Real.exp (-ω * t / 2 - ω * x ^ 2 / 2) /
        (Real.sqrt s * Real.sqrt (2 * Real.pi))) * hermiteMehlerGaussian z := by
  have h := harmonicMehlerAxis_orbital_subst hω ht x z 0
  simp only [hermiteOrbital, mehlerHermiteValue, Polynomial.hermite_zero, map_one, one_mul] at h
  exact h

end C187.PassB
