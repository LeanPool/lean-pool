/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Airy.Center
public import LeanPool.C19Airy.Profile

/-! # Cubic-phase spectral preparations -/

@[expose] public section

namespace C19Airy

noncomputable section

open Ehrenfest UnitAddTorus MeasureTheory Stage1Native.SharedAction
open scoped Ehrenfest

/-- The native one-axis Fourier character, evaluated on the Brillouin torus. -/
def axisCharacter (a : Fin 3) : Spectrum := mFourier (Pi.single a 1)

theorem axisCharacter_on_lift (a : Fin 3) (u : Fin 3 → ℝ) :
    axisCharacter a (toTorus u) = phase (2 * Real.pi * u a) := by
  unfold axisCharacter phase
  rw [monomial_on_lift]
  congr 2
  unfold LeanDirac.latticePhase radians
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb]
  · simp

/-- A torus-periodic cubic spectral phase. Near the origin it has the
desired cubic term, while any chosen aperture supplies the spectral taper. -/
def periodicCubic (a : Fin 3) (strength : ℝ) (A : Spectrum) : Spectrum :=
  ⟨fun x => A x * phase (strength * (axisCharacter a x).im ^ 3),
    A.continuous.mul (by
      unfold phase
      have hc := Complex.continuous_im.comp (axisCharacter a).continuous
      exact Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul (hc.pow 3)))))⟩

theorem periodicCubic_power (a : Fin 3) (strength : ℝ) (A : Spectrum) (x : Torus) :
    Complex.normSq (periodicCubic a strength A x) = Complex.normSq (A x) := by
  change Complex.normSq (A x * phase _) = _
  rw [map_mul, Complex.normSq_eq_norm_sq (phase _), norm_phase]
  norm_num

theorem periodicCubic_weight (a : Fin 3) (strength : ℝ) (A : Spectrum) :
    weight (periodicCubic a strength A) = weight A := by
  unfold weight
  simp_rw [periodicCubic_power]

theorem character_along (a b : Fin 3) (t : ℝ) (x : Torus) :
    HasDerivAt (fun u => axisCharacter a (axisShift b u x))
      (axisCharacter a (axisShift b t x) *
        (Complex.I * ((2 * Real.pi * (((Pi.single a (1 : ℤ) : Fin 3 → ℤ) b : ℤ) : ℝ) : ℝ) :
            ℂ))) t := by
  let k : ℂ :=
    Complex.I * ((2 * Real.pi * (((Pi.single a (1 : ℤ) : Fin 3 → ℤ) b : ℤ) : ℝ) : ℝ) : ℂ)
  have he (u : ℝ) : axisCharacter a (axisShift b u x) =
      axisCharacter a x * Complex.exp (k * (u : ℂ)) := by
    unfold axisCharacter
    rw [monomial_axisShift]
    congr 2
    unfold k
    push_cast
    ring
  simp_rw [he]
  convert (((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul k).cexp).const_mul
    (axisCharacter a x) using 1
  · funext u
    rw [Complex.ofRealCLM_apply]
  · change axisCharacter a x * Complex.exp (k * (t : ℂ)) * k = _
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one]
    ring

/-- Regularity needed for the literal first moment is preserved by the
periodic cubic preparation, along any of the three spatial axes. -/
def periodicCubicSmooth (a b : Fin 3) (strength : ℝ) {A : Spectrum}
    (S : AxisSmooth b A) : AxisSmooth b (periodicCubic a strength A) := by
  let k : ℂ :=
    Complex.I * ((2 * Real.pi * (((Pi.single a (1 : ℤ) : Fin 3 → ℤ) b : ℤ) : ℝ) : ℝ) : ℂ)
  let j : Torus → ℝ := fun x => (axisCharacter a x).im
  let j' : Torus → ℝ := fun x => (axisCharacter a x * k).im
  let z : Torus → ℂ := fun x => phase (strength * (j x) ^ 3)
  have hj : Continuous j := Complex.continuous_im.comp (axisCharacter a).continuous
  have hj' : Continuous j' :=
    Complex.continuous_im.comp ((axisCharacter a).continuous.mul continuous_const)
  have hz : Continuous z := by
    unfold z phase
    exact Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul (hj.pow 3))))
  let z' : Torus → ℂ := fun x =>
    z x * (Complex.I * ((strength * (3 * (j x) ^ 2 * j' x) : ℝ) : ℂ))
  have hz' : Continuous z' :=
    hz.mul (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.mul ((continuous_const.mul (hj.pow 2)).mul hj'))))
  refine ⟨⟨fun x => S.slope x * z x + A x * z' x,
    (S.slope.continuous.mul hz).add (A.continuous.mul hz')⟩, ?_⟩
  intro x t
  have hjd : HasDerivAt (fun u => j (axisShift b u x)) (j' (axisShift b t x)) t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (character_along a b t x)
  have hd : HasDerivAt (fun u => strength * (j (axisShift b u x)) ^ 3)
      (strength * (3 * (j (axisShift b t x)) ^ 2 * j' (axisShift b t x))) t := by
    exact (hjd.pow 3).const_mul strength
  have hzd : HasDerivAt (fun u => z (axisShift b u x)) (z' (axisShift b t x)) t :=
    (hd.ofReal_comp.const_mul Complex.I).cexp
  exact (S.along x t).mul hzd

theorem periodicCubic_center_fixed (dt : ℝ) (hs : StableStep dt)
    (a b : Fin 3) (strength : ℝ) {A : Spectrum} (S : AxisSmooth b A)
    (heven : ∀ x : Torus, Complex.normSq (A (-x)) = Complex.normSq (A x)) (n : ℕ) :
    center b (packetAt dt (periodicCubic a strength A) n) =
      center b (packetAt dt (periodicCubic a strength A) 0) :=
  center_fixed dt hs (periodicCubicSmooth a b strength S)
    (fun x => by rw [periodicCubic_power, periodicCubic_power, heven]) n

/-- A nonvacuous normalizable cubic-phase preparation for the fixed-center
statement. Its total intensity is one on every tick and every coordinate
center stays fixed. The aperture here is constant. -/
theorem unit_cubic_fixed_center (a : Fin 3) (strength : ℝ) (n : ℕ) :
    mass (packetAt (1 / 25) (periodicCubic a strength 1) n) = 1 ∧
    ∀ b, center b (packetAt (1 / 25) (periodicCubic a strength 1) n) =
      center b (packetAt (1 / 25) (periodicCubic a strength 1) 0) := by
  have h := step_stable_small (1 / 25) (by norm_num) le_rfl
  refine ⟨?_, fun b => periodicCubic_center_fixed _ h a b strength ?_ ?_ n⟩
  · rw [packet_mass_fixed _ h, periodicCubic_weight, weight]
    simp
  · refine ⟨0, fun x t => ?_⟩
    simpa using (hasDerivAt_const t (1 : ℂ))
  · simp

/-- Real unimodular phase errors can be bounded directly in radians. -/
theorem phase_lipschitz (u v : ℝ) : ‖phase u - phase v‖ ≤ |u - v| := by
  have h : phase u = phase (u - v) * phase v := by rw [← phase_add]; congr 1; ring
  rw [h, ← sub_one_mul, norm_mul, norm_phase, mul_one]
  simpa [phase, Real.norm_eq_abs] using
    (Real.norm_exp_I_mul_ofReal_sub_one_le (x := u - v))

end
end C19Airy
