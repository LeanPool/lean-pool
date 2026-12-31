/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19QuantumRecurrence.Revival
public import LeanPool.C19Ehrenfest.Readouts

/-! # The actual centered phase and its derivative on an infinite-lattice fiber -/

@[expose] public section

open Complex ComplexConjugate C19SpeedLimit Ehrenfest

namespace C19Recurrence

noncomputable section

/-- The two transverse Brillouin coordinates held fixed on a phase slice. -/
abbrev Slice := Fin 2 → UnitAddCircle

/-- Vary the first Brillouin coordinate and keep the other two fixed. -/
def fiber (x : UnitAddCircle) (y : Slice) : Torus := Fin.cons x y

/-- The real part of the fundamental unit-circle character. -/
def qcos (x : UnitAddCircle) : ℝ := (AddCircle.fourier 1 x).re
/-- The imaginary part of the fundamental unit-circle character. -/
def qsin (x : UnitAddCircle) : ℝ := (AddCircle.fourier 1 x).im

theorem qcos_lift (t : ℝ) : qcos t = Real.cos (2 * Real.pi * t) := by
  have he : AddCircle.fourier 1 (t : UnitAddCircle) =
      Complex.exp (↑(2 * Real.pi * t) * I) := by
    rw [AddCircle.fourier_coe_apply]
    push_cast
    congr 1
    ring
  rw [qcos, he, Complex.exp_ofReal_mul_I_re]

private theorem qsin_lift (t : ℝ) : qsin t = Real.sin (2 * Real.pi * t) := by
  have he : AddCircle.fourier 1 (t : UnitAddCircle) =
      Complex.exp (↑(2 * Real.pi * t) * I) := by
    rw [AddCircle.fourier_coe_apply]
    push_cast
    congr 1
    ring
  rw [qsin, he, Complex.exp_ofReal_mul_I_im]

private theorem continuous_qcos : Continuous qcos :=
  Complex.continuous_re.comp (AddCircle.fourier 1).continuous

private theorem continuous_qsin : Continuous qsin :=
  Complex.continuous_im.comp (AddCircle.fourier 1).continuous

/-- Coefficient of the first-axis cosine in the C19 stencil symbol. -/
def sliceCoefficient (y : Slice) : ℝ := 1 + qcos (y 0) + qcos (y 1)

private theorem energy_fiber (t : ℝ) (y : Slice) :
    energySq (fiber t y) = 409 - 8 *
      (Real.cos (2 * Real.pi * t) * sliceCoefficient y +
        (qcos (y 0) + qcos (y 1) + qcos (y 0) * qcos (y 1))) := by
  have lifts (j : Fin 2) : ∃ u : ℝ, (u : UnitAddCircle) = y j := Quotient.exists_rep (y j)
  choose u hu using lifts
  have ht : toTorus (Fin.cons t u) = fiber t y := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · exact hu j
  rw [← ht, energySq, spatial_on_lift, c19_symbol_cos]
  change (LeanEinstein.V37Substrate.chi0 : ℝ)^2 +
    (48 - 8 * (Real.cos (2 * Real.pi * t) + Real.cos (2 * Real.pi * u 0) +
      Real.cos (2 * Real.pi * u 1) + Real.cos (2 * Real.pi * t) * Real.cos (2 * Real.pi * u 0) +
      Real.cos (2 * Real.pi * t) * Real.cos (2 * Real.pi * u 1) +
      Real.cos (2 * Real.pi * u 0) * Real.cos (2 * Real.pi * u 1))) = _
  unfold sliceCoefficient
  rw [← hu 0, ← hu 1]
  simp only [qcos_lift, LeanEinstein.V37Substrate.chi0]
  ring

/-- The real part of the unit root of the native centered recurrence. -/
def arccosArgument (h : ℝ) (x : Torus) : ℝ := 1 - h ^ 2 * energySq x / 2

private theorem arccosArgument_bounds {h : ℝ} (hs : StableStep h) (x : Torus) :
    -1 < arccosArgument h x ∧ arccosArgument h x < 1 := by
  have hp : 0 < h ^ 2 * energySq x := mul_pos (pow_pos hs.1 _) (energySq_pos x)
  unfold arccosArgument
  constructor <;> linarith [hs.2 x]

theorem radicand_pos {h : ℝ} (hs : StableStep h) (x : Torus) :
    0 < 1 - arccosArgument h x ^ 2 := by
  have hx := arccosArgument_bounds hs x
  nlinarith [mul_pos (show 0 < 1 - arccosArgument h x by linarith [hx.2])
    (show 0 < 1 + arccosArgument h x by linarith [hx.1])]

/-- The phase of the stable centered update, with the sign left to the
Ehrenfest Fourier convention in `timeRoot`. -/
def angle (h : ℝ) (x : Torus) : ℝ := Real.arccos (arccosArgument h x)

theorem continuous_argument (h : ℝ) : Continuous (arccosArgument h) := by
  unfold arccosArgument
  exact continuous_const.sub ((continuous_const.mul continuous_energySq).div_const 2)

/-- Exact first-axis phase slope in turns. -/
def phaseSlope (h : ℝ) (x : Torus) : ℝ :=
  (h ^ 2 * 8 * Real.pi * qsin (x 0) * (1 + qcos (x 1) + qcos (x 2))) /
    Real.sqrt (1 - arccosArgument h x ^ 2)

theorem continuous_phaseSlope {h : ℝ} (hs : StableStep h) : Continuous (phaseSlope h) := by
  have coord (i : Fin 3) : Continuous (fun x : Torus => x i) := continuous_apply i
  have s0 : Continuous (fun x : Torus => qsin (x 0)) := continuous_qsin.comp (coord 0)
  have c1 : Continuous (fun x : Torus => qcos (x 1)) := continuous_qcos.comp (coord 1)
  have c2 : Continuous (fun x : Torus => qcos (x 2)) := continuous_qcos.comp (coord 2)
  have numerator : Continuous (fun x : Torus =>
      (h ^ 2 * 8 * Real.pi) * qsin (x 0) * (1 + qcos (x 1) + qcos (x 2))) :=
    (continuous_const.mul s0).mul ((continuous_const.add c1).add c2)
  have denominator : Continuous (fun x : Torus => Real.sqrt (1 - arccosArgument h x ^ 2)) :=
    (continuous_const.sub ((continuous_argument h).pow 2)).sqrt
  exact numerator.div denominator (fun x => ne_of_gt (Real.sqrt_pos.2 (radicand_pos hs x)))

theorem phaseSlope_fiber (h t : ℝ) (y : Slice) :
    phaseSlope h (fiber t y) =
      (h ^ 2 * 8 * Real.pi * Real.sin (2 * Real.pi * t) * sliceCoefficient y) /
        Real.sqrt (1 - arccosArgument h (fiber t y) ^ 2) := by
  unfold phaseSlope
  have h0 : fiber (t : UnitAddCircle) y 0 = (t : UnitAddCircle) := rfl
  have h1 : fiber (t : UnitAddCircle) y 1 = y 0 := rfl
  have h2 : fiber (t : UnitAddCircle) y 2 = y 1 := rfl
  simp only [h0, h1, h2, qsin_lift, sliceCoefficient]

private theorem energy_fiber_derivative (y : Slice) (t : ℝ) :
    HasDerivAt (fun t : ℝ => energySq (fiber (t : UnitAddCircle) y))
      (16 * Real.pi * Real.sin (2 * Real.pi * t) * sliceCoefficient y) t := by
  let p := sliceCoefficient y
  let c := qcos (y 0) + qcos (y 1) + qcos (y 0) * qcos (y 1)
  have dcos : HasDerivAt (fun s : ℝ => Real.cos (2 * Real.pi * s))
      (-Real.sin (2 * Real.pi * t) * (2 * Real.pi)) t := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul (2 * Real.pi)).cos
  have hd := (((dcos.mul_const p).add_const c).const_mul 8).const_sub 409
  have he : (fun s : ℝ => 409 - 8 * (Real.cos (2 * Real.pi * s) * p + c)) =
      (fun s : ℝ => energySq (fiber (s : UnitAddCircle) y)) :=
    funext fun s => (energy_fiber s y).symm
  have hv : -(8 * (-Real.sin (2 * Real.pi * t) * (2 * Real.pi) * p)) =
      16 * Real.pi * Real.sin (2 * Real.pi * t) * p := by ring
  rw [← he]
  exact hd.congr_deriv hv

private theorem argument_fiber_derivative (h : ℝ) (y : Slice) (t : ℝ) :
    HasDerivAt (fun s : ℝ => arccosArgument h (fiber (s : UnitAddCircle) y))
      (-(h ^ 2 * (16 * Real.pi * Real.sin (2 * Real.pi * t) * sliceCoefficient y) / 2)) t :=
  (((energy_fiber_derivative y t).const_mul (h ^ 2)).div_const 2).const_sub 1

private theorem angle_fiber_coefficient (h : ℝ) (y : Slice) (t : ℝ) :
    phaseSlope h (fiber (t : UnitAddCircle) y) =
      -(1 / Real.sqrt (1 - arccosArgument h (fiber (t : UnitAddCircle) y) ^ 2)) *
        -(h ^ 2 * (16 * Real.pi * Real.sin (2 * Real.pi * t) * sliceCoefficient y) / 2) := by
  rw [phaseSlope_fiber]
  ring

/-- The derivative is computed from the existing C19 normal-mode phase. -/
theorem angle_fiber_derivative {h : ℝ} (hs : StableStep h) (y : Slice) (t : ℝ) :
    HasDerivAt (fun s : ℝ => angle h (fiber (s : UnitAddCircle) y))
      (phaseSlope h (fiber (t : UnitAddCircle) y)) t := by
  let g (s : ℝ) := arccosArgument h (fiber (s : UnitAddCircle) y)
  have hx : -1 < g t ∧ g t < 1 := arccosArgument_bounds hs _
  have hd := argument_fiber_derivative h y t
  have hc := (Real.hasDerivAt_arccos (ne_of_gt hx.1) (ne_of_lt hx.2)).comp t hd
  exact hc.congr_deriv (angle_fiber_coefficient h y t).symm

/-- Ehrenfest's signed unit root is the exponential of the same angle. -/
theorem timeRoot_eq_angle {h : ℝ} (hs : StableStep h) (x : Torus) :
    timeRoot h (energySq x) = Complex.exp (-((angle h x : ℂ) * I)) := by
  change conj (C19Core.CoarseGraining.harmonicPhaseStep h (energySq x)) = _
  rw [core_root_eq_exp hs.1.le (energySq_pos x).le (hs.2 x).le, ← exp_conj]
  simp [angle, arccosArgument, tickAngle]

end
end C19Recurrence
