/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scattering in a nearest-neighbor lattice with an inertia step

The space and time second differences satisfy
`m_j (u_{t+1,j} + u_{t-1,j} - 2u_{t,j}) = u_{t,j+1} + u_{t,j-1} - 2u_{t,j}`.
The spatial bonds are uniform, and the inertia changes between sites 0 and 1.
Positive sine and cosine of each spatial half-wavenumber and temporal half-frequency
specify the propagating modes.
The equations at sites 0 and 1 determine the reflected and transmitted
amplitudes. Removing the phase from the choice of reference site gives a real
coefficient with an explicit finite-wavelength error bound. This is a separate
scalar lattice model with a declared inertia profile.
-/

namespace LeanPool.BounceInterface

public section

/-- Sine and cosine of the half-angle of a propagating lattice mode. -/
structure LatticeMode where
  /-- Cosine of half the mode's wavenumber. -/
  cosine : ℝ
  /-- Sine of half the mode's wavenumber. -/
  sine : ℝ
  cosinePositive : 0 < cosine
  sinePositive : 0 < sine
  unit : cosine ^ 2 + sine ^ 2 = 1

namespace LatticeMode

/-- Unit complex factor for half of one lattice shift. -/
@[expose] def halfFactor (mode : LatticeMode) : ℂ := ⟨mode.cosine, mode.sine⟩

/-- Unit complex factor for one lattice shift. -/
@[expose] def factor (mode : LatticeMode) : ℂ := mode.halfFactor ^ 2

private def inverseHalf (mode : LatticeMode) : ℂ := ⟨mode.cosine, -mode.sine⟩

private theorem half_mul_inverse (mode : LatticeMode) :
    mode.halfFactor * mode.inverseHalf = 1 := by
  apply Complex.ext
  · simp only [halfFactor, inverseHalf, Complex.mul_re, Complex.one_re]
    nlinarith only [mode.unit]
  · simp only [halfFactor, inverseHalf, Complex.mul_im, Complex.one_im]
    ring

theorem half_ne_zero (mode : LatticeMode) : mode.halfFactor ≠ 0 := by
  intro zero
  have := mode.half_mul_inverse
  rw [zero, zero_mul] at this
  exact zero_ne_one this

theorem factor_ne_zero (mode : LatticeMode) : mode.factor ≠ 0 :=
  pow_ne_zero _ mode.half_ne_zero

private theorem factor_inv (mode : LatticeMode) : mode.factor⁻¹ = mode.inverseHalf ^ 2 := by
  apply inv_eq_of_mul_eq_one_left
  calc
    _ = (mode.halfFactor * mode.inverseHalf) ^ 2 := by unfold factor; ring
    _ = 1 := by rw [mode.half_mul_inverse]; simp

/-- The one-step bulk dispersion expressed in half-angle variables. -/
theorem factor_add_inv (mode : LatticeMode) :
    mode.factor + mode.factor⁻¹ = 2 - 4 * (mode.sine : ℂ)^2 := by
  rw [factor_inv, factor]
  apply Complex.ext
  · simp [halfFactor, inverseHalf, pow_two, Complex.mul_re, Complex.mul_im]
    nlinarith only [mode.unit]
  · simp [halfFactor, inverseHalf, pow_two, Complex.mul_re, Complex.mul_im]
    ring

end LatticeMode

/-- Spatial mode on each side of the interface between sites 0 and 1. -/
@[expose] def latticeStepMode (left right : LatticeMode) (site : ℤ) : LatticeMode :=
  if site ≤ 0 then left else right

/-- Positive inertia chosen from the spatial and temporal bulk dispersions. -/
@[expose] noncomputable def stepInertia (temporal left right : LatticeMode) (site : ℤ) : ℝ :=
  (latticeStepMode left right site).sine ^ 2 / temporal.sine ^ 2

theorem step_inertia_pos (temporal left right : LatticeMode) (site : ℤ) :
    0 < stepInertia temporal left right site :=
  div_pos (pow_pos (latticeStepMode left right site).sinePositive _)
    (pow_pos temporal.sinePositive _)

/-- Unit incident wave, reflected wave on the left, and outgoing transmitted wave on the right. -/
@[expose] noncomputable def stepTravelingField (left right : LatticeMode) (r t : ℂ)
    (site : ℤ) : ℂ :=
  if site ≤ 0 then left.factor ^ site + r * (left.factor⁻¹) ^ site
  else t * right.factor ^ site

/-- Multiply a spatial profile by the negative-exponent harmonic time factor. -/
@[expose] noncomputable def harmonicField (temporal : LatticeMode) (profile : ℤ → ℂ)
    (time site : ℤ) : ℂ :=
  (temporal.factor⁻¹) ^ time * profile site

/-- Centered time and space second differences with uniform nearest-neighbor springs. -/
def SolvesStepEvolution (inertia : ℤ → ℝ) (field : ℤ → ℤ → ℂ) : Prop :=
  ∀ time site, (inertia site : ℂ) *
      (field (time + 1) site + field (time - 1) site - 2 * field time site) =
    field time (site + 1) + field time (site - 1) - 2 * field time site

private def SolvesSpatialStep (left right : LatticeMode) (profile : ℤ → ℂ) : Prop :=
  ∀ site, profile (site + 1) + profile (site - 1) =
    ((latticeStepMode left right site).factor + (latticeStepMode left right site).factor⁻¹) *
      profile site

private theorem power_recurrence {factor : ℂ} (nonzero : factor ≠ 0) (n : ℤ) :
    factor ^ (n + 1) + factor ^ (n - 1) = (factor + factor⁻¹) * factor ^ n := by
  rw [sub_eq_add_neg]
  simp only [zpow_add₀ nonzero, zpow_one, zpow_neg]
  ring

private theorem inertia_dispersion (temporal left right : LatticeMode) (site : ℤ) :
    (stepInertia temporal left right site : ℂ) * (temporal.factor + temporal.factor⁻¹ - 2) =
      (latticeStepMode left right site).factor + (latticeStepMode left right site).factor⁻¹ - 2 :=
  by
    unfold stepInertia
    push_cast
    rw [temporal.factor_add_inv, (latticeStepMode left right site).factor_add_inv]
    have nonzero : (temporal.sine : ℂ) ≠ 0 := by exact_mod_cast temporal.sinePositive.ne'
    field_simp [nonzero]
    ring

private theorem harmonic_evolution_iff (temporal left right : LatticeMode) (profile : ℤ → ℂ) :
    SolvesStepEvolution (stepInertia temporal left right) (harmonicField temporal profile) ↔
      SolvesSpatialStep left right profile := by
  have rearrange (time site : ℤ) :
      (stepInertia temporal left right site : ℂ) *
          (harmonicField temporal profile (time + 1) site +
            harmonicField temporal profile (time - 1) site -
            2 * harmonicField temporal profile time site) =
        (temporal.factor⁻¹) ^ time *
          (((latticeStepMode left right site).factor +
            (latticeStepMode left right site).factor⁻¹ - 2) * profile site) := by
    unfold harmonicField
    calc
      _ = (temporal.factor⁻¹) ^ time *
          (((stepInertia temporal left right site : ℂ) *
            (temporal.factor + temporal.factor⁻¹ - 2)) * profile site) := by
        rw [show time - 1 = time + (-1) by omega]
        simp only [zpow_add₀ (inv_ne_zero temporal.factor_ne_zero), zpow_one, zpow_neg, inv_inv]
        ring
      _ = _ := by rw [inertia_dispersion]
  constructor
  · intro evolves site
    have atZero := evolves 0 site
    rw [rearrange] at atZero
    simp only [harmonicField, zpow_zero, one_mul] at atZero
    linear_combination -atZero
  · intro spatial time site
    rw [rearrange]
    unfold harmonicField
    linear_combination -((temporal.factor⁻¹) ^ time) * spatial site

private theorem transmission_rearrange {right : LatticeMode} (t : ℂ) :
    (right.factor + right.factor⁻¹) * (t * right.factor) = t * right.factor ^ 2 + t := by
  calc
    _ = t * right.factor ^ 2 + t * (right.factor⁻¹ * right.factor) := by ring
    _ = _ := by rw [inv_mul_cancel₀ right.factor_ne_zero, mul_one]

private theorem spatial_equations_iff (left right : LatticeMode) (r t : ℂ) :
    SolvesSpatialStep left right (stepTravelingField left right r t) ↔
      1 + r = t ∧ right.factor * t = left.factor + r * left.factor⁻¹ := by
  constructor
  · intro solves
    have atOne := solves 1
    norm_num [stepTravelingField, latticeStepMode, zpow_ofNat] at atOne
    rw [transmission_rearrange] at atOne
    have pressure : 1 + r = t := by linear_combination atOne
    have atZero := solves 0
    norm_num [stepTravelingField, latticeStepMode, zpow_neg] at atZero
    exact ⟨pressure, by linear_combination atZero⟩
  · rintro ⟨pressure, current⟩ site
    by_cases zero : site = 0
    · subst site
      norm_num [stepTravelingField, latticeStepMode, zpow_neg]
      linear_combination current
    by_cases one : site = 1
    · subst site
      norm_num [stepTravelingField, latticeStepMode, zpow_ofNat]
      rw [transmission_rearrange, pressure]
    by_cases leftSide : site ≤ 0
    · have next : site + 1 ≤ 0 := by omega
      have previous : site - 1 ≤ 0 := by omega
      simp only [stepTravelingField, latticeStepMode, ite_eq_left leftSide, ite_eq_left next,
        ite_eq_left previous]
      have incident := power_recurrence left.factor_ne_zero site
      have reflected := power_recurrence (inv_ne_zero left.factor_ne_zero) site
      rw [inv_inv] at reflected
      linear_combination incident + r * reflected
    · have next : ¬ site + 1 ≤ 0 := by omega
      have previous : ¬ site - 1 ≤ 0 := by omega
      simp only [stepTravelingField, latticeStepMode, ite_eq_right leftSide, ite_eq_right next,
        ite_eq_right previous]
      linear_combination t * power_recurrence right.factor_ne_zero site

private theorem denominator_factor (left right : LatticeMode) :
    right.factor - left.factor⁻¹ =
      (left.inverseHalf * right.halfFactor) *
        (2 * Complex.I *
          ((left.sine * right.cosine + left.cosine * right.sine : ℝ) : ℂ)) := by
  rw [left.factor_inv]
  unfold LatticeMode.factor
  have difference : left.halfFactor * right.halfFactor - left.inverseHalf * right.inverseHalf =
      2 * Complex.I *
        ((left.sine * right.cosine + left.cosine * right.sine : ℝ) : ℂ) := by
    apply Complex.ext
    · simp [LatticeMode.halfFactor, LatticeMode.inverseHalf, Complex.mul_re, Complex.mul_im]
    · simp [LatticeMode.halfFactor, LatticeMode.inverseHalf, Complex.mul_re, Complex.mul_im]
      ring
  rw [← difference]
  linear_combination
    -(right.halfFactor ^ 2) * (left.half_mul_inverse) +
      (left.inverseHalf ^ 2) * (right.half_mul_inverse)

private theorem numerator_factor (left right : LatticeMode) :
    left.factor - right.factor =
      (left.halfFactor * right.halfFactor) *
        (2 * Complex.I *
          ((left.sine * right.cosine - left.cosine * right.sine : ℝ) : ℂ)) := by
  unfold LatticeMode.factor
  have difference : left.halfFactor * right.inverseHalf - left.inverseHalf * right.halfFactor =
      2 * Complex.I *
        ((left.sine * right.cosine - left.cosine * right.sine : ℝ) : ℂ) := by
    apply Complex.ext
    · simp [LatticeMode.halfFactor, LatticeMode.inverseHalf, Complex.mul_re, Complex.mul_im]
    · simp [LatticeMode.halfFactor, LatticeMode.inverseHalf, Complex.mul_re, Complex.mul_im]
      ring
  rw [← difference]
  linear_combination
    -(left.halfFactor ^ 2) * (right.half_mul_inverse) +
      (right.halfFactor ^ 2) * (left.half_mul_inverse)

private theorem step_denominator_ne_zero (left right : LatticeMode) :
    right.factor - left.factor⁻¹ ≠ 0 := by
  rw [denominator_factor]
  have inverseNonzero : left.inverseHalf ≠ 0 := by
    intro zero
    have := left.half_mul_inverse
    rw [zero, mul_zero] at this
    exact zero_ne_one this
  have positive : 0 < left.sine * right.cosine + left.cosine * right.sine :=
    add_pos (mul_pos left.sinePositive right.cosinePositive)
      (mul_pos left.cosinePositive right.sinePositive)
  exact mul_ne_zero (mul_ne_zero inverseNonzero right.half_ne_zero)
    (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
      (by exact_mod_cast positive.ne'))

/-- Reflected amplitude at the reference lattice site. -/
@[expose] noncomputable def latticeReflection (left right : LatticeMode) : ℂ :=
  (left.factor - right.factor) / (right.factor - left.factor⁻¹)

/-- Transmitted amplitude at the reference lattice site. -/
@[expose] noncomputable def latticeTransmission (left right : LatticeMode) : ℂ :=
  1 + latticeReflection left right

/-- The harmonic step solution exists and its reflected and transmitted amplitudes are unique. -/
theorem lattice_step_scattering (temporal left right : LatticeMode) (r t : ℂ) :
    SolvesStepEvolution (stepInertia temporal left right)
      (harmonicField temporal (stepTravelingField left right r t)) ↔
      r = latticeReflection left right ∧ t = latticeTransmission left right := by
  rw [harmonic_evolution_iff, spatial_equations_iff]
  have nonzero := step_denominator_ne_zero left right
  constructor
  · rintro ⟨pressure, current⟩
    rw [← pressure] at current
    have reflect : r = latticeReflection left right := by
      apply (eq_div_iff nonzero).2
      linear_combination current
    exact ⟨reflect, by rw [← pressure, reflect]; rfl⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨rfl, ?_⟩
    have solved := (div_mul_cancel₀ (left.factor - right.factor) nonzero)
    change latticeReflection left right * (right.factor - left.factor⁻¹) =
      left.factor - right.factor at solved
    unfold latticeTransmission
    linear_combination solved

/-- Real reflection coefficient referenced to the midpoint of the step bond. -/
@[expose] noncomputable def latticeCenteredReflection (left right : LatticeMode) : ℝ :=
  (left.sine * right.cosine - left.cosine * right.sine) /
    (left.sine * right.cosine + left.cosine * right.sine)

/-- The site-referenced amplitude is the midpoint coefficient times the reference phase. -/
theorem lattice_reflection_eq_phase_mul (left right : LatticeMode) :
    latticeReflection left right = left.factor * (latticeCenteredReflection left right : ℂ) := by
  have positive : 0 < left.sine * right.cosine + left.cosine * right.sine :=
    add_pos (mul_pos left.sinePositive right.cosinePositive)
      (mul_pos left.cosinePositive right.sinePositive)
  have nonzero : ((left.sine * right.cosine + left.cosine * right.sine : ℝ) : ℂ) ≠ 0 :=
    by exact_mod_cast positive.ne'
  unfold latticeReflection
  apply (div_eq_iff (step_denominator_ne_zero left right)).2
  rw [numerator_factor, denominator_factor]
  unfold latticeCenteredReflection
  rw [Complex.ofReal_div]
  let numerator : ℂ := ((left.sine * right.cosine - left.cosine * right.sine : ℝ) : ℂ)
  let denominator : ℂ := ((left.sine * right.cosine + left.cosine * right.sine : ℝ) : ℂ)
  change left.halfFactor * right.halfFactor * (2 * Complex.I * numerator) =
    left.factor * (numerator / denominator) *
      ((left.inverseHalf * right.halfFactor) * (2 * Complex.I * denominator))
  calc
    _ = left.factor * (left.inverseHalf * right.halfFactor) * (2 * Complex.I * numerator) := by
      unfold LatticeMode.factor
      linear_combination
        -(left.halfFactor * right.halfFactor * (2 * Complex.I) * numerator) *
          (left.half_mul_inverse)
    _ = (left.factor * (left.inverseHalf * right.halfFactor) * (2 * Complex.I * numerator)) *
        (denominator⁻¹ * denominator) := by
      rw [inv_mul_cancel₀ (show denominator ≠ 0 from nonzero), mul_one]
    _ = _ := by rw [div_eq_mul_inv]; ring

/-- The long-wave coefficient obtained when both half-angle cosines are one. -/
@[expose] noncomputable def latticeLongWaveReflection (left right : LatticeMode) : ℝ :=
  (left.sine - right.sine) / (left.sine + right.sine)

/-- With both half-angle cosines at least one half, the midpoint reflection
differs from its long-wave value by at most the difference of squared half-angle sines. -/
theorem lattice_reflection_finite_wavelength (left right : LatticeMode)
    (leftCutoff : 1 / 2 ≤ left.cosine) (rightCutoff : 1 / 2 ≤ right.cosine) :
    |latticeCenteredReflection left right - latticeLongWaveReflection left right| ≤
      |left.sine ^ 2 - right.sine ^ 2| := by
  let s := left.sine
  let t := right.sine
  let c := left.cosine
  let d := right.cosine
  have sPos : 0 < s := left.sinePositive
  have tPos : 0 < t := right.sinePositive
  have sumPos : 0 < s + t := add_pos sPos tPos
  have weightedPos : 0 < s * d + c * t :=
    add_pos (mul_pos sPos right.cosinePositive) (mul_pos left.cosinePositive tPos)
  have denominatorPos := mul_pos weightedPos sumPos
  have diff :
      latticeCenteredReflection left right - latticeLongWaveReflection left right =
        (2 * s * t * (d - c)) / ((s * d + c * t) * (s + t)) := by
    change (s * d - c * t) / (s * d + c * t) - (s - t) / (s + t) = _
    field_simp [weightedPos.ne', sumPos.ne']
    ring
  have first := mul_le_mul_of_nonneg_left rightCutoff sPos.le
  have second := mul_le_mul_of_nonneg_right leftCutoff tPos.le
  have weightedLower : (s + t) / 2 ≤ s * d + c * t := by
    change 1 / 2 ≤ c at leftCutoff
    change 1 / 2 ≤ d at rightCutoff
    nlinarith only [first, second]
  have prefactor : 2 * s * t ≤ (s * d + c * t) * (s + t) := by
    have weightedProduct := mul_le_mul_of_nonneg_right weightedLower sumPos.le
    nlinarith only [weightedProduct, sq_nonneg (s - t)]
  have cdLower : 1 ≤ c + d := by linarith [leftCutoff, rightCutoff]
  have squareDiff : (d - c) * (c + d) = s ^ 2 - t ^ 2 := by
    have leftUnit : c ^ 2 + s ^ 2 = 1 := left.unit
    have rightUnit : d ^ 2 + t ^ 2 = 1 := right.unit
    nlinarith only [leftUnit, rightUnit]
  calc
    _ = (2 * s * t * |d - c|) / ((s * d + c * t) * (s + t)) := by
      rw [diff, abs_div, abs_mul, abs_of_pos denominatorPos,
        abs_of_nonneg (by positivity : 0 ≤ 2 * s * t)]
    _ ≤ |d - c| := (div_le_iff₀ denominatorPos).2 (by
      simpa only [mul_comm |d - c|] using mul_le_mul_of_nonneg_right prefactor (abs_nonneg (d - c)))
    _ ≤ |d - c| * (c + d) := le_mul_of_one_le_right (abs_nonneg _) cdLower
    _ = |s ^ 2 - t ^ 2| := by
      rw [← abs_of_nonneg (show 0 ≤ c + d by linarith), ← abs_mul, squareDiff]

end

end LeanPool.BounceInterface
