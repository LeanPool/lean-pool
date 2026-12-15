/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanDiracDerivation at commit 4235b8fa94d3e362d08a57a2dd18d89496fd3a2f.
The upstream source is licensed under the MIT License and is used here under
the permission granted by that license.
-/

module

public import LeanPool.LatticeDiracDerivation.GeneratedLorentzTransformations

/-!
# finite boost covariance and compositional solution transport

This is algebraic transport in momentum space, not packet transport. The
finite spinor boost is the exponential of the cube-derived free-fermion generator.
Its momentum action is written with the same half-rapidity coefficients, so
no external Lorentz matrix is inserted.
-/

@[expose] public section


namespace LeanDirac

noncomputable section

/-- The standard-coordinate energy action fixed by covariance with the
cube-generator orientation: axis 0 is +z, axis 1 is -y, and axis 2 is -x. -/
def covariantObservableFiniteBoostEnergy
    (axis : Fin 3) (rapidity energy px py pz : ℝ) : ℝ :=
  let c := Real.cosh (rapidity / 2)
  let s := Real.sinh (rapidity / 2)
  let cosine := c ^ 2 + s ^ 2
  let sine := 2 * c * s
  match axis with
  | 0 => cosine * energy + sine * pz
  | 1 => cosine * energy - sine * py
  | _ => cosine * energy - sine * px

/-- Spatial momentum after the inherited finite boost along a cubical axis. -/
def covariantObservableFiniteBoostMomentum
    (axis : Fin 3) (rapidity energy px py pz : ℝ) : Fin 3 → ℝ :=
  let c := Real.cosh (rapidity / 2)
  let s := Real.sinh (rapidity / 2)
  let cosine := c ^ 2 + s ^ 2
  let sine := 2 * c * s
  match axis with
  | 0 => ![px, py, cosine * pz + sine * energy]
  | 1 => ![px, cosine * py - sine * energy, pz]
  | _ => ![cosine * px - sine * energy, py, pz]

/-- Spatial momentum after the inherited finite rotation about a cubical axis. -/
def covariantObservableFiniteRotationMomentum
    (axis : Fin 3) (angle px py pz : ℝ) : Fin 3 → ℝ :=
  let c := Real.cos (nativeCubicalSpinScale * angle)
  let s := Real.sin (nativeCubicalSpinScale * angle)
  let cosine := c ^ 2 - s ^ 2
  let sine := 2 * c * s
  match axis with
  | 0 => ![cosine * px + sine * py, -sine * px + cosine * py, pz]
  | 1 => ![cosine * px + sine * pz, py, -sine * px + cosine * pz]
  | _ => ![px, cosine * py - sine * pz, sine * py + cosine * pz]

theorem covariant_observable_finite_boost_mass_shell
    (axis : Fin 3) (rapidity energy px py pz : ℝ) :
    covariantObservableFiniteBoostEnergy axis rapidity energy px py pz ^ 2 -
        (covariantObservableFiniteBoostMomentum axis rapidity energy px py pz 0) ^ 2 -
        (covariantObservableFiniteBoostMomentum axis rapidity energy px py pz 1) ^ 2 -
        (covariantObservableFiniteBoostMomentum axis rapidity energy px py pz 2) ^ 2 =
      energy ^ 2 - px ^ 2 - py ^ 2 - pz ^ 2 := by
  have hunit := Real.cosh_sq_sub_sinh_sq (rapidity / 2)
  have hboost (e p : ℝ) :
      ((Real.cosh (rapidity / 2) ^ 2 + Real.sinh (rapidity / 2) ^ 2) * e +
          2 * Real.cosh (rapidity / 2) * Real.sinh (rapidity / 2) * p) ^ 2 -
        ((Real.cosh (rapidity / 2) ^ 2 + Real.sinh (rapidity / 2) ^ 2) * p +
          2 * Real.cosh (rapidity / 2) * Real.sinh (rapidity / 2) * e) ^ 2 =
        e ^ 2 - p ^ 2 := by
    calc
      _ = (Real.cosh (rapidity / 2) ^ 2 - Real.sinh (rapidity / 2) ^ 2) ^ 2 *
          (e ^ 2 - p ^ 2) := by ring
      _ = e ^ 2 - p ^ 2 := by rw [hunit]; ring
  fin_cases axis
  · simp [covariantObservableFiniteBoostEnergy, covariantObservableFiniteBoostMomentum]
    nlinarith [hboost energy pz]
  · simp [covariantObservableFiniteBoostEnergy, covariantObservableFiniteBoostMomentum]
    nlinarith [hboost energy (-py)]
  · simp [covariantObservableFiniteBoostEnergy, covariantObservableFiniteBoostMomentum]
    nlinarith [hboost energy (-px)]

theorem covariant_observable_finite_rotation_momentum_norm
    (axis : Fin 3) (angle px py pz : ℝ) :
    (covariantObservableFiniteRotationMomentum axis angle px py pz 0) ^ 2 +
        (covariantObservableFiniteRotationMomentum axis angle px py pz 1) ^ 2 +
        (covariantObservableFiniteRotationMomentum axis angle px py pz 2) ^ 2 =
      px ^ 2 + py ^ 2 + pz ^ 2 := by
  have hunit := Real.cos_sq_add_sin_sq ((1 / 2 : ℝ) * angle)
  have hrotation (first second : ℝ) :
      ((Real.cos ((1 / 2 : ℝ) * angle) ^ 2 -
          Real.sin ((1 / 2 : ℝ) * angle) ^ 2) * first -
          2 * Real.cos ((1 / 2 : ℝ) * angle) *
            Real.sin ((1 / 2 : ℝ) * angle) * second) ^ 2 +
        (2 * Real.cos ((1 / 2 : ℝ) * angle) *
            Real.sin ((1 / 2 : ℝ) * angle) * first +
          (Real.cos ((1 / 2 : ℝ) * angle) ^ 2 -
            Real.sin ((1 / 2 : ℝ) * angle) ^ 2) * second) ^ 2 =
        first ^ 2 + second ^ 2 := by
    calc
      _ = (Real.cos ((1 / 2 : ℝ) * angle) ^ 2 +
          Real.sin ((1 / 2 : ℝ) * angle) ^ 2) ^ 2 *
          (first ^ 2 + second ^ 2) := by ring
      _ = first ^ 2 + second ^ 2 := by rw [hunit]; ring
  fin_cases axis
  · simp [covariantObservableFiniteRotationMomentum, native_cubical_spin_scale_eq_half]
    nlinarith [hrotation px py]
  · simp [covariantObservableFiniteRotationMomentum, native_cubical_spin_scale_eq_half]
    nlinarith [hrotation px pz]
  · simp [covariantObservableFiniteRotationMomentum, native_cubical_spin_scale_eq_half]
    nlinarith [hrotation py pz]

theorem covariant_observable_finite_boost_covariant
    (axis : Fin 3) (rapidity mass energy px py pz : ℝ)
    (z : CubicalCell4) :
    covariantSpinorDiracResidual mass
        (covariantObservableFiniteBoostEnergy axis rapidity energy px py pz)
        (covariantObservableFiniteBoostMomentum axis rapidity energy px py pz 0)
        (covariantObservableFiniteBoostMomentum axis rapidity energy px py pz 1)
        (covariantObservableFiniteBoostMomentum axis rapidity energy px py pz 2)
        (standardCubicalFiniteBoost axis rapidity z) =
      standardCubicalFiniteBoost axis rapidity
        (covariantSpinorDiracResidual mass energy px py pz z) := by
  have hunitC := Complex.cosh_sq_sub_sinh_sq ((rapidity : ℂ) / 2)
  have hc3 : Complex.cosh ((rapidity : ℂ) / 2) ^ 3 =
      Complex.cosh ((rapidity : ℂ) / 2) +
        Complex.cosh ((rapidity : ℂ) / 2) *
          Complex.sinh ((rapidity : ℂ) / 2) ^ 2 := by
    calc
      _ = Complex.cosh ((rapidity : ℂ) / 2) *
          Complex.cosh ((rapidity : ℂ) / 2) ^ 2 := by ring
      _ = _ := by
        rw [show Complex.cosh ((rapidity : ℂ) / 2) ^ 2 =
          1 + Complex.sinh ((rapidity : ℂ) / 2) ^ 2 by
            linear_combination hunitC]
        ring
  have hcs : Complex.cosh ((rapidity : ℂ) / 2) ^ 2 *
      Complex.sinh ((rapidity : ℂ) / 2) =
      Complex.sinh ((rapidity : ℂ) / 2) +
        Complex.sinh ((rapidity : ℂ) / 2) ^ 3 := by
    rw [show Complex.cosh ((rapidity : ℂ) / 2) ^ 2 =
      1 + Complex.sinh ((rapidity : ℂ) / 2) ^ 2 by
        linear_combination hunitC]
    ring
  ring_nf at hc3 hcs
  funext component
  fin_cases axis <;> fin_cases component <;>
    simp [covariantSpinorDiracResidual, covariantSpinorMomentumSlash,
      covariantSpinorCovariantMomentum, covariantSpinorGamma,
      covariantObservableFiniteBoostEnergy,
      covariantObservableFiniteBoostMomentum,
      standardCubicalFiniteBoost,
      cubicalGammaTime, cubicalGammaSpace, cubicalAlpha,
      cubicalStandardBeta, standardCubicalGamma,
      cubicalStandardAlphaX, cubicalStandardAlphaY,
      cubicalStandardAlphaZ, Fin.sum_univ_four] <;>
    ring_nf
  all_goals simp only [hc3, hcs, Complex.I_sq]
  all_goals ring

theorem covariant_observable_finite_rotation_covariant
    (axis : Fin 3) (angle mass energy px py pz : ℝ)
    (z : CubicalCell4) :
    covariantSpinorDiracResidual mass energy
        (covariantObservableFiniteRotationMomentum axis angle px py pz 0)
        (covariantObservableFiniteRotationMomentum axis angle px py pz 1)
        (covariantObservableFiniteRotationMomentum axis angle px py pz 2)
        (standardCubicalContinuousTurn angle axis z) =
      standardCubicalContinuousTurn angle axis
        (covariantSpinorDiracResidual mass energy px py pz z) := by
  have hunitC := Complex.cos_sq_add_sin_sq ((1 / 2 : ℂ) * (angle : ℂ))
  have hc2 : Complex.cos ((1 / 2 : ℂ) * (angle : ℂ)) ^ 2 =
      1 - Complex.sin ((1 / 2 : ℂ) * (angle : ℂ)) ^ 2 := by
    linear_combination hunitC
  have hc3 : Complex.cos ((1 / 2 : ℂ) * (angle : ℂ)) ^ 3 =
      Complex.cos ((1 / 2 : ℂ) * (angle : ℂ)) -
        Complex.cos ((1 / 2 : ℂ) * (angle : ℂ)) *
          Complex.sin ((1 / 2 : ℂ) * (angle : ℂ)) ^ 2 := by
    calc
      _ = Complex.cos ((1 / 2 : ℂ) * (angle : ℂ)) *
          Complex.cos ((1 / 2 : ℂ) * (angle : ℂ)) ^ 2 := by ring
      _ = _ := by rw [hc2]; ring
  ring_nf at hc2 hc3
  funext component
  fin_cases axis <;> fin_cases component <;>
    simp [covariantSpinorDiracResidual, covariantSpinorMomentumSlash,
      covariantSpinorCovariantMomentum,
      covariantSpinorGamma, covariantObservableFiniteRotationMomentum,
      standardCubicalContinuousTurn, standardCubicalRotorCoefficients,
      standardCubicalSpin, standardCubicalPlaneBivector,
      cubicalGammaTime, cubicalGammaSpace, cubicalAlpha,
      cubicalStandardBeta, standardCubicalGamma,
      cubicalStandardAlphaX, cubicalStandardAlphaY,
      cubicalStandardAlphaZ, Fin.sum_univ_four] <;>
    ring_nf
  all_goals norm_num [pow_succ, Complex.I_sq]
  all_goals ring_nf
  all_goals rw [hc2, hc3]
  all_goals ring

theorem covariant_observable_finite_boost_preserves_solutions
    (axis : Fin 3) (rapidity mass energy px py pz : ℝ)
    (z : CubicalCell4)
    (hsolution : covariantSpinorDiracResidual mass energy px py pz z = 0) :
    covariantSpinorDiracResidual mass
        (covariantObservableFiniteBoostEnergy axis rapidity energy px py pz)
        (covariantObservableFiniteBoostMomentum axis rapidity energy px py pz 0)
        (covariantObservableFiniteBoostMomentum axis rapidity energy px py pz 1)
        (covariantObservableFiniteBoostMomentum axis rapidity energy px py pz 2)
        (standardCubicalFiniteBoost axis rapidity z) = 0 := by
  rw [covariant_observable_finite_boost_covariant]
  rw [hsolution]
  funext component
  fin_cases axis <;> fin_cases component <;>
  simp [standardCubicalFiniteBoost, standardCubicalGamma,
    cubicalStandardAlphaX, cubicalStandardAlphaY,
    cubicalStandardAlphaZ]

/-- Energy and three-momentum data transformed alongside a free spinor. -/
structure CovariantObservableMomentumState where
  /-- Energy component. -/
  energy : ℝ
  /-- Spatial momentum components. -/
  momentum : Fin 3 → ℝ

/-- Apply one rotation or boost to energy-momentum data. -/
def covariantObservableApplyKinematicStep
    (step : CovariantObservableLorentzStep)
    (state : CovariantObservableMomentumState) :
    CovariantObservableMomentumState :=
  match step with
  | .rotation axis angle =>
      { energy := state.energy
        momentum := covariantObservableFiniteRotationMomentum axis angle
          (state.momentum 0) (state.momentum 1) (state.momentum 2) }
  | .boost axis rapidity =>
      { energy := covariantObservableFiniteBoostEnergy axis rapidity state.energy
          (state.momentum 0) (state.momentum 1) (state.momentum 2)
        momentum := covariantObservableFiniteBoostMomentum axis rapidity state.energy
          (state.momentum 0) (state.momentum 1) (state.momentum 2) }

/-- Apply a finite generated word to energy-momentum data. -/
def covariantObservableApplyKinematicWord :
    CovariantObservableLorentzWord → CovariantObservableMomentumState →
      CovariantObservableMomentumState
  | [], state => state
  | step :: rest, state =>
      covariantObservableApplyKinematicWord rest
        (covariantObservableApplyKinematicStep step state)

/-- Evaluate the inherited free Dirac residual at an energy-momentum state. -/
def covariantObservableResidualAt
    (mass : ℝ) (state : CovariantObservableMomentumState) (z : CubicalCell4) : CubicalCell4 :=
  covariantSpinorDiracResidual mass state.energy
    (state.momentum 0) (state.momentum 1) (state.momentum 2) z

theorem covariant_observable_lorentz_step_covariant
    (step : CovariantObservableLorentzStep) (mass : ℝ)
    (state : CovariantObservableMomentumState) (z : CubicalCell4) :
    covariantObservableResidualAt mass (covariantObservableApplyKinematicStep step state)
        (covariantObservableApplyLorentzStep step z) =
      covariantObservableApplyLorentzStep step (covariantObservableResidualAt mass state z) := by
  cases step with
  | rotation axis angle =>
      exact covariant_observable_finite_rotation_covariant axis angle mass state.energy
        (state.momentum 0) (state.momentum 1) (state.momentum 2) z
  | boost axis rapidity =>
      exact covariant_observable_finite_boost_covariant axis rapidity mass state.energy
        (state.momentum 0) (state.momentum 1) (state.momentum 2) z

theorem covariant_observable_lorentz_word_covariant
    (word : CovariantObservableLorentzWord) (mass : ℝ)
    (state : CovariantObservableMomentumState) (z : CubicalCell4) :
    covariantObservableResidualAt mass (covariantObservableApplyKinematicWord word state)
        (covariantObservableApplyLorentzWord word z) =
      covariantObservableApplyLorentzWord word (covariantObservableResidualAt mass state z) := by
  induction word generalizing state z with
  | nil => rfl
  | cons step rest ih =>
      simp only [covariantObservableApplyKinematicWord, covariantObservableApplyLorentzWord]
      rw [ih]
      rw [covariant_observable_lorentz_step_covariant]

theorem covariant_observable_lorentz_step_zero (step : CovariantObservableLorentzStep) :
    covariantObservableApplyLorentzStep step (0 : CubicalCell4) = 0 := by
  cases step with
  | rotation axis angle =>
      funext component
      fin_cases axis <;> fin_cases component <;>
        simp [covariantObservableApplyLorentzStep, standardCubicalContinuousTurn,
          standardCubicalRotorCoefficients, standardCubicalSpin,
          standardCubicalPlaneBivector, standardCubicalGamma,
          cubicalStandardAlphaX, cubicalStandardAlphaY,
          cubicalStandardAlphaZ]
  | boost axis rapidity =>
      funext component
      fin_cases axis <;> fin_cases component <;>
        simp [covariantObservableApplyLorentzStep, standardCubicalFiniteBoost,
          standardCubicalGamma, cubicalStandardAlphaX,
          cubicalStandardAlphaY, cubicalStandardAlphaZ]

theorem covariant_observable_lorentz_word_zero (word : CovariantObservableLorentzWord) :
    covariantObservableApplyLorentzWord word (0 : CubicalCell4) = 0 := by
  induction word with
  | nil => rfl
  | cons step rest ih =>
      simp only [covariantObservableApplyLorentzWord]
      rw [covariant_observable_lorentz_step_zero]
      exact ih

theorem covariant_observable_lorentz_word_preserves_solutions
    (word : CovariantObservableLorentzWord) (mass : ℝ)
    (state : CovariantObservableMomentumState) (z : CubicalCell4)
    (hsolution : covariantObservableResidualAt mass state z = 0) :
    covariantObservableResidualAt mass (covariantObservableApplyKinematicWord word state)
        (covariantObservableApplyLorentzWord word z) = 0 := by
  rw [covariant_observable_lorentz_word_covariant, hsolution,
    covariant_observable_lorentz_word_zero]

/-- Certificate for finite generated covariance and preservation of
zero-residual free solutions. -/
structure CovariantSolutionTransportCertificate : Prop where
  massShell : ∀ axis rapidity energy px py pz,
    covariantObservableFiniteBoostEnergy axis rapidity energy px py pz ^ 2 -
        (covariantObservableFiniteBoostMomentum axis rapidity energy px py pz 0) ^ 2 -
        (covariantObservableFiniteBoostMomentum axis rapidity energy px py pz 1) ^ 2 -
        (covariantObservableFiniteBoostMomentum axis rapidity energy px py pz 2) ^ 2 =
      energy ^ 2 - px ^ 2 - py ^ 2 - pz ^ 2
  rotationNorm : ∀ axis angle px py pz,
    (covariantObservableFiniteRotationMomentum axis angle px py pz 0) ^ 2 +
        (covariantObservableFiniteRotationMomentum axis angle px py pz 1) ^ 2 +
        (covariantObservableFiniteRotationMomentum axis angle px py pz 2) ^ 2 =
      px ^ 2 + py ^ 2 + pz ^ 2
  covariance : ∀ axis rapidity mass energy px py pz z,
    covariantSpinorDiracResidual mass
        (covariantObservableFiniteBoostEnergy axis rapidity energy px py pz)
        (covariantObservableFiniteBoostMomentum axis rapidity energy px py pz 0)
        (covariantObservableFiniteBoostMomentum axis rapidity energy px py pz 1)
        (covariantObservableFiniteBoostMomentum axis rapidity energy px py pz 2)
        (standardCubicalFiniteBoost axis rapidity z) =
      standardCubicalFiniteBoost axis rapidity
        (covariantSpinorDiracResidual mass energy px py pz z)
  rotationCovariance : ∀ axis angle mass energy px py pz z,
    covariantSpinorDiracResidual mass energy
        (covariantObservableFiniteRotationMomentum axis angle px py pz 0)
        (covariantObservableFiniteRotationMomentum axis angle px py pz 1)
        (covariantObservableFiniteRotationMomentum axis angle px py pz 2)
        (standardCubicalContinuousTurn angle axis z) =
      standardCubicalContinuousTurn angle axis
        (covariantSpinorDiracResidual mass energy px py pz z)
  generatedCovariance : ∀ word mass state z,
    covariantObservableResidualAt mass (covariantObservableApplyKinematicWord word state)
        (covariantObservableApplyLorentzWord word z) =
      covariantObservableApplyLorentzWord word (covariantObservableResidualAt mass state z)
  generatedSolutions : ∀ word mass state z,
    covariantObservableResidualAt mass state z = 0 →
      covariantObservableResidualAt mass (covariantObservableApplyKinematicWord word state)
          (covariantObservableApplyLorentzWord word z) = 0

theorem covariant_observable_covariant_solution_transport :
    CovariantSolutionTransportCertificate where
  massShell := covariant_observable_finite_boost_mass_shell
  rotationNorm := covariant_observable_finite_rotation_momentum_norm
  covariance := covariant_observable_finite_boost_covariant
  rotationCovariance := covariant_observable_finite_rotation_covariant
  generatedCovariance := covariant_observable_lorentz_word_covariant
  generatedSolutions := covariant_observable_lorentz_word_preserves_solutions

end
end LeanDirac
