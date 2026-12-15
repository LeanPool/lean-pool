/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Monopole.HessianAtRegularOrbit
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.CalibrationProjection
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.OrbitGrade
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.SpinorLift
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.GaugeAd

/-!
Ingredients for the calibration correction and prescriptions.
-/

namespace ExoticFourSphere

public section

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace Yamabe.Monopole.Calibration

/-- Functions built using tubes around the three orbits. -/
structure OrbitFunctions where
  /-- Chi of `OrbitFunctions`, of type `Spinor → ℝ`. -/
  chi : Spinor → ℝ
  /-- Grade of `OrbitFunctions`, of type `Spinor → GaugeAlgebra`. -/
  grade : Spinor → GaugeAlgebra
  /-- Phi of `OrbitFunctions`, of type `Spinor → ℂ`. -/
  phi : Spinor → ℂ
  /-- Theta of `OrbitFunctions`, of type `Spinor → Spinor →L[ℝ] ℝ`. -/
  theta : Spinor → Spinor →L[ℝ] ℝ

open CalibratedOrbit (regularOrbit)

/-- The orbit conditions with `chi_smooth`, `chi_compact`. -/
structure OrbitFunctions.OrbitConditions (s : OrbitFunctions) : Prop where
  chi_smooth : ContDiff ℝ ∞ s.chi
  chi_compact : HasCompactSupport s.chi
  chi_gauge (g : CoveringGaugeGroup) (y : Spinor) :
    s.chi (Spinor.gaugeLift g y) = s.chi y
  chi_phase (z : Circle) (y : Spinor) : s.chi ((z : ℂ) • y) = s.chi y
  chi_j (y : Spinor) : s.chi (Spinor.j y) = s.chi y
  chi_range (y : Spinor) : s.chi y ∈ Set.Icc 0 1
  chi_near (i : CalibratedOrbit) :
    ∀ᶠ y in 𝓝 i.v, s.chi y = if i = regularOrbit then 0 else 1

  grade_smooth : ContDiff ℝ ∞ s.grade
  grade_compact : HasCompactSupport s.grade
  grade_gauge (g : CoveringGaugeGroup) (y : Spinor) :
    s.grade (Spinor.gaugeLift g y) = CoveringGaugeGroup.ad g (s.grade y)
  grade_phase (z : Circle) (y : Spinor) : s.grade ((z : ℂ) • y) = s.grade y
  grade_j (y : Spinor) : s.grade (Spinor.j y) = -s.grade y
  grade_normal (i : CalibratedOrbit) :
    ∀ᶠ y in 𝓝 i.v, (∀ T, ⟪Spinor.act T i.v, y - i.v⟫ = 0) →
      s.grade y = i.grade

  phi_smooth : ContDiff ℝ ∞ s.phi
  phi_compact : HasCompactSupport s.phi
  phi_gauge (g : CoveringGaugeGroup) (y : Spinor) :
    s.phi (Spinor.gaugeLift g y) = s.phi y
  phi_phase (z : Circle) (y : Spinor) :
    s.phi ((z : ℂ) • y) = (z : ℂ)^2 * s.phi y
  phi_j (y : Spinor) : s.phi (Spinor.j y) = starRingEnd ℂ (s.phi y)
  phi_first (i : CalibratedOrbit) (m : Spinor) :
    fderiv ℝ s.phi i.v m = Spinor.omega i.v m
  phi_second (m n : Spinor) :
    fderiv ℝ (fderiv ℝ s.phi) regularOrbit.v m n = Spinor.omega (m - regA m) n

  theta_smooth : ContDiff ℝ ∞ s.theta
  theta_compact : HasCompactSupport s.theta
  theta_gauge (g : CoveringGaugeGroup) (y n : Spinor) :
    s.theta (Spinor.gaugeLift g y) (Spinor.gaugeLift g n) = s.theta y n
  theta_phase (z : Circle) (y n : Spinor) :
    s.theta ((z : ℂ) • y) ((z : ℂ) • n) = s.theta y n
  theta_j (y n : Spinor) :
    s.theta (Spinor.j y) (Spinor.j n) = -s.theta y n
  theta_normal :
    ∀ᶠ y in 𝓝 regularOrbit.v, (∀ T, ⟪Spinor.act T regularOrbit.v, y - regularOrbit.v⟫ = 0) →
      ∀ T, s.theta y (Spinor.act T y - Complex.I • y) =
        ⟪GaugeAlgebra.partH regularOrbit.grade, T - regularOrbit.grade⟫

end Yamabe.Monopole.Calibration

end

end ExoticFourSphere
