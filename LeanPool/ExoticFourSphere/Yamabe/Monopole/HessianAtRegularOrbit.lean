/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Monopole.OrbitDefs
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.CalibrationProjection
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.GaugeMoment
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
Definitions for the regular quadratic primitive.
-/

namespace ExoticFourSphere

noncomputable section
namespace Yamabe.Monopole.Calibration

/-- Complex moment linearization at the regular center. -/
@[expose] public def dn : Spinor →L[ℝ] DualityComponents GaugeAlgebra :=
  DualityComponents.crossPart.comp ((2:ℝ) • Spinor.momentB CalibratedOrbit.regularOrbit.v)

/-- Twice orthogonal projection onto the normal of the complex orbit. -/
@[expose] public def regA : Spinor →L[ℝ] Spinor :=
  (2:ℝ) • dn.kerᗮ.starProjection

end Yamabe.Monopole.Calibration

end

end ExoticFourSphere
