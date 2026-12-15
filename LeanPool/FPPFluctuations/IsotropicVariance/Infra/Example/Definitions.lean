/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.IsotropicVariance.Statements.Space.EOne
public import LeanPool.FPPFluctuations.IsotropicVariance.Statements.Space.IsProperRigidMotion
public import LeanPool.FPPFluctuations.IsotropicVariance.Statements.Configurations.WhiteNoiseConfigInstMeasurableSpace
public import LeanPool.FPPFluctuations.IsotropicVariance.Statements.Configurations.WhiteNoiseConfigAgreeOn
public import LeanPool.FPPFluctuations.IsotropicVariance.Statements.Configurations.WhiteNoiseConfigIsMovedBy
public import LeanPool.FPPFluctuations.IsotropicVariance.Statements.Assumption.IsLocalDensity
public import LeanPool.FPPFluctuations.IsotropicVariance.Statements.Density.ConvolutionDensity
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Definitions for the convolution-density example

The example uses the declarations `Pt`, `e₁`, `IsProperRigidMotion`,
`WhiteNoiseConfig` with its cylinder σ-algebra `WhiteNoiseConfig.instMeasurableSpace`,
`WhiteNoiseConfig.AgreeOn`, `WhiteNoiseConfig.IsMovedBy`, `IsLocalDensity`,
`TestFunction.reflectTranslate` and `convolutionDensity` of the model
(`IsotropicVariance.Statements`). This file only imports their modules.
-/
