/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.IsotropicVariance.Statements.Space.Pt
public import LeanPool.FPPFluctuations.IsotropicVariance.Statements.Space.EOne
public import LeanPool.FPPFluctuations.IsotropicVariance.Statements.Space.IsProperRigidMotion
public import LeanPool.FPPFluctuations.IsotropicVariance.Statements.Curves.RectifiableCurve
public import LeanPool.FPPFluctuations.IsotropicVariance.Statements.Curves.RectifiableCurveLength
public import LeanPool.FPPFluctuations.IsotropicVariance.Statements.Curves.RectifiableCurveCumulativeLength
public import LeanPool.FPPFluctuations.IsotropicVariance.Statements.Curves.RectifiableCurveContinuousCumulativeLength
public import LeanPool.FPPFluctuations.IsotropicVariance.Statements.Curves.RectifiableCurveMonotoneCumulativeLength
public import LeanPool.FPPFluctuations.IsotropicVariance.Statements.Curves.RectifiableCurveLengthFunction
public import LeanPool.FPPFluctuations.IsotropicVariance.Statements.Curves.RectifiableCurveArcLengthMeasure
public import LeanPool.FPPFluctuations.IsotropicVariance.Statements.Curves.RectifiableCurveCost
public import LeanPool.FPPFluctuations.IsotropicVariance.Statements.Curves.PassageTime
public import LeanPool.FPPFluctuations.IsotropicVariance.Statements.Configurations.WhiteNoiseConfig
public import LeanPool.FPPFluctuations.IsotropicVariance.Statements.Configurations.WhiteNoiseConfigInstMeasurableSpace
public import LeanPool.FPPFluctuations.IsotropicVariance.Statements.Configurations.WhiteNoiseConfigAgreeOn
public import LeanPool.FPPFluctuations.IsotropicVariance.Statements.Configurations.WhiteNoiseConfigIsMovedBy
public import LeanPool.FPPFluctuations.IsotropicVariance.Statements.Configurations.PoissonConfigAgreeOn
public import LeanPool.FPPFluctuations.IsotropicVariance.Statements.Configurations.PoissonConfigIsMovedBy
public import LeanPool.FPPFluctuations.IsotropicVariance.Statements.Noise.IsWhiteNoise
public import LeanPool.FPPFluctuations.IsotropicVariance.Statements.Noise.IsPoissonProcess
public import LeanPool.FPPFluctuations.IsotropicVariance.Statements.Assumption.IsLocalDensity
public import LeanPool.FPPFluctuations.IsotropicVariance.Statements.Density.TestFunctionReflectTranslate
public import LeanPool.FPPFluctuations.IsotropicVariance.Statements.Density.ConvolutionDensity
public import LeanPool.FPPFluctuations.IsotropicVariance.Statements.Cited.IsOs
public import LeanPool.FPPFluctuations.IsotropicVariance.Statements.Cited.VPlus
public import LeanPool.FPPFluctuations.IsotropicVariance.Statements.Cited.VMinus
public import LeanPool.FPPFluctuations.IsotropicVariance.Statements.Cited.Entropy
public import LeanPool.FPPFluctuations.IsotropicVariance.Statements.Cited.CoordDiff

/-!
# The definitions of the statements

Re-exports the definitions of `IsotropicVariance.Statements` that the main theorems and the cited
results are stated with: points, `e₁` and proper rigid motions; rectifiable curves, their length,
cumulative length, length function, arc-length measure and cost, and the passage time; the
configurations of white noise and of Poisson processes, with their restrictions and motions;
white noise and Poisson processes; local densities; the reflected translates of a test function
and the convolution density; and the notions of the cited results (`Cited.IsOs`, `Cited.vPlus`,
`Cited.vMinus`, `Cited.entropy`, `Cited.coordDiff`). With them come the instance
`WhiteNoiseConfig.instMeasurableSpace` and the two lemmas on cumulative length (continuity and
monotonicity). This module declares nothing, and imports none of the stated theorems.
-/
