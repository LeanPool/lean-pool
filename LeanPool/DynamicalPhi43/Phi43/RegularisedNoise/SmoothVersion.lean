/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import LeanPool.DynamicalPhi43.Phi43.RegularisedNoise.SmoothVersion.Deterministic
public import LeanPool.DynamicalPhi43.Phi43.RegularisedNoise.SmoothVersion.Series
public import LeanPool.DynamicalPhi43.Phi43.RegularisedNoise.SmoothVersion.WhiteNoise
public import LeanPool.DynamicalPhi43.Phi43.RegularisedNoise.SmoothVersion.Linearity
public import LeanPool.DynamicalPhi43.Phi43.RegularisedNoise.SmoothVersion.LinearSums
public import LeanPool.DynamicalPhi43.Phi43.RegularisedNoise.SmoothVersion.Growth
public import LeanPool.DynamicalPhi43.Phi43.RegularisedNoise.SmoothVersion.PolynomialGrowth
public import LeanPool.DynamicalPhi43.Phi43.RegularisedNoise.SmoothVersion.Approximation
public import LeanPool.DynamicalPhi43.Phi43.RegularisedNoise.FourierDecayChain
public import LeanPool.DynamicalPhi43.Phi43.RegularisedNoise.SmoothModification
public import LeanPool.DynamicalPhi43.Phi43.ClassicalSolution.PeriodiseRegularity
public import LeanPool.DynamicalPhi43.Phi43.RegularisedNoise.SmoothVersion.WindowedModes
public import LeanPool.DynamicalPhi43.Phi43.RegularisedNoise.SmoothVersion.WindowedKernel
public import LeanPool.DynamicalPhi43.Phi43.RegularisedNoise.SmoothVersion.WindowedIntegral
public import LeanPool.DynamicalPhi43.Phi43.RegularisedNoise.SmoothVersion.WindowCoefficientIdentity
public import LeanPool.DynamicalPhi43.Phi43.RegularisedNoise.SmoothVersion.TorusSeries
public import LeanPool.DynamicalPhi43.Phi43.RegularisedNoise.SmoothVersion.LocalPatching
public import LeanPool.DynamicalPhi43.Phi43.RegularisedNoise.SmoothVersion.LatticeSummability
public import LeanPool.DynamicalPhi43.Phi43.RegularisedNoise.SmoothVersion.CoordinateFourier
public import LeanPool.DynamicalPhi43.Phi43.RegularisedNoise.SmoothVersion.CoordinateDecay
public import LeanPool.DynamicalPhi43.Phi43.RegularisedNoise.SmoothVersion.WindowedPatching
public import LeanPool.DynamicalPhi43.Phi43.RegularisedNoise.SmoothVersion.TimePeriodise
public import LeanPool.DynamicalPhi43.Phi43.RegularisedNoise.SmoothVersion.WindowKernelRegularity
public import LeanPool.DynamicalPhi43.Phi43.RegularisedNoise.SmoothVersion.WindowKernelSmoothness
public import LeanPool.DynamicalPhi43.Phi43.RegularisedNoise.SmoothVersion.RealTorusSplit
public import LeanPool.DynamicalPhi43.Phi43.RegularisedNoise.SmoothVersion.WhiteNoiseLp

/-!
# Smooth version of the regularised noise

This aggregator exports the deterministic support and series criteria together with the white-noise
`L²` and linearity identities, the Borel–Cantelli growth estimate, and the one-step Fourier
integration-by-parts estimate.
-/

@[expose] public section

end
