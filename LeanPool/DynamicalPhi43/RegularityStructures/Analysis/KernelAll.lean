/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import LeanPool.DynamicalPhi43.RegularityStructures.Analysis.Kernel.Schwartz
public import LeanPool.DynamicalPhi43.RegularityStructures.Analysis.Kernel.Symbol
public import LeanPool.DynamicalPhi43.RegularityStructures.Analysis.Kernel.SymbolScale
public import LeanPool.DynamicalPhi43.RegularityStructures.Analysis.Kernel.Quartic
public import LeanPool.DynamicalPhi43.RegularityStructures.Analysis.Kernel.Gaussian
public import LeanPool.DynamicalPhi43.RegularityStructures.Analysis.Kernel.Parabolic
public import LeanPool.DynamicalPhi43.RegularityStructures.Analysis.Kernel.Moments
public import LeanPool.DynamicalPhi43.RegularityStructures.Analysis.Kernel.ParabolicSemigroup
public import LeanPool.DynamicalPhi43.RegularityStructures.Analysis.Kernel.SymbolDeriv
public import LeanPool.DynamicalPhi43.RegularityStructures.Analysis.Kernel.TimeDeriv
public import LeanPool.DynamicalPhi43.RegularityStructures.Analysis.Kernel.GeneratorProps
public import LeanPool.DynamicalPhi43.RegularityStructures.Analysis.Kernel.GeneratorSymbol
public import LeanPool.DynamicalPhi43.RegularityStructures.Analysis.Kernel.GeneratorDeriv
public import LeanPool.DynamicalPhi43.RegularityStructures.Analysis.Kernel.GeneratorKernel
public import LeanPool.DynamicalPhi43.RegularityStructures.Analysis.Kernel.GeneratorPDE
public import LeanPool.DynamicalPhi43.RegularityStructures.Analysis.Kernel.GeneratorIBP
public import LeanPool.DynamicalPhi43.RegularityStructures.Analysis.Kernel.GeneratorBridge
public import LeanPool.DynamicalPhi43.RegularityStructures.Analysis.Kernel.GeneratorStep
public import LeanPool.DynamicalPhi43.RegularityStructures.Analysis.Kernel.GeneratorDiff
public import LeanPool.DynamicalPhi43.RegularityStructures.Analysis.Kernel.GeneratorLimit
public import LeanPool.DynamicalPhi43.RegularityStructures.Analysis.Kernel.GeneratorLip
public import LeanPool.DynamicalPhi43.RegularityStructures.Analysis.Kernel.GeneratorMoment
public import LeanPool.DynamicalPhi43.RegularityStructures.Analysis.Kernel.GeneratorIdentity

/-!
# The auxiliary kernel `Q_t` on `ℝ⁴`

Aggregator for `RegularityStructures/Analysis/Kernel/`: the one-dimensional heat and quartic
kernels, their tensor product `parabolicKernel`, and the regularising semigroup
`parabolicSemigroup` adapted to the parabolic scaling `𝔰 = (2, 1, 1, 1)` with order `4`.
-/
