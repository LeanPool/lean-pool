/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19FeynmanKac.NativeBridge
public import LeanPool.C19FeynmanKac.Controls
public import LeanPool.C19FeynmanKac.Comparison
public import LeanPool.C19FeynmanKac.Survival
public import LeanPool.C19FeynmanKac.Semigroup
public import LeanPool.C19FeynmanKac.Kernel
public import LeanPool.C19FeynmanKac.Reversibility
public import LeanPool.C19FeynmanKac.TotalMass
public import LeanPool.C19FeynmanKac.WeightedBounds
public import LeanPool.C19FeynmanKac.TauCetiBridge

/-!
# Finite C19 Feynman–Kac path formula and killed-kernel bounds

Source: url:https://github.com/gpartin/LeanFeynmanKacDerivation/tree/5bd567e6c142bdd0eca911b4f7ce247c3cb2244d
Authors: G. D. Partin
Status: verified
Main declarations: `C19FeynmanKac.nonzero_killing_control`,
  `C19FeynmanKac.native_tauUniformized_matrix`, `C19FeynmanKac.native_tauPoisson_integrable`,
  `C19FeynmanKac.native_tauPoisson_expectation`,
  `C19FeynmanKac.tauPoisson_nonzero_killing_expectation`
Tags: mathematical-physics, probability, difference-equations
MSC: 60J27
-/

/-! # C19FeynmanKac main imports -/
