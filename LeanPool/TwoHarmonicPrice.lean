/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.Solution

/-!
# The sharp entropy price of two prescribed harmonics

Source: url:https://github.com/VanGogh7777/c201-lean/blob/5ec70377370c1fffca1ddd7fcebb431b1148b0ad/paper/A62U4-002_Paid_calibration_v1_1.pdf
Authors: Mark Gladden, AbPh contributors
Status: verified
Main declarations: `C201.AppendixB.torusDurationClockCorrelation_eq_forward`,
  `C201.AppendixB.GeneratorLaw.torus`, `C201.AppendixB.GeneratorLaw.weighted`,
  `C201.AppendixB.GeneratorLaw.entropy`, `C201.AppendixB.GeneratorLaw.epigraph`,
  `C201.AppendixB.compatible_liminf`, `C201.AppendixB.appendixB_sharp_price`
Tags: stochastic-analysis, stationary-diffusions, entropy-production, mathematical-physics
MSC: 60J60, 60H10, 82C31
-/
