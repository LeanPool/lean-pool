/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.Solution

/-!
# Predicting a central spin from a noisy cubic shell

Source: url:https://github.com/VanGogh7777/c202-lean/blob/c2e815f3429d40d5737dc614f6ca45284005a123/paper/C202_noisy_cubic_shell_v1.pdf
Authors: Mark Gladden, AbPh contributors
Status: verified
Main declarations: `C202.selectedPhysicalLaw`, `C202.weakPrediction`, `C202.weakLimits`,
  `C202.conditionalPatternIndependence`, `C202.strongPrediction`, `C202.inverseRadiusThreshold`,
  `C202.oppositePanelProfileLaw`
Tags: mathematical-physics, bayes-risk, information-theory, p-adic-analysis
MSC: 82B20, 62C10, 28C10
-/
