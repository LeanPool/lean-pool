/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.CriticalKPZ.Provider.CriticalKPZMain
public import LeanPool.CriticalKPZ.Provider.ExistsIsCriticalSHF

/-!
# Construction and convergence of the critical two-dimensional KPZ process

Source: arxiv:2610.31614v1, url:https://github.com/scottnarmstrong/Critical2DKPZ/tree/f1c98dacb2a83737096bd976019dfa2c5986ee5a
Authors: Scott Armstrong, Ahmed Bou-Rabee
Status: verified
Main declarations: `Critical2DKPZ.Provider.exists_isCriticalSHF`,
  `Critical2DKPZ.Provider.criticalKPZ_main`
Tags: kpz, stochastic-heat-flow, directed-polymers, convergence-in-distribution
MSC: 60H17, 60G60, 82D60
-/
