/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.PoissonClarkOcone.Representation

/-!
# The Clark-Ocone formula for Poisson random measures

Source: arxiv:1001.3972, doi:10.1016/j.spa.2011.03.014, url:https://arxiv.org/abs/1001.3972
Authors: Google DeepMind
Status: verified
Main declarations: `TauCeti.Probability.ae_eq_integral_add_poissonKabanovInt`,
  `TauCeti.Probability.ae_eq_zero_of_condExp_addOneDiff_eq_zero`,
  `TauCeti.Probability.IsPoissonRandomMeasure.integral_sq_poissonKabanovInt_of_predictable`,
  `TauCeti.Probability.exists_clarkOcone_atomic_time_counterexample`
Tags: poisson random measure, clark-ocone formula, malliavin calculus, martingale representation
MSC: 60G55, 60H07, 60G44
-/
