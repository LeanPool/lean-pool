/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.RungeKuttaOrderConditions.ButcherOrder
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_gauss_order6_rat :
    RungeKuttaOrderConditions.Butcher.satisfiesOrderConditions
      RungeKuttaOrderConditions.Butcher.gaussA RungeKuttaOrderConditions.Butcher.gaussB 6 :=
  _root_.RungeKuttaOrderConditions.Butcher.gauss_order6_rat
