/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Main
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_riemannHypothesis :
    RiemannHypothesis :=
  _root_.GRH.riemannHypothesis

public theorem problem_riemannZeta_eq_zero_re :
    GRH.RiemannZetaZerosOnLine :=
  _root_.GRH.riemannZeta_eq_zero_re

public theorem problem_LFunction_ne_zero_of_half_lt_re :
    GRH.DirichletLNonvanishingRightOfHalf :=
  _root_.GRH.LFunction_ne_zero_of_half_lt_re

public theorem problem_LFunction_eq_zero_re :
    GRH.DirichletLZerosOnLine :=
  _root_.GRH.LFunction_eq_zero_re

public theorem problem_LFunction_eq_zero_re_of_isPrimitive :
    GRH.PrimitiveDirichletLZerosOnLine :=
  _root_.GRH.LFunction_eq_zero_re_of_isPrimitive
