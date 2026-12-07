/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.PythagoreanPolynomialParametrization.IntegerValued
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_exists_int_valued_parametrization :
    LeanPool.PythagoreanPolynomialParametrization.IntValuedParametrizes
      LeanPool.PythagoreanPolynomialParametrization.fParam
      LeanPool.PythagoreanPolynomialParametrization.gParam
      LeanPool.PythagoreanPolynomialParametrization.hParam
      LeanPool.PythagoreanPolynomialParametrization.pythagoreanTriples :=
  _root_.LeanPool.PythagoreanPolynomialParametrization.exists_int_valued_parametrization
