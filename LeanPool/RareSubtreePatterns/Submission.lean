/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.RareSubtreePatterns.MainTheorems
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_poissonApproximation :
    PoissonDeclumping.PoissonApproximationStatement :=
  _root_.PoissonDeclumping.poissonApproximation

public theorem problem_poissonApproximation2 :
    PoissonDeclumping.PoissonApproximation2Statement :=
  _root_.PoissonDeclumping.poissonApproximation2

public theorem problem_maxString :
    PoissonDeclumping.MaxStringStatement :=
  _root_.PoissonDeclumping.maxString

public theorem problem_maxLeafHeight :
    PoissonDeclumping.MaxLeafHeightStatement :=
  _root_.PoissonDeclumping.maxLeafHeight
