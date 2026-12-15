/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.KrohnRhodes.PrimeDecomposition
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_krohn_rhodes_prime_decomposition :
    ∀ (M : Type) [Monoid M] [Finite M],
      Nonempty (LeanPool.KrohnRhodes.KRFactorTowerGrp M) :=
  _root_.LeanPool.KrohnRhodes.krohn_rhodes_prime_decomposition
