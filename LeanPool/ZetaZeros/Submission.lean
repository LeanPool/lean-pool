/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.ZetaZeros.Main
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_simple_proportion_d4 :
    ZetaZeros.RiemannVonMangoldt →
      ZetaZeros.PairCorrelation →
        ∃ (T₀ : ℝ),
          ∀ T ≥ T₀,
            0.6725 <
              HDiv.hDiv (α := ℝ) (↑(ZetaZeros.simpleOnLineCount T) : ℝ)
                (↑(ZetaZeros.zeroCount T) : ℝ) :=
  _root_.ZetaZeros.simple_proportion_d4
