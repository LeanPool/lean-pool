/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.FelConjecture.Solution
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_fels_conjecture :
    ∀ (S : NumericalSemigroup) (G : NumericalSemigroupGenerators S) (p : ℕ),
      G.KInvariant p =
        ∑ r ∈ Finset.range (p + 1),
            (↑(p.choose r) : ℚ) * G.TSigma (p - r) * S.gapPowerSum r +
          2 ^ (p + 1) / ((↑p : ℚ) + 1) * G.TDelta (p + 1) :=
  _root_.fels_conjecture
