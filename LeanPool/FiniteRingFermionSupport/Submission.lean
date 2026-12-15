/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.FiniteRingFermionSupport.C174TheoremOne
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_same_support_feasibility :
    ∀ {N r : ℕ} [NeZero N],
      0 < r →
        r ≤ N →
          ∀ (f : Fin N → ℝ),
            (∀ (m : Fin N), 0 < f m) →
              (∀ (m : Fin N), f m < 1) →
                (C174Headline.ArbitraryStationary r f ↔
                    C174CircleGram.CircleFeasible (r := r) C174Fourier.node f) ∧
                  (C174CircleGram.CircleFeasible (r := r) C174Fourier.node f ↔
                      C174Headline.GramFeasible r f) ∧
                    (C174Headline.GramFeasible r f ↔ C174Headline.ReversibleLinearBath r f) :=
  _root_.C174Headline.same_support_feasibility
