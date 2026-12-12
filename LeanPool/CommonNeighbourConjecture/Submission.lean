/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.CommonNeighbourConjecture.Examples.MainTheorems
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_mainTheorem :
    ∀ (B degreeBound : ℕ),
      2 ≤ B →
        ∃ (P : SaxlCounterexamples.MainTheorems.FinitePermutationGroup),
          degreeBound ≤ Nat.card P.Point ∧
            MulAction.IsPreprimitive P.G P.Point ∧
              P.baseSize = B ∧
                ∃ (x : P.Point) (y : P.Point),
                  ¬P.saxlGraph.Adj x y ∧ P.saxlGraph.commonNeighbors x y = ∅ :=
  _root_.SaxlCounterexamples.MainTheorems.mainTheorem
