/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Becher.A3TheoremOneHolds
public import LeanPool.FiniteStateNormality.Agafonov.Becher.A3Defect
public import LeanPool.FiniteStateNormality.Agafonov.Becher.A3Bounded

/-!
# Proposition 14 and good-horizon normality, unconditionally

Theorem 1 is now proved, so the two statements that took it as a hypothesis
hold without hypotheses.
-/

@[expose] public section



namespace Agafonov.Becher.A3

/-- Proposition 14 of Alvarez, Becher and Carton. -/
theorem propositionFourteenStatement_holds : propositionFourteenStatement :=
  propositionFourteen_of_lemmas theoremOneStatement_holds
    SelectionTransportStatement_holds

/-- Normality of the good-horizon pairs. -/
theorem goodHorizonNormal_holds : goodHorizonNormalStatement :=
  goodHorizonNormalStatement_holds theoremOneStatement_holds

end Agafonov.Becher.A3
