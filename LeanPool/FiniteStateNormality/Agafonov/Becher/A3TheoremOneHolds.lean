/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Becher.A3TheoremOne
public import LeanPool.FiniteStateNormality.Agafonov.Becher.A3SerialRecode
public import LeanPool.FiniteStateNormality.Agafonov.Becher.A3RowClock
public import LeanPool.FiniteStateNormality.Agafonov.Becher.A3Records
public import LeanPool.FiniteStateNormality.Agafonov.Becher.A3RecordsBound
public import LeanPool.FiniteStateNormality.Agafonov.Becher.A3Defect
public import LeanPool.FiniteStateNormality.Agafonov.Becher.A3PathLaw
public import LeanPool.FiniteStateNormality.Agafonov.Becher.A3LineFair

/-!
# Theorem 1 of Alvarez, Becher and Carton, unconditionally

Every premise of `theoremOne_of_lemmas` is now a proved statement.
-/

@[expose] public section



namespace Agafonov.Becher.A3

/-- Theorem 1. -/
theorem theoremOneStatement_holds : theoremOneStatement :=
  theoremOne_of_lemmas commonSerialRatioStatement_holds
    stateEdgeFairStatement_holds ImbalanceCodingStatement_holds
    BalancedCodingStatement_holds AlignedPathLawStatement_holds
    ProductiveSelectionDefectStatement_holds EmissionBalanceStatement_holds

end Agafonov.Becher.A3
