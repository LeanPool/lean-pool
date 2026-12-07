/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Incompleteness
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_goedelFirst :
    ∀ (T : LO.FirstOrder.Theory ℒₒᵣ) [Set.ofPred LO.FirstOrder.Theory.CobhamR0 wkn T]
      [LO.FirstOrder.Arith.Sigma1Sound T] [T.Delta1Definable], ¬LO.Entailment.Complete T :=
  _root_.LeanPool.Incompleteness.goedelFirst

public theorem problem_goedelSecond :
    ∀ (T : LO.FirstOrder.Theory ℒₒᵣ) [𝐈Sg1 wkn T] [T.Delta1Definable]
      [LO.Entailment.Consistent T],
      T ⊬ (↑T.consistentₐ : LO.FirstOrder.SyntacticSemiformula ℒₒᵣ 0) :=
  _root_.LeanPool.Incompleteness.goedelSecond
