/-
Copyright (c) 2026 Eonwoo Yoo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eonwoo Yoo
-/
/- Modified by Lean Pool contributors for integration. -/
module

/- Declaration excerpts copyright 2025 The Formal Conjectures Authors.
   Licensed under the Apache License, Version 2.0. See LICENSE. -/

public import LeanPool.IndependentDominationCKKO.Bound

/-!
# Corollary 1.3 in Formal Conjectures notation

States the two parity cases using the signatures from Formal Conjectures.
-/

@[expose] public section

namespace Arxiv.«2107.00295»

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem independentDominationEven (hIso : 0 < G.minDegree) (hEven : Even G.maxDegree) :
    let D := G.maxDegree
    let i := G.indepDominationNumber
    let n := Fintype.card V
    (D + 2) ^ 2 * i ≤ (D ^ 2 + 4) * n := by
  exact IndependentDominationCKKO.boundEven G hIso hEven

theorem independentDominationOdd (hIso : 0 < G.minDegree) (hOdd : Odd G.maxDegree) :
    let D := G.maxDegree
    let i := G.indepDominationNumber
    let n := Fintype.card V
    (D + 1) * (D + 3) * i ≤ (D ^ 2 + 3) * n := by
  exact IndependentDominationCKKO.boundOdd G hIso hOdd

end Arxiv.«2107.00295»
