/-
Copyright (c) 2026 Eonwoo Yoo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eonwoo Yoo
-/

/- Modified by Lean Pool contributors for integration. -/
module

/- Declaration excerpts copyright 2025 The Formal Conjectures Authors.
   Licensed under the Apache License, Version 2.0. See LICENSE. -/

public import LeanPool.IndependentDominationCKKO.Main

/-!
# Independent domination in graphs with bounded maximum degree

Source: arxiv:2202.09594v2, doi:10.1016/j.jctb.2022.10.004, url:https://github.com/yooeonwoo/independent-domination-ckko-lean/tree/1a5f1d5928a86473b16ddc08cf84f3cd13dc30d1
Authors: Eonwoo Yoo
Status: verified
Main declarations: `IndependentDominationCKKO.independentDominationEven`,
  `IndependentDominationCKKO.independentDominationOdd`
Tags: graph-theory, domination, combinatorics
MSC: 05C69
-/

@[expose] public section

namespace IndependentDominationCKKO

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem independentDominationEven (hIso : 0 < G.minDegree) (hEven : Even G.maxDegree) :
    let D := G.maxDegree
    let i := G.indepDominationNumber
    let n := Fintype.card V
    (D + 2) ^ 2 * i ≤ (D ^ 2 + 4) * n := by
  exact Arxiv.«2107.00295».independentDominationEven G hIso hEven

theorem independentDominationOdd (hIso : 0 < G.minDegree) (hOdd : Odd G.maxDegree) :
    let D := G.maxDegree
    let i := G.indepDominationNumber
    let n := Fintype.card V
    (D + 1) * (D + 3) * i ≤ (D ^ 2 + 3) * n := by
  exact Arxiv.«2107.00295».independentDominationOdd G hIso hOdd

end IndependentDominationCKKO
