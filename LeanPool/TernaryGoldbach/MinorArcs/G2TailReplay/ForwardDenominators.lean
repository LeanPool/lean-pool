/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.States006

/-! # Denominator blocks in the order used by the outer sum -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.G2TailNum

/-- The fixed-size pieces of the certified denominator list. -/
def denominatorBlocks : List (List ℕ) :=
  [tailDenominators09900, tailDenominators09800, tailDenominators09700, tailDenominators09600,
    tailDenominators09500, tailDenominators09400, tailDenominators09300, tailDenominators09200,
    tailDenominators09100, tailDenominators09000, tailDenominators08900, tailDenominators08800,
    tailDenominators08700, tailDenominators08600, tailDenominators08500, tailDenominators08400,
    tailDenominators08300, tailDenominators08200, tailDenominators08100, tailDenominators08000,
    tailDenominators07900, tailDenominators07800, tailDenominators07700, tailDenominators07600,
    tailDenominators07500, tailDenominators07400, tailDenominators07300, tailDenominators07200,
    tailDenominators07100, tailDenominators07000, tailDenominators06900, tailDenominators06800,
    tailDenominators06700, tailDenominators06600, tailDenominators06500, tailDenominators06400,
    tailDenominators06300, tailDenominators06200, tailDenominators06100, tailDenominators06000,
    tailDenominators05900, tailDenominators05800, tailDenominators05700, tailDenominators05600,
    tailDenominators05500, tailDenominators05400, tailDenominators05300, tailDenominators05200,
    tailDenominators05100, tailDenominators05000, tailDenominators04900, tailDenominators04800,
    tailDenominators04700, tailDenominators04600, tailDenominators04500, tailDenominators04400,
    tailDenominators04300, tailDenominators04200, tailDenominators04100, tailDenominators04000,
    tailDenominators03900, tailDenominators03800, tailDenominators03700, tailDenominators03600,
    tailDenominators03500, tailDenominators03400, tailDenominators03300, tailDenominators03200,
    tailDenominators03100, tailDenominators03000, tailDenominators02900, tailDenominators02800,
    tailDenominators02700, tailDenominators02600, tailDenominators02500, tailDenominators02400,
    tailDenominators02300, tailDenominators02200, tailDenominators02100, tailDenominators02000,
    tailDenominators01900, tailDenominators01800, tailDenominators01700, tailDenominators01600,
    tailDenominators01500, tailDenominators01400, tailDenominators01300, tailDenominators01200,
    tailDenominators01100, tailDenominators01000, tailDenominators00900, tailDenominators00800,
    tailDenominators00700, tailDenominators00600, tailDenominators00500, tailDenominators00400,
    tailDenominators00300, tailDenominators00200, tailDenominators00100, tailDenominators00000]

/-- The denominator list in increasing index order. -/
def tailForwardDenominators : List ℕ := (denominatorBlocks.map List.reverse).reverse.flatten

theorem tailForwardDenominators_eq : state11814.dl.reverse = tailForwardDenominators := by
  have h : state11814.dl = denominatorBlocks.flatten := by
    simp only [state11814, denominatorBlocks, List.flatten_cons, List.flatten_nil,
      List.append_nil, List.append_assoc]
  rw [h, List.reverse_flatten]
  rfl

end TernaryGoldbach.MinorArcs.G2TailNum
