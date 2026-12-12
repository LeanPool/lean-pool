/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.G2TailNumCore
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Denominators
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Trie000
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Trie001

/-! # Checkpoints of the rounded Möbius tail walk -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.G2TailNum

/-- Complete tail-walk state after processing index `0`. -/
def state00000 : SV := ⟨0, 0, 0, 0, .nil, []⟩

/-- Complete tail-walk state after processing index `500`. -/
def state00500 : SV :=
  ⟨2407667944380, 2416188800927, 814883173711799354720346, 814883282329765026795261,
    tailBranch4498, tailDenominators00400 ++ tailDenominators00300 ++ tailDenominators00200 ++
    tailDenominators00100 ++ tailDenominators00000⟩

/-- Complete tail-walk state after processing index `1000`. -/
def state01000 : SV :=
  ⟨2623402499216, 2618990629438, 814914110755325282916613, 814914219382812598226107,
    tailBranch9987, tailDenominators00900 ++ tailDenominators00800 ++ tailDenominators00700 ++
    tailDenominators00600 ++ tailDenominators00500 ++ tailDenominators00400 ++
    tailDenominators00300 ++ tailDenominators00200 ++ tailDenominators00100 ++
    tailDenominators00000⟩

/-- Complete tail-walk state after processing index `1500`. -/
def state01500 : SV :=
  ⟨2745441236173, 2745741524516, 814924020600730569568979, 814924129236230744794749,
    tailBranch15964, tailDenominators01400 ++ tailDenominators01300 ++ tailDenominators01200 ++
    tailDenominators01100 ++ tailDenominators01000 ++ tailDenominators00900 ++
    tailDenominators00800 ++ tailDenominators00700 ++ tailDenominators00600 ++
    tailDenominators00500 ++ tailDenominators00400 ++ tailDenominators00300 ++
    tailDenominators00200 ++ tailDenominators00100 ++ tailDenominators00000⟩

end TernaryGoldbach.MinorArcs.G2TailNum
