/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.G2TailNumCore
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Denominators
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Trie001
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Trie003
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Trie004
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Trie005

/-! # Checkpoints of the rounded Möbius tail walk -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.G2TailNum

/-- Complete tail-walk state after processing index `2000`. -/
def state02000 : SV :=
  ⟨2833569654830, 2830250099383, 814927685558784073506630, 814927794200035866053353,
    tailBranch21964, tailDenominators01900 ++ tailDenominators01800 ++ tailDenominators01700 ++
    tailDenominators01600 ++ tailDenominators01500 ++ tailDenominators01400 ++
    tailDenominators01300 ++ tailDenominators01200 ++ tailDenominators01100 ++
    tailDenominators01000 ++ tailDenominators00900 ++ tailDenominators00800 ++
    tailDenominators00700 ++ tailDenominators00600 ++ tailDenominators00500 ++
    tailDenominators00400 ++ tailDenominators00300 ++ tailDenominators00200 ++
    tailDenominators00100 ++ tailDenominators00000⟩

/-- Complete tail-walk state after processing index `2500`. -/
def state02500 : SV :=
  ⟨2900816683602, 2900353425561, 814929802743470773345929, 814929911389872715779101,
    tailBranch28409, tailDenominators02400 ++ tailDenominators02300 ++ tailDenominators02200 ++
    tailDenominators02100 ++ tailDenominators02000 ++ tailDenominators01900 ++
    tailDenominators01800 ++ tailDenominators01700 ++ tailDenominators01600 ++
    tailDenominators01500 ++ tailDenominators01400 ++ tailDenominators01300 ++
    tailDenominators01200 ++ tailDenominators01100 ++ tailDenominators01000 ++
    tailDenominators00900 ++ tailDenominators00800 ++ tailDenominators00700 ++
    tailDenominators00600 ++ tailDenominators00500 ++ tailDenominators00400 ++
    tailDenominators00300 ++ tailDenominators00200 ++ tailDenominators00100 ++
    tailDenominators00000⟩

/-- Complete tail-walk state after processing index `3000`. -/
def state03000 : SV :=
  ⟨2954597696219, 2956257351138, 814933560944859459561112, 814933669599352615021456,
    tailBranch34909, tailDenominators02900 ++ tailDenominators02800 ++ tailDenominators02700 ++
    tailDenominators02600 ++ tailDenominators02500 ++ tailDenominators02400 ++
    tailDenominators02300 ++ tailDenominators02200 ++ tailDenominators02100 ++
    tailDenominators02000 ++ tailDenominators01900 ++ tailDenominators01800 ++
    tailDenominators01700 ++ tailDenominators01600 ++ tailDenominators01500 ++
    tailDenominators01400 ++ tailDenominators01300 ++ tailDenominators01200 ++
    tailDenominators01100 ++ tailDenominators01000 ++ tailDenominators00900 ++
    tailDenominators00800 ++ tailDenominators00700 ++ tailDenominators00600 ++
    tailDenominators00500 ++ tailDenominators00400 ++ tailDenominators00300 ++
    tailDenominators00200 ++ tailDenominators00100 ++ tailDenominators00000⟩

/-- Complete tail-walk state after processing index `3500`. -/
def state03500 : SV :=
  ⟨3005013399086, 3000813270286, 814936306018606584981968, 814936414680781277483854,
    tailBranch41409, tailDenominators03400 ++ tailDenominators03300 ++ tailDenominators03200 ++
    tailDenominators03100 ++ tailDenominators03000 ++ tailDenominators02900 ++
    tailDenominators02800 ++ tailDenominators02700 ++ tailDenominators02600 ++
    tailDenominators02500 ++ tailDenominators02400 ++ tailDenominators02300 ++
    tailDenominators02200 ++ tailDenominators02100 ++ tailDenominators02000 ++
    tailDenominators01900 ++ tailDenominators01800 ++ tailDenominators01700 ++
    tailDenominators01600 ++ tailDenominators01500 ++ tailDenominators01400 ++
    tailDenominators01300 ++ tailDenominators01200 ++ tailDenominators01100 ++
    tailDenominators01000 ++ tailDenominators00900 ++ tailDenominators00800 ++
    tailDenominators00700 ++ tailDenominators00600 ++ tailDenominators00500 ++
    tailDenominators00400 ++ tailDenominators00300 ++ tailDenominators00200 ++
    tailDenominators00100 ++ tailDenominators00000⟩

end TernaryGoldbach.MinorArcs.G2TailNum
