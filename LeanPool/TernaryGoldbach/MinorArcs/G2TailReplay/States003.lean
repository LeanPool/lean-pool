/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.G2TailNumCore
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Denominators
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Trie016
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Trie019
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Trie021
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Trie024

/-! # Checkpoints of the rounded Möbius tail walk -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.G2TailNum

/-- Complete tail-walk state after processing index `6000`. -/
def state06000 : SV :=
  ⟨3166296636706, 3165823716275, 814938361619001515691252, 814938470296936154427411,
    tailBranch75814, tailDenominators05900 ++ tailDenominators05800 ++ tailDenominators05700 ++
    tailDenominators05600 ++ tailDenominators05500 ++ tailDenominators05400 ++
    tailDenominators05300 ++ tailDenominators05200 ++ tailDenominators05100 ++
    tailDenominators05000 ++ tailDenominators04900 ++ tailDenominators04800 ++
    tailDenominators04700 ++ tailDenominators04600 ++ tailDenominators04500 ++
    tailDenominators04400 ++ tailDenominators04300 ++ tailDenominators04200 ++
    tailDenominators04100 ++ tailDenominators04000 ++ tailDenominators03900 ++
    tailDenominators03800 ++ tailDenominators03700 ++ tailDenominators03600 ++
    tailDenominators03500 ++ tailDenominators03400 ++ tailDenominators03300 ++
    tailDenominators03200 ++ tailDenominators03100 ++ tailDenominators03000 ++
    tailDenominators02900 ++ tailDenominators02800 ++ tailDenominators02700 ++
    tailDenominators02600 ++ tailDenominators02500 ++ tailDenominators02400 ++
    tailDenominators02300 ++ tailDenominators02200 ++ tailDenominators02100 ++
    tailDenominators02000 ++ tailDenominators01900 ++ tailDenominators01800 ++
    tailDenominators01700 ++ tailDenominators01600 ++ tailDenominators01500 ++
    tailDenominators01400 ++ tailDenominators01300 ++ tailDenominators01200 ++
    tailDenominators01100 ++ tailDenominators01000 ++ tailDenominators00900 ++
    tailDenominators00800 ++ tailDenominators00700 ++ tailDenominators00600 ++
    tailDenominators00500 ++ tailDenominators00400 ++ tailDenominators00300 ++
    tailDenominators00200 ++ tailDenominators00100 ++ tailDenominators00000⟩

/-- Complete tail-walk state after processing index `6500`. -/
def state06500 : SV :=
  ⟨3189503598917, 3191614201418, 814938608059671674057577, 814938716740467306964811,
    tailBranch82814, tailDenominators06400 ++ tailDenominators06300 ++ tailDenominators06200 ++
    tailDenominators06100 ++ tailDenominators06000 ++ tailDenominators05900 ++
    tailDenominators05800 ++ tailDenominators05700 ++ tailDenominators05600 ++
    tailDenominators05500 ++ tailDenominators05400 ++ tailDenominators05300 ++
    tailDenominators05200 ++ tailDenominators05100 ++ tailDenominators05000 ++
    tailDenominators04900 ++ tailDenominators04800 ++ tailDenominators04700 ++
    tailDenominators04600 ++ tailDenominators04500 ++ tailDenominators04400 ++
    tailDenominators04300 ++ tailDenominators04200 ++ tailDenominators04100 ++
    tailDenominators04000 ++ tailDenominators03900 ++ tailDenominators03800 ++
    tailDenominators03700 ++ tailDenominators03600 ++ tailDenominators03500 ++
    tailDenominators03400 ++ tailDenominators03300 ++ tailDenominators03200 ++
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

/-- Complete tail-walk state after processing index `7000`. -/
def state07000 : SV :=
  ⟨3211317672488, 3214720632461, 814938986541915532343240, 814939095227123222793963,
    tailBranch89814, tailDenominators06900 ++ tailDenominators06800 ++ tailDenominators06700 ++
    tailDenominators06600 ++ tailDenominators06500 ++ tailDenominators06400 ++
    tailDenominators06300 ++ tailDenominators06200 ++ tailDenominators06100 ++
    tailDenominators06000 ++ tailDenominators05900 ++ tailDenominators05800 ++
    tailDenominators05700 ++ tailDenominators05600 ++ tailDenominators05500 ++
    tailDenominators05400 ++ tailDenominators05300 ++ tailDenominators05200 ++
    tailDenominators05100 ++ tailDenominators05000 ++ tailDenominators04900 ++
    tailDenominators04800 ++ tailDenominators04700 ++ tailDenominators04600 ++
    tailDenominators04500 ++ tailDenominators04400 ++ tailDenominators04300 ++
    tailDenominators04200 ++ tailDenominators04100 ++ tailDenominators04000 ++
    tailDenominators03900 ++ tailDenominators03800 ++ tailDenominators03700 ++
    tailDenominators03600 ++ tailDenominators03500 ++ tailDenominators03400 ++
    tailDenominators03300 ++ tailDenominators03200 ++ tailDenominators03100 ++
    tailDenominators03000 ++ tailDenominators02900 ++ tailDenominators02800 ++
    tailDenominators02700 ++ tailDenominators02600 ++ tailDenominators02500 ++
    tailDenominators02400 ++ tailDenominators02300 ++ tailDenominators02200 ++
    tailDenominators02100 ++ tailDenominators02000 ++ tailDenominators01900 ++
    tailDenominators01800 ++ tailDenominators01700 ++ tailDenominators01600 ++
    tailDenominators01500 ++ tailDenominators01400 ++ tailDenominators01300 ++
    tailDenominators01200 ++ tailDenominators01100 ++ tailDenominators01000 ++
    tailDenominators00900 ++ tailDenominators00800 ++ tailDenominators00700 ++
    tailDenominators00600 ++ tailDenominators00500 ++ tailDenominators00400 ++
    tailDenominators00300 ++ tailDenominators00200 ++ tailDenominators00100 ++
    tailDenominators00000⟩

/-- Complete tail-walk state after processing index `7500`. -/
def state07500 : SV :=
  ⟨3235202335576, 3233048357078, 814939244701635084015028, 814939353390035406545884,
    tailBranch96814, tailDenominators07400 ++ tailDenominators07300 ++ tailDenominators07200 ++
    tailDenominators07100 ++ tailDenominators07000 ++ tailDenominators06900 ++
    tailDenominators06800 ++ tailDenominators06700 ++ tailDenominators06600 ++
    tailDenominators06500 ++ tailDenominators06400 ++ tailDenominators06300 ++
    tailDenominators06200 ++ tailDenominators06100 ++ tailDenominators06000 ++
    tailDenominators05900 ++ tailDenominators05800 ++ tailDenominators05700 ++
    tailDenominators05600 ++ tailDenominators05500 ++ tailDenominators05400 ++
    tailDenominators05300 ++ tailDenominators05200 ++ tailDenominators05100 ++
    tailDenominators05000 ++ tailDenominators04900 ++ tailDenominators04800 ++
    tailDenominators04700 ++ tailDenominators04600 ++ tailDenominators04500 ++
    tailDenominators04400 ++ tailDenominators04300 ++ tailDenominators04200 ++
    tailDenominators04100 ++ tailDenominators04000 ++ tailDenominators03900 ++
    tailDenominators03800 ++ tailDenominators03700 ++ tailDenominators03600 ++
    tailDenominators03500 ++ tailDenominators03400 ++ tailDenominators03300 ++
    tailDenominators03200 ++ tailDenominators03100 ++ tailDenominators03000 ++
    tailDenominators02900 ++ tailDenominators02800 ++ tailDenominators02700 ++
    tailDenominators02600 ++ tailDenominators02500 ++ tailDenominators02400 ++
    tailDenominators02300 ++ tailDenominators02200 ++ tailDenominators02100 ++
    tailDenominators02000 ++ tailDenominators01900 ++ tailDenominators01800 ++
    tailDenominators01700 ++ tailDenominators01600 ++ tailDenominators01500 ++
    tailDenominators01400 ++ tailDenominators01300 ++ tailDenominators01200 ++
    tailDenominators01100 ++ tailDenominators01000 ++ tailDenominators00900 ++
    tailDenominators00800 ++ tailDenominators00700 ++ tailDenominators00600 ++
    tailDenominators00500 ++ tailDenominators00400 ++ tailDenominators00300 ++
    tailDenominators00200 ++ tailDenominators00100 ++ tailDenominators00000⟩

end TernaryGoldbach.MinorArcs.G2TailNum
