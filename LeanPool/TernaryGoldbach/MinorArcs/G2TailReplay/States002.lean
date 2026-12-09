/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.G2TailNumCore
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Denominators
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Trie006
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Trie009
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Trie011
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Trie014

/-! # Checkpoints of the rounded Möbius tail walk -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.G2TailNum

/-- Complete tail-walk state after processing index `4000`. -/
def state04000 : SV :=
  ⟨3042257380990, 3043908473603, 814936817672852494913120, 814936926338414803212205,
    tailBranch47909, tailDenominators03900 ++ tailDenominators03800 ++ tailDenominators03700 ++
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

/-- Complete tail-walk state after processing index `4500`. -/
def state04500 : SV :=
  ⟨3078473223986, 3079080021764, 814937511816239908467740, 814937620486302383289977,
    tailBranch54814, tailDenominators04400 ++ tailDenominators04300 ++ tailDenominators04200 ++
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

/-- Complete tail-walk state after processing index `5000`. -/
def state05000 : SV :=
  ⟨3111413092929, 3110634875454, 814937987287357717938353, 814938095960704868524481,
    tailBranch61814, tailDenominators04900 ++ tailDenominators04800 ++ tailDenominators04700 ++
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

/-- Complete tail-walk state after processing index `5500`. -/
def state05500 : SV :=
  ⟨3140724797107, 3138497148214, 814938125856541585301744, 814938234531678336590886,
    tailBranch68814, tailDenominators05400 ++ tailDenominators05300 ++ tailDenominators05200 ++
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

end TernaryGoldbach.MinorArcs.G2TailNum
