/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Trie026
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Trie027
public import LeanPool.TernaryGoldbach.MinorArcs.T2Kernel

/-! # Shared branches of the rounded tail weights -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.G2TailNum

open TernaryGoldbach.MinorArcs.T2K (Tr)

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108114 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31722317537) (Tr.node (17179869184, 30271240218) (Tr.node
    (17179869184, 29609282696) (Tr.node (17179869184, 29450135933) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29505892324) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29970144297) (Tr.node (17179869184, 29478725807) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551434828) .nil .nil) .nil))) tailBranch108113

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108115 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch104421 tailBranch108114

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108128 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30661294371) (Tr.node (17179869184, 29769250713) (Tr.node
    (17179869184, 29457201937) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524522047) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30094071662) (Tr.node
    (17179869184, 29502142265) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29569269495) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29440583150) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108129 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31720706904) (Tr.node (17179869184, 30270009261) (Tr.node
    (17179869184, 29609239975) (Tr.node (17179869184, 29450135926) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29505873901) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29969866714) (Tr.node (17179869184, 29478682021) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551425103) .nil .nil) .nil))) tailBranch108128

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108130 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch104435 tailBranch108129

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108143 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30656314456) (Tr.node (17179869184, 29769159449) (Tr.node
    (17179869184, 29457187444) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524518621) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30094065992) (Tr.node
    (17179869184, 29502138170) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29569229190) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29440550879) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108144 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31719098863) (Tr.node (17179869184, 30268512353) (Tr.node
    (17179869184, 29609210160) (Tr.node (17179869184, 29450135855) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29505859934) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29969527887) (Tr.node (17179869184, 29478643790) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551410182) .nil .nil) .nil))) tailBranch108143

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108145 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch104449 tailBranch108144

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108158 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30651338930) (Tr.node (17179869184, 29769092083) (Tr.node
    (17179869184, 29457175761) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524517150) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30094065992) (Tr.node
    (17179869184, 29502131865) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29569176883) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29440522133) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108159 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31718497546) (Tr.node (17179869184, 30267282737) (Tr.node
    (17179869184, 29609190931) (Tr.node (17179869184, 29450135848) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29505845969) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29969121769) (Tr.node (17179869184, 29478600017) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551400460) .nil .nil) .nil))) tailBranch108158

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108160 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch104463 tailBranch108159

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108173 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30647217520) (Tr.node (17179869184, 29769000884) (Tr.node
    (17179869184, 29457161272) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524516819) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30094060333) (Tr.node
    (17179869184, 29502125560) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29569136594) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29440493391) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108174 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31718416670) (Tr.node (17179869184, 30266053867) (Tr.node
    (17179869184, 29609179972) (Tr.node (17179869184, 29450135841) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29505835842) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29968783172) (Tr.node (17179869184, 29478561797) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551390741) .nil .nil) .nil))) tailBranch108173

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108175 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch104477 tailBranch108174

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108188 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30643099737) (Tr.node (17179869184, 29768909714) (Tr.node
    (17179869184, 29457146786) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524516488) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30094054676) (Tr.node
    (17179869184, 29502119256) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29569096315) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29440464653) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108189 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31718335924) (Tr.node (17179869184, 30264825743) (Tr.node
    (17179869184, 29609169017) (Tr.node (17179869184, 29450135833) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29505825717) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29968444701) (Tr.node (17179869184, 29478523583) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551381023) .nil .nil) .nil))) tailBranch108188

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108190 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch104491 tailBranch108189

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108203 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30639753085) (Tr.node (17179869184, 29768818573) (Tr.node
    (17179869184, 29457132301) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524516484) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30094054676) (Tr.node
    (17179869184, 29502110269) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29569044052) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29440439233) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108204 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31718255307) (Tr.node (17179869184, 30263837800) (Tr.node
    (17179869184, 29609149809) (Tr.node (17179869184, 29450135763) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29505818813) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29968106357) (Tr.node (17179869184, 29478490542) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551375391) .nil .nil) .nil))) tailBranch108203

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108205 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch104505 tailBranch108204

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108218 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30637096546) (Tr.node (17179869184, 29768727460) (Tr.node
    (17179869184, 29457120623) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524516154) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30094048803) (Tr.node
    (17179869184, 29502103967) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29568978253) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29440410502) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108219 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31718214012) (Tr.node (17179869184, 30262850455) (Tr.node
    (17179869184, 29609130606) (Tr.node (17179869184, 29450135693) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29505811909) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29967829266) (Tr.node (17179869184, 29478452340) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551372736) .nil .nil) .nil))) tailBranch108218

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108220 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch104519 tailBranch108219

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108233 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30635049519) (Tr.node (17179869184, 29768660172) (Tr.node
    (17179869184, 29457111448) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524516150) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30094025564) (Tr.node
    (17179869184, 29502099875) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29568897369) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29440381774) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108234 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31718134091) (Tr.node (17179869184, 30262076688) (Tr.node
    (17179869184, 29609111409) (Tr.node (17179869184, 29450135686) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29505801791) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29967552279) (Tr.node (17179869184, 29478408604) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551371951) .nil .nil) .nil))) tailBranch108233

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108235 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch104533 tailBranch108234

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108248 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30633004288) (Tr.node (17179869184, 29768592904) (Tr.node
    (17179869184, 29457102275) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524516146) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30094002335) (Tr.node
    (17179869184, 29502095783) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29568816505) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29440353050) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108249 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31718054298) (Tr.node (17179869184, 30261303390) (Tr.node
    (17179869184, 29609092216) (Tr.node (17179869184, 29450135678) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29505791674) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29967275395) (Tr.node (17179869184, 29478364874) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551371166) .nil .nil) .nil))) tailBranch108248

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108250 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch104547 tailBranch108249

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108263 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30631487499) (Tr.node (17179869184, 29768501893) (Tr.node
    (17179869184, 29457095302) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524515658) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30093996460) (Tr.node
    (17179869184, 29502093425) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29568750747) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29440320814) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108264 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31718013822) (Tr.node (17179869184, 30260318109) (Tr.node
    (17179869184, 29609062494) (Tr.node (17179869184, 29450135608) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29505784773) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29967053534) (Tr.node (17179869184, 29478326687) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551370381) .nil .nil) .nil))) tailBranch108263

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108265 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch104561 tailBranch108264

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108278 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30630419601) (Tr.node (17179869184, 29768383575) (Tr.node
    (17179869184, 29457086132) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524515170) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30093990588) (Tr.node
    (17179869184, 29502089334) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29568685004) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29440284863) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108279 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31717973411) (Tr.node (17179869184, 30259545625) (Tr.node
    (17179869184, 29609019957) (Tr.node (17179869184, 29450135230) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29505777873) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29966880573) (Tr.node (17179869184, 29478282971) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551370360) .nil .nil) .nil))) tailBranch108278

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108280 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch104575 tailBranch108279

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108293 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30629352638) (Tr.node (17179869184, 29768292613) (Tr.node
    (17179869184, 29457079161) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524514682) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30093990587) (Tr.node
    (17179869184, 29502083039) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29568604204) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29440252634) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108294 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31717894856) (Tr.node (17179869184, 30258959871) (Tr.node
    (17179869184, 29608977430) (Tr.node (17179869184, 29450135160) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29505770975) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29966750402) (Tr.node (17179869184, 29478239261) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551369576) .nil .nil) .nil))) tailBranch108293

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108295 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch104589 tailBranch108294

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108308 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30628286606) (Tr.node (17179869184, 29768201679) (Tr.node
    (17179869184, 29457072191) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524514194) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30093990586) (Tr.node
    (17179869184, 29502076745) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29568523424) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29440220409) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108309 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31717816426) (Tr.node (17179869184, 30258374470) (Tr.node
    (17179869184, 29608934916) (Tr.node (17179869184, 29450135090) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29505764077) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29966620279) (Tr.node (17179869184, 29478195558) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551368792) .nil .nil) .nil))) tailBranch108308

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108310 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch104603 tailBranch108309

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108323 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30627589108) (Tr.node (17179869184, 29768083490) (Tr.node
    (17179869184, 29457063025) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524514190) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30093990585) (Tr.node
    (17179869184, 29502067775) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29568426053) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29440191700) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108324 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31717776812) (Tr.node (17179869184, 30257603624) (Tr.node
    (17179869184, 29608905216) (Tr.node (17179869184, 29450135083) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29505753972) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29966447545) (Tr.node (17179869184, 29478151861) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551368772) .nil .nil) .nil))) tailBranch108323

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108325 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch104617 tailBranch108324

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108338 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30626525290) (Tr.node (17179869184, 29767934497) (Tr.node
    (17179869184, 29457053860) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524513862) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30093985039) (Tr.node
    (17179869184, 29502055656) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29568345308) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29440159483) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108339 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31717319015) (Tr.node (17179869184, 30257018825) (Tr.node
    (17179869184, 29608862728) (Tr.node (17179869184, 29450135013) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29505740048) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29966274876) (Tr.node (17179869184, 29478113699) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551367988) .nil .nil) .nil))) tailBranch108338

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108340 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch104631 tailBranch108339

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108353 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30625828721) (Tr.node (17179869184, 29767785551) (Tr.node
    (17179869184, 29457042200) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524513533) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30093962577) (Tr.node
    (17179869184, 29502046688) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29568247987) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29440123557) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108354 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31715990344) (Tr.node (17179869184, 30256249027) (Tr.node
    (17179869184, 29608833042) (Tr.node (17179869184, 29450134943) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29505721699) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29966144869) (Tr.node (17179869184, 29478070016) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551367968) .nil .nil) .nil))) tailBranch108353

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108355 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch104645 tailBranch108354

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108368 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30625132759) (Tr.node (17179869184, 29767636652) (Tr.node
    (17179869184, 29457030542) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524513205) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30093940125) (Tr.node
    (17179869184, 29502037721) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29568150690) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29440087635) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108369 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31714663761) (Tr.node (17179869184, 30255479693) (Tr.node
    (17179869184, 29608803363) (Tr.node (17179869184, 29450134873) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29505703352) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29966014911) (Tr.node (17179869184, 29478026340) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551367947) .nil .nil) .nil))) tailBranch108368

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108370 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch104659 tailBranch108369

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108383 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30624725672) (Tr.node (17179869184, 29767453453) (Tr.node
    (17179869184, 29457016090) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524511746) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30093889449) (Tr.node
    (17179869184, 29502025609) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29568053415) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29440055428) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108384 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31713339258) (Tr.node (17179869184, 30254895742) (Tr.node
    (17179869184, 29608760917) (Tr.node (17179869184, 29450134496) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29505689435) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29965921520) (Tr.node (17179869184, 29477976773) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551367590) .nil .nil) .nil))) tailBranch108383

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108385 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch104673 tailBranch108384

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108398 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30624318938) (Tr.node (17179869184, 29767232428) (Tr.node
    (17179869184, 29457004435) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524511418) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30093799257) (Tr.node
    (17179869184, 29502009880) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29567972735) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29440019516) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108399 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31712881308) (Tr.node (17179869184, 30254127453) (Tr.node
    (17179869184, 29608731251) (Tr.node (17179869184, 29450133566) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29505671096) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29965858650) (Tr.node (17179869184, 29477933108) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551367234) .nil .nil) .nil))) tailBranch108398

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108400 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch104687 tailBranch108399

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108413 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30623625355) (Tr.node (17179869184, 29766970055) (Tr.node
    (17179869184, 29456989987) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524511089) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30093709107) (Tr.node
    (17179869184, 29501990065) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29567907091) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29439987317) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108414 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31712424074) (Tr.node (17179869184, 30253149844) (Tr.node
    (17179869184, 29608712078) (Tr.node (17179869184, 29450133189) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29505647727) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29965820264) (Tr.node (17179869184, 29477894970) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551367213) .nil .nil) .nil))) tailBranch108413

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41802317817)`. -/
def tailBranch108415 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41802317817) tailBranch104701 tailBranch108414

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108428 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30622932374) (Tr.node (17179869184, 29766707765) (Tr.node
    (17179869184, 29456975542) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524510761) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30093618997) (Tr.node
    (17179869184, 29501970253) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29567841463) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29439955121) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108429 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31711967553) (Tr.node (17179869184, 30252172824) (Tr.node
    (17179869184, 29608692910) (Tr.node (17179869184, 29450132811) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29505624363) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29965781892) (Tr.node (17179869184, 29477856838) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551367193) .nil .nil) .nil))) tailBranch108428

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41802171118)`. -/
def tailBranch108430 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41802171118) tailBranch104715 tailBranch108429

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108443 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30621877805) (Tr.node (17179869184, 29766486922) (Tr.node
    (17179869184, 29456963890) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524509304) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30093478211) (Tr.node
    (17179869184, 29501950445) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29567775851) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29439919222) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108444 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31711925444) (Tr.node (17179869184, 30251196389) (Tr.node
    (17179869184, 29608681945) (Tr.node (17179869184, 29450131882) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29505595365) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29965761972) (Tr.node (17179869184, 29477813195) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551366413) .nil .nil) .nil))) tailBranch108443

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41778980782)`. -/
def tailBranch108445 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41778980782) tailBranch104729 tailBranch108444

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108458 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30621185744) (Tr.node (17179869184, 29766224809) (Tr.node
    (17179869184, 29456954732) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524507847) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30093337490) (Tr.node
    (17179869184, 29501934725) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29567723708) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29439879419) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108459 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31711855860) (Tr.node (17179869184, 30250220541) (Tr.node
    (17179869184, 29608662790) (Tr.node (17179869184, 29450131505) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29505572008) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29965754501) (Tr.node (17179869184, 29477769557) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551366392) .nil .nil) .nil))) tailBranch108458

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41778865018)`. -/
def tailBranch108460 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41778865018) tailBranch104743 tailBranch108459

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108473 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30620779695) (Tr.node (17179869184, 29766004091) (Tr.node
    (17179869184, 29456945576) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524504458) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30093247463) (Tr.node
    (17179869184, 29501919007) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29567683482) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29439843528) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108474 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31711321027) (Tr.node (17179869184, 30249011350) (Tr.node
    (17179869184, 29608651829) (Tr.node (17179869184, 29450131435) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29505553681) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29965747033) (Tr.node (17179869184, 29477731441) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551365613) .nil .nil) .nil))) tailBranch108473

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41749513580)`. -/
def tailBranch108475 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41749513580) tailBranch104757 tailBranch108474

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108488 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30620373998) (Tr.node (17179869184, 29765783442) (Tr.node
    (17179869184, 29456936420) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524501069) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30093157478) (Tr.node
    (17179869184, 29501903292) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29567643267) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29439807641) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108489 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31710787025) (Tr.node (17179869184, 30247802883) (Tr.node
    (17179869184, 29608640872) (Tr.node (17179869184, 29450131365) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29505535356) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29965739567) (Tr.node (17179869184, 29477693330) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551364833) .nil .nil) .nil))) tailBranch108488

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41720383665)`. -/
def tailBranch108490 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41720383665) tailBranch104771 tailBranch108489

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108503 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30620177882) (Tr.node (17179869184, 29765521601) (Tr.node
    (17179869184, 29456927266) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524499612) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30093017002) (Tr.node
    (17179869184, 29501883498) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29567591166) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29439771759) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108504 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31709357193) (Tr.node (17179869184, 30246336724) (Tr.node
    (17179869184, 29608629917) (Tr.node (17179869184, 29450131358) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29505512013) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29965738556) (Tr.node (17179869184, 29477649713) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551362203) .nil .nil) .nil))) tailBranch108503

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41720213760)`. -/
def tailBranch108505 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41720213760) tailBranch104785 tailBranch108504

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108518 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30619773097) (Tr.node (17179869184, 29765301078) (Tr.node
    (17179869184, 29456920303) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524499283) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30092814897) (Tr.node
    (17179869184, 29501859156) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29567539078) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29439739585) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108519 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31706603859) (Tr.node (17179869184, 30244588341) (Tr.node
    (17179869184, 29608618965) (Tr.node (17179869184, 29450131169) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29505488674) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29965738038) (Tr.node (17179869184, 29477611613) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551356632) .nil .nil) .nil))) tailBranch108518

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41699975431)`. -/
def tailBranch108520 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41699975431) tailBranch104799 tailBranch108519

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108533 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30619577172) (Tr.node (17179869184, 29765039413) (Tr.node
    (17179869184, 29456911152) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524497828) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30092540059) (Tr.node
    (17179869184, 29501839368) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29567473582) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29439703712) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108534 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31702103325) (Tr.node (17179869184, 30243123774) (Tr.node
    (17179869184, 29608599846) (Tr.node (17179869184, 29450131162) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29505459714) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29965737520) (Tr.node (17179869184, 29477568010) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551351062) .nil .nil) .nil))) tailBranch108533

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41679886464)`. -/
def tailBranch108535 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41679886464) tailBranch104813 tailBranch108534

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108548 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30619381415) (Tr.node (17179869184, 29764777831) (Tr.node
    (17179869184, 29456902001) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524496372) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30092265347) (Tr.node
    (17179869184, 29501819583) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29567408102) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29439667843) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108549 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31697609731) (Tr.node (17179869184, 30241660084) (Tr.node
    (17179869184, 29608580731) (Tr.node (17179869184, 29450131155) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29505430758) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29965737002) (Tr.node (17179869184, 29477524414) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551345494) .nil .nil) .nil))) tailBranch108548

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41659944670)`. -/
def tailBranch108550 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41659944670) tailBranch104827 tailBranch108549

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108563 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30619185827) (Tr.node (17179869184, 29764557489) (Tr.node
    (17179869184, 29456895041) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524492989) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30092063458) (Tr.node
    (17179869184, 29501803877) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29567327695) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29439635679) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108564 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31694864391) (Tr.node (17179869184, 30240454494) (Tr.node
    (17179869184, 29608561622) (Tr.node (17179869184, 29450131085) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29505401808) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29965731040) (Tr.node (17179869184, 29477474949) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551342865) .nil .nil) .nil))) tailBranch108563

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41659854772)`. -/
def tailBranch108565 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41659854772) tailBranch104841 tailBranch108564

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108578 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30618783069) (Tr.node (17179869184, 29764296082) (Tr.node
    (17179869184, 29456889970) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524491533) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30091789033) (Tr.node
    (17179869184, 29501788174) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29567230837) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29439603519) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108579 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31692123272) (Tr.node (17179869184, 30239249625) (Tr.node
    (17179869184, 29608550677) (Tr.node (17179869184, 29450130709) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29505378482) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29965713711) (Tr.node (17179869184, 29477419246) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551337299) .nil .nil) .nil))) tailBranch108578

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41634890113)`. -/
def tailBranch108580 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41634890113) tailBranch104855 tailBranch108579

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108593 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30618099667) (Tr.node (17179869184, 29764034757) (Tr.node
    (17179869184, 29456886490) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524488152) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30091514733) (Tr.node
    (17179869184, 29501776077) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29567134002) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29439567664) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108594 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31687656353) (Tr.node (17179869184, 30238045474) (Tr.node
    (17179869184, 29608531580) (Tr.node (17179869184, 29450130639) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29505349543) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29965679107) (Tr.node (17179869184, 29477363551) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551327710) .nil .nil) .nil))) tailBranch108593

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41542236021)`. -/
def tailBranch108595 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41542236021) tailBranch104869 tailBranch108594

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108608 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30617416852) (Tr.node (17179869184, 29763773513) (Tr.node
    (17179869184, 29456883011) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524484771) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30091240558) (Tr.node
    (17179869184, 29501763983) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29567037191) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29439531813) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108609 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31683196280) (Tr.node (17179869184, 30236842042) (Tr.node
    (17179869184, 29608512489) (Tr.node (17179869184, 29450130569) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29505320608) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29965644516) (Tr.node (17179869184, 29477307864) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551318124) .nil .nil) .nil))) tailBranch108608

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41450241394)`. -/
def tailBranch108610 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41450241394) tailBranch104883 tailBranch108609

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108623 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30617014712) (Tr.node (17179869184, 29763512351) (Tr.node
    (17179869184, 29456880824) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524483316) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30090882975) (Tr.node
    (17179869184, 29501748288) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29566956848) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29439492068) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108624 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31676605189) (Tr.node (17179869184, 30235383356) (Tr.node
    (17179869184, 29608493402) (Tr.node (17179869184, 29450130499) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29505285460) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29965627196) (Tr.node (17179869184, 29477258426) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551303431) .nil .nil) .nil))) tailBranch108623

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41425154676)`. -/
def tailBranch108625 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41425154676) tailBranch104897 tailBranch108624

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108638 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30616333340) (Tr.node (17179869184, 29763206730) (Tr.node
    (17179869184, 29456877345) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524482986) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30090431013) (Tr.node
    (17179869184, 29501728527) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29566860086) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29439452328) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108639 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31667476680) (Tr.node (17179869184, 30234181213) (Tr.node
    (17179869184, 29608474321) (Tr.node (17179869184, 29450130492) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29505243496) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29965592639) (Tr.node (17179869184, 29477214861) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551288742) .nil .nil) .nil))) tailBranch108638

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41424914378)`. -/
def tailBranch108640 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41424914378) tailBranch104911 tailBranch108639

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108653 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30615931680) (Tr.node (17179869184, 29762853189) (Tr.node
    (17179869184, 29456872280) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524481532) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30089873735) (Tr.node
    (17179869184, 29501704232) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29566763347) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29439408496) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108654 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31660902133) (Tr.node (17179869184, 30233210559) (Tr.node
    (17179869184, 29608444859) (Tr.node (17179869184, 29450130422) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29505201539) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29965534968) (Tr.node (17179869184, 29477176799) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551279160) .nil .nil) .nil))) tailBranch108653

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41409190848)`. -/
def tailBranch108655 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41409190848) tailBranch104925 tailBranch108654

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108668 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30615530365) (Tr.node (17179869184, 29762499759) (Tr.node
    (17179869184, 29456867214) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524480078) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30089316710) (Tr.node
    (17179869184, 29501679940) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29566666630) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29439364668) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108669 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31654337600) (Tr.node (17179869184, 30232240483) (Tr.node
    (17179869184, 29608415405) (Tr.node (17179869184, 29450130352) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29505159589) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29965477318) (Tr.node (17179869184, 29477138741) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551269579) .nil .nil) .nil))) tailBranch108668

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41393576131)`. -/
def tailBranch108670 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41393576131) tailBranch104939 tailBranch108669

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108683 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30615334664) (Tr.node (17179869184, 29762194394) (Tr.node
    (17179869184, 29456860265) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524478624) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30088865276) (Tr.node
    (17179869184, 29501660187) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29566551995) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29439324942) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108684 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31647783051) (Tr.node (17179869184, 30231270984) (Tr.node
    (17179869184, 29608373338) (Tr.node (17179869184, 29450130282) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29505110229) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29965442784) (Tr.node (17179869184, 29477105811) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551260001) .nil .nil) .nil))) tailBranch108683

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41324686109)`. -/
def tailBranch108685 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41324686109) tailBranch104953 tailBranch108684

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108698 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30615139130) (Tr.node (17179869184, 29761841199) (Tr.node
    (17179869184, 29456851134) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524475250) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30088308810) (Tr.node
    (17179869184, 29501644501) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29566455320) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29439289113) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108699 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31638722455) (Tr.node (17179869184, 30230302062) (Tr.node
    (17179869184, 29608316426) (Tr.node (17179869184, 29450130275) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29505060876) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29965425464) (Tr.node (17179869184, 29477067766) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551245328) .nil .nil) .nil))) tailBranch108698

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41166203321)`. -/
def tailBranch108700 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41166203321) tailBranch104967 tailBranch108699

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108713 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30614739254) (Tr.node (17179869184, 29761536010) (Tr.node
    (17179869184, 29456839525) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524469160) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30087636448) (Tr.node
    (17179869184, 29501628818) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29566340743) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29439249397) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108714 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31626760449) (Tr.node (17179869184, 30229333715) (Tr.node
    (17179869184, 29608242439) (Tr.node (17179869184, 29450130088) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29505018946) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29965390963) (Tr.node (17179869184, 29477024238) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551235752) .nil .nil) .nil))) tailBranch108713

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41008795001)`. -/
def tailBranch108715 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41008795001) tailBranch104981 tailBranch108714

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108728 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30614339719) (Tr.node (17179869184, 29761230915) (Tr.node
    (17179869184, 29456827918) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524463070) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30086964391) (Tr.node
    (17179869184, 29501613137) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29566226193) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29439209685) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108729 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31614816553) (Tr.node (17179869184, 30228365942) (Tr.node
    (17179869184, 29608168472) (Tr.node (17179869184, 29450129901) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29504977023) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29965356474) (Tr.node (17179869184, 29476980716) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551226179) .nil .nil) .nil))) tailBranch108728

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40852446677)`. -/
def tailBranch108730 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40852446677) tailBranch104995 tailBranch108729

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108743 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30613664552) (Tr.node (17179869184, 29760970269) (Tr.node
    (17179869184, 29456816312) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524453472) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30086292641) (Tr.node
    (17179869184, 29501593398) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29566092241) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29439165886) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108744 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31599589773) (Tr.node (17179869184, 30227603508) (Tr.node
    (17179869184, 29608075214) (Tr.node (17179869184, 29450129894) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29504941913) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29965321999) (Tr.node (17179869184, 29476942686) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551211517) .nil .nil) .nil))) tailBranch108743

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40783983280)`. -/
def tailBranch108745 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40783983280) tailBranch105009 tailBranch108744

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108758 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30613265493) (Tr.node (17179869184, 29760709703) (Tr.node
    (17179869184, 29456801934) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524439570) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30085737036) (Tr.node
    (17179869184, 29501569136) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29565937378) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29439126183) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108759 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31587677259) (Tr.node (17179869184, 30226637012) (Tr.node
    (17179869184, 29608001282) (Tr.node (17179869184, 29450129887) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29504906809) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29965264534) (Tr.node (17179869184, 29476899178) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551190690) .nil .nil) .nil))) tailBranch108758

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40715974792)`. -/
def tailBranch108760 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40715974792) tailBranch105023 tailBranch108759

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108773 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30612866774) (Tr.node (17179869184, 29760404921) (Tr.node
    (17179869184, 29456784488) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524429974) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30085065952) (Tr.node
    (17179869184, 29501549403) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29565803483) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29439086485) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108774 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31572501634) (Tr.node (17179869184, 30225875367) (Tr.node
    (17179869184, 29607927369) (Tr.node (17179869184, 29450129700) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29504877911) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29965178264) (Tr.node (17179869184, 29476861159) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551176033) .nil .nil) .nil))) tailBranch108773

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40699045548)`. -/
def tailBranch108775 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40699045548) tailBranch105037 tailBranch108774

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108788 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30612468394) (Tr.node (17179869184, 29760100234) (Tr.node
    (17179869184, 29456767044) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524420380) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30084395172) (Tr.node
    (17179869184, 29501529673) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29565669620) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29439046792) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108789 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31557348848) (Tr.node (17179869184, 30225114173) (Tr.node
    (17179869184, 29607853476) (Tr.node (17179869184, 29450129513) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29504849017) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29965092025) (Tr.node (17179869184, 29476823145) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551161379) .nil .nil) .nil))) tailBranch108788

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40682227316)`. -/
def tailBranch108790 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40682227316) tailBranch105051 tailBranch108789

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108803 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30612273025) (Tr.node (17179869184, 29759795641) (Tr.node
    (17179869184, 29456752671) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524414293) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30083598254) (Tr.node
    (17179869184, 29501514002) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29565555183) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29439003016) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108804 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31538561302) (Tr.node (17179869184, 30224533056) (Tr.node
    (17179869184, 29607796641) (Tr.node (17179869184, 29450129506) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29504825721) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29964971203) (Tr.node (17179869184, 29476790246) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551146729) .nil .nil) .nil))) tailBranch108803

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40665518650)`. -/
def tailBranch108805 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40665518650) tailBranch105065 tailBranch108804

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108818 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30611875523) (Tr.node (17179869184, 29759443460) (Tr.node
    (17179869184, 29456741071) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524408208) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30082928029) (Tr.node
    (17179869184, 29501494279) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29565440773) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29438954958) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108819 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31519801944) (Tr.node (17179869184, 30223952283) (Tr.node
    (17179869184, 29607754621) (Tr.node (17179869184, 29450129319) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29504807421) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29964810011) (Tr.node (17179869184, 29476762093) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551125923) .nil .nil) .nil))) tailBranch108818

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40665510789)`. -/
def tailBranch108820 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40665510789) tailBranch105079 tailBranch108819

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108833 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30611478358) (Tr.node (17179869184, 29759040269) (Tr.node
    (17179869184, 29456726703) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524402124) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30082373435) (Tr.node
    (17179869184, 29501470040) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29565307014) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29438902420) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108834 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31504706915) (Tr.node (17179869184, 30223526973) (Tr.node
    (17179869184, 29607697820) (Tr.node (17179869184, 29450128711) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29504789123) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29964602678) (Tr.node (17179869184, 29476733943) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551097888) .nil .nil) .nil))) tailBranch108833

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40649224561)`. -/
def tailBranch108835 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40649224561) tailBranch105093 tailBranch108834

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108848 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30611081529) (Tr.node (17179869184, 29758637204) (Tr.node
    (17179869184, 29456712336) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524396041) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30081819093) (Tr.node
    (17179869184, 29501445805) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29565173286) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29438849888) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108849 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31489634466) (Tr.node (17179869184, 30223101914) (Tr.node
    (17179869184, 29607641035) (Tr.node (17179869184, 29450128102) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29504770828) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29964395422) (Tr.node (17179869184, 29476705798) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551069859) .nil .nil) .nil))) tailBranch108848

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40633042400)`. -/
def tailBranch108850 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40633042400) tailBranch105107 tailBranch108849

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108863 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30610413030) (Tr.node (17179869184, 29758285319) (Tr.node
    (17179869184, 29456697972) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524386459) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30081265003) (Tr.node
    (17179869184, 29501416592) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29565018719) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29438797362) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108864 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31477809958) (Tr.node (17179869184, 30222522367) (Tr.node
    (17179869184, 29607567265) (Tr.node (17179869184, 29450126830) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29504747552) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29964136303) (Tr.node (17179869184, 29476677657) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551033533) .nil .nil) .nil))) tailBranch108863

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40633023417)`. -/
def tailBranch108865 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40633023417) tailBranch105121 tailBranch108864

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108878 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30609403053) (Tr.node (17179869184, 29757882519) (Tr.node
    (17179869184, 29456683609) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524372588) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30080596156) (Tr.node
    (17179869184, 29501381939) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29564841814) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29438744843) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108879 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31462787564) (Tr.node (17179869184, 30221943162) (Tr.node
    (17179869184, 29607510505) (Tr.node (17179869184, 29450124654) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29504718696) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29963877280) (Tr.node (17179869184, 29476653886) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29550987839) .nil .nil) .nil))) tailBranch108878

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40617240155)`. -/
def tailBranch108880 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40617240155) tailBranch105135 tailBranch108879

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108893 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30608393929) (Tr.node (17179869184, 29757479844) (Tr.node
    (17179869184, 29456666185) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524363009) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30080042518) (Tr.node
    (17179869184, 29501341384) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29564641077) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29438687648) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108894 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31450993776) (Tr.node (17179869184, 30221186012) (Tr.node
    (17179869184, 29607468523) (Tr.node (17179869184, 29450122478) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29504695426) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29963560698) (Tr.node (17179869184, 29476625754) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29550951526) .nil .nil) .nil))) tailBranch108893

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40557026794)`. -/
def tailBranch108895 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40557026794) tailBranch105149 tailBranch108894

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108908 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30607385658) (Tr.node (17179869184, 29757077294) (Tr.node
    (17179869184, 29456648763) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524353432) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30079489130) (Tr.node
    (17179869184, 29501300834) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29564440387) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29438630460) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108909 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31439217526) (Tr.node (17179869184, 30220429309) (Tr.node
    (17179869184, 29607426552) (Tr.node (17179869184, 29450120302) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29504672161) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29963244232) (Tr.node (17179869184, 29476597625) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29550915221) .nil .nil) .nil))) tailBranch108908

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40497188596)`. -/
def tailBranch108910 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40497188596) tailBranch105163 tailBranch108909

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108923 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30605967904) (Tr.node (17179869184, 29756620493) (Tr.node
    (17179869184, 29456634405) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524347351) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30078935993) (Tr.node
    (17179869184, 29501253923) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29564239744) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29438577959) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108924 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31424272116) (Tr.node (17179869184, 30219471356) (Tr.node
    (17179869184, 29607369846) (Tr.node (17179869184, 29450119030) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29504643322) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29962985454) (Tr.node (17179869184, 29476573864) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29550869560) .nil .nil) .nil))) tailBranch108923

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40366305594)`. -/
def tailBranch108925 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40366305594) tailBranch105177 tailBranch108924

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108938 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30604961016) (Tr.node (17179869184, 29756163833) (Tr.node
    (17179869184, 29456622815) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524343976) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30078268520) (Tr.node
    (17179869184, 29501200188) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29564062989) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29438520785) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108939 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31412526345) (Tr.node (17179869184, 30218288731) (Tr.node
    (17179869184, 29607327894) (Tr.node (17179869184, 29450118422) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29504608315) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29962778528) (Tr.node (17179869184, 29476545745) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29550823908) .nil .nil) .nil))) tailBranch108938

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40236228031)`. -/
def tailBranch108940 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40236228031) tailBranch105191 tailBranch108939

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108953 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30603546024) (Tr.node (17179869184, 29755649568) (Tr.node
    (17179869184, 29456613695) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524340602) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30077715834) (Tr.node
    (17179869184, 29501139168) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29563862446) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29438468295) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108954 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31400797962) (Tr.node (17179869184, 30216858093) (Tr.node
    (17179869184, 29607298470) (Tr.node (17179869184, 29450118234) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29504579485) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29962617631) (Tr.node (17179869184, 29476521989) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29550767839) .nil .nil) .nil))) tailBranch108953

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40176788700)`. -/
def tailBranch108955 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40176788700) tailBranch105205 tailBranch108954

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108968 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30602132222) (Tr.node (17179869184, 29755135461) (Tr.node
    (17179869184, 29456604577) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524337228) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30077163397) (Tr.node
    (17179869184, 29501078158) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29563661950) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29438415812) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108969 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31389086916) (Tr.node (17179869184, 30215428296) (Tr.node
    (17179869184, 29607269053) (Tr.node (17179869184, 29450118047) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29504550660) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29962456794) (Tr.node (17179869184, 29476498238) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29550711782) .nil .nil) .nil))) tailBranch108968

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40117710704)`. -/
def tailBranch108970 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40117710704) tailBranch105219 tailBranch108969

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108983 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30601127245) (Tr.node (17179869184, 29754679190) (Tr.node
    (17179869184, 29456597633) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524335767) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30076714744) (Tr.node
    (17179869184, 29501017158) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29563436189) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29438358660) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108984 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31374244597) (Tr.node (17179869184, 30213999339) (Tr.node
    (17179869184, 29607249939) (Tr.node (17179869184, 29450118040) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29504527410) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29962296015) (Tr.node (17179869184, 29476478480) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29550666155) .nil .nil) .nil))) tailBranch108983

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40101156232)`. -/
def tailBranch108985 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40101156232) tailBranch105233 tailBranch108984

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108998 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30600460980) (Tr.node (17179869184, 29754165420) (Tr.node
    (17179869184, 29456592566) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524335430) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30076266294) (Tr.node
    (17179869184, 29500948418) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29563235781) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29438296642) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108999 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31355911345) (Tr.node (17179869184, 30212299763) (Tr.node
    (17179869184, 29607230830) (Tr.node (17179869184, 29450117853) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29504509135) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29962089447) (Tr.node (17179869184, 29476458725) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29550610123) .nil .nil) .nil))) tailBranch108998

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40043117265)`. -/
def tailBranch109000 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40043117265) tailBranch105247 tailBranch108999

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109013 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30600063667) (Tr.node (17179869184, 29753590777) (Tr.node
    (17179869184, 29456587500) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524333970) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30075714704) (Tr.node
    (17179869184, 29500871479) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29563035421) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29438229559) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109014 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31341107820) (Tr.node (17179869184, 30210872332) (Tr.node
    (17179869184, 29607211726) (Tr.node (17179869184, 29450117846) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29504485894) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29961882954) (Tr.node (17179869184, 29476434985) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29550554103) .nil .nil) .nil))) tailBranch109013

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40026588004)`. -/
def tailBranch109015 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40026588004) tailBranch105261 tailBranch109014

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109028 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30599666687) (Tr.node (17179869184, 29753016311) (Tr.node
    (17179869184, 29456582434) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524332510) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30075163362) (Tr.node
    (17179869184, 29500794552) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29562835107) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29438162485) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109029 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31326326049) (Tr.node (17179869184, 30209445738) (Tr.node
    (17179869184, 29607192627) (Tr.node (17179869184, 29450117838) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29504462657) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29961676537) (Tr.node (17179869184, 29476411249) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29550498095) .nil .nil) .nil))) tailBranch109028

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40010156840)`. -/
def tailBranch109030 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40010156840) tailBranch105275 tailBranch109029

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109043 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30599002604) (Tr.node (17179869184, 29752377647) (Tr.node
    (17179869184, 29456578950) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524332173) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30074498428) (Tr.node
    (17179869184, 29500725842) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29562658605) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29438095419) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109044 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31314679295) (Tr.node (17179869184, 30207749483) (Tr.node
    (17179869184, 29607173533) (Tr.node (17179869184, 29450117651) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29504444389) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29961418717) (Tr.node (17179869184, 29476387516) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29550430628) .nil .nil) .nil))) tailBranch109043

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39993822616)`. -/
def tailBranch109045 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39993822616) tailBranch105289 tailBranch109044

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109058 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30598003698) (Tr.node (17179869184, 29751671427) (Tr.node
    (17179869184, 29456576751) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524331835) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30073709385) (Tr.node
    (17179869184, 29500664883) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29562482144) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29438033428) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109059 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31299945668) (Tr.node (17179869184, 30206324410) (Tr.node
    (17179869184, 29607162509) (Tr.node (17179869184, 29450117464) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29504430493) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29961103830) (Tr.node (17179869184, 29476367771) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29550350644) .nil .nil) .nil))) tailBranch109058

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39993471332)`. -/
def tailBranch109060 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39993471332) tailBranch105303 tailBranch109059

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109073 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30597340474) (Tr.node (17179869184, 29751033137) (Tr.node
    (17179869184, 29456573268) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524331833) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30072785746) (Tr.node
    (17179869184, 29500596196) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29562327967) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29437976313) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109074 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31281773356) (Tr.node (17179869184, 30205146637) (Tr.node
    (17179869184, 29607157350) (Tr.node (17179869184, 29450116857) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29504412233) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29960726222) (Tr.node (17179869184, 29476344045) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29550270677) .nil .nil) .nil))) tailBranch109073

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39993122096)`. -/
def tailBranch109075 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39993122096) tailBranch105317 tailBranch109074

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109088 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30596677804) (Tr.node (17179869184, 29750395043) (Tr.node
    (17179869184, 29456569786) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524331831) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30071862524) (Tr.node
    (17179869184, 29500527520) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29562173827) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29437919204) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109089 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31263627592) (Tr.node (17179869184, 30203969553) (Tr.node
    (17179869184, 29607152193) (Tr.node (17179869184, 29450116250) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29504393976) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29960348752) (Tr.node (17179869184, 29476320323) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29550190726) .nil .nil) .nil))) tailBranch109088

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39992774885)`. -/
def tailBranch109090 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39992774885) tailBranch105331 tailBranch109089

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109103 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30596015688) (Tr.node (17179869184, 29749821366) (Tr.node
    (17179869184, 29456564725) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524331494) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30071074430) (Tr.node
    (17179869184, 29500450660) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29562040448) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29437866768) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109104 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31248948902) (Tr.node (17179869184, 30202547282) (Tr.node
    (17179869184, 29607147037) (Tr.node (17179869184, 29450116063) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29504375722) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29960034166) (Tr.node (17179869184, 29476292258) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29550097211) .nil .nil) .nil))) tailBranch109103

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39985154378)`. -/
def tailBranch109105 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39985154378) tailBranch105345 tailBranch109104

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109118 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30595619531) (Tr.node (17179869184, 29749308642) (Tr.node
    (17179869184, 29456557792) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524330038) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30070410670) (Tr.node
    (17179869184, 29500373813) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29561926322) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29437818805) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109119 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31234291593) (Tr.node (17179869184, 30201125843) (Tr.node
    (17179869184, 29607145540) (Tr.node (17179869184, 29450116056) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29504352514) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29959776699) (Tr.node (17179869184, 29476259486) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29550017291) .nil .nil) .nil))) tailBranch109118

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39948286605)`. -/
def tailBranch109120 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39948286605) tailBranch105359 tailBranch109119

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109133 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30595421131) (Tr.node (17179869184, 29748735338) (Tr.node
    (17179869184, 29456548695) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524329701) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30069747209) (Tr.node
    (17179869184, 29500305167) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29561793011) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29437766383) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109134 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31222716910) (Tr.node (17179869184, 30199950549) (Tr.node
    (17179869184, 29607140388) (Tr.node (17179869184, 29450115869) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29504334266) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29959570597) (Tr.node (17179869184, 29476226719) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29549949894) .nil .nil) .nil))) tailBranch109133

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39911628905)`. -/
def tailBranch109135 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39911628905) tailBranch105373 tailBranch109134

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109148 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30595222896) (Tr.node (17179869184, 29748162210) (Tr.node
    (17179869184, 29456539599) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524329364) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30069084046) (Tr.node
    (17179869184, 29500236532) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29561659731) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29437713967) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109149 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31211159038) (Tr.node (17179869184, 30198775942) (Tr.node
    (17179869184, 29607135237) (Tr.node (17179869184, 29450115682) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29504316021) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29959364571) (Tr.node (17179869184, 29476193956) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29549882512) .nil .nil) .nil))) tailBranch109148

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39875178899)`. -/
def tailBranch109150 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39875178899) tailBranch105387 tailBranch109149

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109163 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30594828113) (Tr.node (17179869184, 29747589258) (Tr.node
    (17179869184, 29456532668) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524329362) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30068421181) (Tr.node
    (17179869184, 29500167908) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29561505796) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29437666020) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109164 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31202305316) (Tr.node (17179869184, 30197823596) (Tr.node
    (17179869184, 29607124247) (Tr.node (17179869184, 29450115495) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29504292827) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29959107425) (Tr.node (17179869184, 29476156127) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29549802647) .nil .nil) .nil))) tailBranch109163

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39867422529)`. -/
def tailBranch109165 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39867422529) tailBranch105401 tailBranch109164

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109178 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30594630072) (Tr.node (17179869184, 29747016483) (Tr.node
    (17179869184, 29456523575) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524328912) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30067635089) (Tr.node
    (17179869184, 29500091113) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29561372574) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29437618079) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109179 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31195789645) (Tr.node (17179869184, 30197070004) (Tr.node
    (17179869184, 29607113260) (Tr.node (17179869184, 29450114889) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29504264094) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29958850373) (Tr.node (17179869184, 29476123373) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29549709247) .nil .nil) .nil))) tailBranch109178

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39867236843)`. -/
def tailBranch109180 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39867236843) tailBranch105415 tailBranch109179

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109193 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30594561417) (Tr.node (17179869184, 29746504475) (Tr.node
    (17179869184, 29456516646) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524328910) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30066715394) (Tr.node
    (17179869184, 29500005691) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29561239383) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29437565683) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109194 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31186965145) (Tr.node (17179869184, 30196316851) (Tr.node
    (17179869184, 29607108110) (Tr.node (17179869184, 29450113624) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29504240907) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29958536629) (Tr.node (17179869184, 29476095328) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29549629413) .nil .nil) .nil))) tailBranch109193

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39859665570)`. -/
def tailBranch109195 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39859665570) tailBranch105429 tailBranch109194

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109208 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30594492818) (Tr.node (17179869184, 29745992625) (Tr.node
    (17179869184, 29456509719) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524328908) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30065796113) (Tr.node
    (17179869184, 29499920283) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29561106223) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29437513293) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109209 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31178153388) (Tr.node (17179869184, 30195564136) (Tr.node
    (17179869184, 29607102963) (Tr.node (17179869184, 29450112359) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29504217724) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29958222999) (Tr.node (17179869184, 29476067288) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29549549596) .nil .nil) .nil))) tailBranch109208

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39852136244)`. -/
def tailBranch109210 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39852136244) tailBranch105443 tailBranch109209

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109211 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch109210 tailBranch107290

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109223 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30594486506) (Tr.node (17179869184, 29745538067) (Tr.node
    (17179869184, 29456504661) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524328906) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30064733015) (Tr.node
    (17179869184, 29499834888) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29560952447) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29437456251) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109224 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31169354337) (Tr.node (17179869184, 30194986355) (Tr.node
    (17179869184, 29607091988) (Tr.node (17179869184, 29450110196) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29504199491) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29957847127) (Tr.node (17179869184, 29476034550) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29549482272) .nil .nil) .nil))) tailBranch109223

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39817736109)`. -/
def tailBranch109225 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39817736109) tailBranch105457 tailBranch109224

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109226 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch109225 tailBranch107305

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109238 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30594480199) (Tr.node (17179869184, 29745026549) (Tr.node
    (17179869184, 29456499604) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524328456) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30063814495) (Tr.node
    (17179869184, 29499758138) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29560819344) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29437403873) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109239 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31162866971) (Tr.node (17179869184, 30194560242) (Tr.node
    (17179869184, 29607073010) (Tr.node (17179869184, 29450106896) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29504181260) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29957403432) (Tr.node (17179869184, 29475996753) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29549426372) .nil .nil) .nil))) tailBranch109238

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39737595750)`. -/
def tailBranch109240 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39737595750) tailBranch105471 tailBranch109239

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109241 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch109240 tailBranch107320

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109253 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30594469689) (Tr.node (17179869184, 29744454749) (Tr.node
    (17179869184, 29456496123) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524326779) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30062752417) (Tr.node
    (17179869184, 29499681400) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29560705415) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29437351501) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109254 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31158334557) (Tr.node (17179869184, 30194134377) (Tr.node
    (17179869184, 29607043860) (Tr.node (17179869184, 29450102218) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29504158091) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29957027810) (Tr.node (17179869184, 29475964024) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29549359078) .nil .nil) .nil))) tailBranch109253

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39703372985)`. -/
def tailBranch109255 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39703372985) tailBranch105485 tailBranch109254

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109256 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch109255 tailBranch107335

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109268 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30594459188) (Tr.node (17179869184, 29743883125) (Tr.node
    (17179869184, 29456492642) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524325102) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30061690815) (Tr.node
    (17179869184, 29499604674) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29560591512) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29437299136) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109269 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31153808650) (Tr.node (17179869184, 30193708760) (Tr.node
    (17179869184, 29607014717) (Tr.node (17179869184, 29450097542) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29504134926) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29956652325) (Tr.node (17179869184, 29475931300) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29549291798) .nil .nil) .nil))) tailBranch109268

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39669335710)`. -/
def tailBranch109270 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39669335710) tailBranch105499 tailBranch109269

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109271 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch109270 tailBranch107350

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109283 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30594452944) (Tr.node (17179869184, 29743372042) (Tr.node
    (17179869184, 29456489161) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524324653) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30060773405) (Tr.node
    (17179869184, 29499519337) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29560495276) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29437251231) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109284 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31150879658) (Tr.node (17179869184, 30193132604) (Tr.node
    (17179869184, 29606973239) (Tr.node (17179869184, 29450092866) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29504116704) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29956276976) (Tr.node (17179869184, 29475893520) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29549235930) .nil .nil) .nil))) tailBranch109283

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39661549026)`. -/
def tailBranch109285 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39661549026) tailBranch105513 tailBranch109284

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109286 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch109285 tailBranch107365

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109298 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30594446705) (Tr.node (17179869184, 29742861116) (Tr.node
    (17179869184, 29456484108) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524322977) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30059712819) (Tr.node
    (17179869184, 29499442634) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29560415212) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29437207588) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109299 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31149198404) (Tr.node (17179869184, 30192707400) (Tr.node
    (17179869184, 29606944109) (Tr.node (17179869184, 29450088191) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29504093548) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29955963902) (Tr.node (17179869184, 29475850325) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29549168680) .nil .nil) .nil))) tailBranch109298

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39628064923)`. -/
def tailBranch109300 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39628064923) tailBranch105527 tailBranch109299

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109301 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch109300 tailBranch107380

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109313 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30594436291) (Tr.node (17179869184, 29742407276) (Tr.node
    (17179869184, 29456477189) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524319296) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30058796168) (Tr.node
    (17179869184, 29499374102) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29560319025) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29437163950) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109314 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31148418680) (Tr.node (17179869184, 30192132006) (Tr.node
    (17179869184, 29606914986) (Tr.node (17179869184, 29450084892) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29504070396) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29955707418) (Tr.node (17179869184, 29475812557) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29549112832) .nil .nil) .nil))) tailBranch109313

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39620272119)`. -/
def tailBranch109315 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39620272119) tailBranch105541 tailBranch109314

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109316 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch109315 tailBranch107395

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109328 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30594425886) (Tr.node (17179869184, 29741953575) (Tr.node
    (17179869184, 29456470272) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524315616) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30057879927) (Tr.node
    (17179869184, 29499305580) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29560222861) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29437120317) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109329 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31147640070) (Tr.node (17179869184, 30191556947) (Tr.node
    (17179869184, 29606885871) (Tr.node (17179869184, 29450081593) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29504047247) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29955451027) (Tr.node (17179869184, 29475774793) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29549056996) .nil .nil) .nil))) tailBranch109328

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39612520656)`. -/
def tailBranch109330 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39612520656) tailBranch105555 tailBranch109329

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109331 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch109330 tailBranch107410

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109343 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30594419709) (Tr.node (17179869184, 29741443155) (Tr.node
    (17179869184, 29456461198) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524309156) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30057096897) (Tr.node
    (17179869184, 29499244765) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29560142845) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29437076690) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109344 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31145969047) (Tr.node (17179869184, 30190982220) (Tr.node
    (17179869184, 29606856764) (Tr.node (17179869184, 29450079431) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29504029035) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29955138337) (Tr.node (17179869184, 29475737036) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29549001172) .nil .nil) .nil))) tailBranch109343

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39604810097)`. -/
def tailBranch109345 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39604810097) tailBranch105569 tailBranch109344

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109346 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch109345 tailBranch107425

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109358 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30594409351) (Tr.node (17179869184, 29740989716) (Tr.node
    (17179869184, 29456454282) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524302696) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30056436515) (Tr.node
    (17179869184, 29499191194) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29560077489) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29437028816) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109359 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31144300402) (Tr.node (17179869184, 30190557760) (Tr.node
    (17179869184, 29606837808) (Tr.node (17179869184, 29450078165) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29504015165) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29954825762) (Tr.node (17179869184, 29475704336) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29548933986) .nil .nil) .nil))) tailBranch109358

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39572561351)`. -/
def tailBranch109360 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39572561351) tailBranch105583 tailBranch109359

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109361 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch109360 tailBranch107440

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109373 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30594399001) (Tr.node (17179869184, 29740479627) (Tr.node
    (17179869184, 29456449230) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524299018) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30055888244) (Tr.node
    (17179869184, 29499130400) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29560025305) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29436976500) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109374 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31143523055) (Tr.node (17179869184, 30190260704) (Tr.node
    (17179869184, 29606818857) (Tr.node (17179869184, 29450076004) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29504001298) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29954451396) (Tr.node (17179869184, 29475676329) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29548878182) .nil .nil) .nil))) tailBranch109373

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39499450992)`. -/
def tailBranch109375 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39499450992) tailBranch105597 tailBranch109374

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 56167791775)`. -/
def tailBranch109376 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 56167791775) tailBranch109375 tailBranch107455

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109388 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30594388660) (Tr.node (17179869184, 29739969694) (Tr.node
    (17179869184, 29456444180) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524295340) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30055340218) (Tr.node
    (17179869184, 29499069614) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29559973132) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29436924189) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109389 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31142746812) (Tr.node (17179869184, 30189963820) (Tr.node
    (17179869184, 29606799911) (Tr.node (17179869184, 29450073842) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503987434) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29954077167) (Tr.node (17179869184, 29475648326) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29548822390) .nil .nil) .nil))) tailBranch109388

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39426720428)`. -/
def tailBranch109390 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39426720428) tailBranch105611 tailBranch109389

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 55937245030)`. -/
def tailBranch109391 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 55937245030) tailBranch109390 tailBranch107470

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109403 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30594382574) (Tr.node (17179869184, 29739399853) (Tr.node
    (17179869184, 29456437267) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524293664) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30054792436) (Tr.node
    (17179869184, 29499001153) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29559907829) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29436867242) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109404 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31141088249) (Tr.node (17179869184, 30189540256) (Tr.node
    (17179869184, 29606788936) (Tr.node (17179869184, 29450072577) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503973571) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29953635680) (Tr.node (17179869184, 29475620328) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29548776917) .nil .nil) .nil))) tailBranch109403

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39297944429)`. -/
def tailBranch109405 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39297944429) tailBranch105625 tailBranch109404

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 55062831137)`. -/
def tailBranch109406 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 55062831137) tailBranch109405 tailBranch107485

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109418 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30594372280) (Tr.node (17179869184, 29738890215) (Tr.node
    (17179869184, 29456430355) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524293212) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30054346082) (Tr.node
    (17179869184, 29498940386) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29559827928) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29436814944) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109419 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31140313188) (Tr.node (17179869184, 30188967748) (Tr.node
    (17179869184, 29606783767) (Tr.node (17179869184, 29450071970) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503963457) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29953194354) (Tr.node (17179869184, 29475592333) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29548731453) .nil .nil) .nil))) tailBranch109418

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39225713605)`. -/
def tailBranch109420 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39225713605) tailBranch105639 tailBranch109419

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54832648480)`. -/
def tailBranch109421 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54832648480) tailBranch109420 tailBranch107500

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109433 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30594293519) (Tr.node (17179869184, 29738380732) (Tr.node
    (17179869184, 29456421291) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524293210) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30053990704) (Tr.node
    (17179869184, 29498886852) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29559762651) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29436767096) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109434 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31140088464) (Tr.node (17179869184, 30188544593) (Tr.node
    (17179869184, 29606772800) (Tr.node (17179869184, 29450071362) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503956499) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29952680323) (Tr.node (17179869184, 29475559660) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29548675701) .nil .nil) .nil))) tailBranch109433

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39098580488)`. -/
def tailBranch109435 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39098580488) tailBranch105653 tailBranch109434

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54831211280)`. -/
def tailBranch109436 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54831211280) tailBranch109435 tailBranch107515

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109448 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30594214823) (Tr.node (17179869184, 29737871406) (Tr.node
    (17179869184, 29456412228) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524293207) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30053635483) (Tr.node
    (17179869184, 29498833326) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29559697390) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29436719253) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109449 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31139864057) (Tr.node (17179869184, 30188121683) (Tr.node
    (17179869184, 29606761835) (Tr.node (17179869184, 29450070755) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503949543) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29952166479) (Tr.node (17179869184, 29475526992) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29548619960) .nil .nil) .nil))) tailBranch109448

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 38972094362)`. -/
def tailBranch109450 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 38972094362) tailBranch105667 tailBranch109449

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54829795061)`. -/
def tailBranch109451 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54829795061) tailBranch109450 tailBranch107530

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109463 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30594204495) (Tr.node (17179869184, 29737302319) (Tr.node
    (17179869184, 29456405319) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524292879) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30053189811) (Tr.node
    (17179869184, 29498786571) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29559632144) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29436675661) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109464 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31139094279) (Tr.node (17179869184, 30187550351) (Tr.node
    (17179869184, 29606756668) (Tr.node (17179869184, 29450070567) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503945153) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29951725582) (Tr.node (17179869184, 29475489287) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29548564230) .nil .nil) .nil))) tailBranch109463

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 38776825810)`. -/
def tailBranch109465 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 38776825810) tailBranch105681 tailBranch109464

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54621143406)`. -/
def tailBranch109466 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54621143406) tailBranch109465 tailBranch107545

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109478 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30594198569) (Tr.node (17179869184, 29736670197) (Tr.node
    (17179869184, 29456400270) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524291451) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30052643532) (Tr.node
    (17179869184, 29498746127) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29559552328) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29436636121) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109479 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31137456171) (Tr.node (17179869184, 30186979347) (Tr.node
    (17179869184, 29606745712) (Tr.node (17179869184, 29450069960) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503938199) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29951212138) (Tr.node (17179869184, 29475446185) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29548508513) .nil .nil) .nil))) tailBranch109478

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 38582540984)`. -/
def tailBranch109480 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 38582540984) tailBranch105695 tailBranch109479

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54619290608)`. -/
def tailBranch109481 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54619290608) tailBranch109480 tailBranch107560

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109493 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30594133397) (Tr.node (17179869184, 29736101439) (Tr.node
    (17179869184, 29456393363) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524290022) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30052198213) (Tr.node
    (17179869184, 29498699388) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29559487109) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29436592540) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109494 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31135820364) (Tr.node (17179869184, 30186557010) (Tr.node
    (17179869184, 29606726820) (Tr.node (17179869184, 29450069771) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503931247) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29950771535) (Tr.node (17179869184, 29475397328) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29548463088) .nil .nil) .nil))) tailBranch109493

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 38306383649)`. -/
def tailBranch109495 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 38306383649) tailBranch105709 tailBranch109494

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54490319955)`. -/
def tailBranch109496 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54490319955) tailBranch109495 tailBranch107575

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109508 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30594068277) (Tr.node (17179869184, 29735532855) (Tr.node
    (17179869184, 29456386457) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524288594) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30051753093) (Tr.node
    (17179869184, 29498652656) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29559421905) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29436548965) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109509 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31134186854) (Tr.node (17179869184, 30186134916) (Tr.node
    (17179869184, 29606707933) (Tr.node (17179869184, 29450069583) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503924296) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29950331092) (Tr.node (17179869184, 29475348478) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29548417672) .nil .nil) .nil))) tailBranch109508

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 38031603663)`. -/
def tailBranch109510 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 38031603663) tailBranch105723 tailBranch109509

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54363128265)`. -/
def tailBranch109511 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54363128265) tailBranch109510 tailBranch107590

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109523 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30594003211) (Tr.node (17179869184, 29734901353) (Tr.node
    (17179869184, 29456381410) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524285295) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30051207637) (Tr.node
    (17179869184, 29498605932) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29559342153) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29436509438) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109524 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31133418427) (Tr.node (17179869184, 30185713065) (Tr.node
    (17179869184, 29606696981) (Tr.node (17179869184, 29450069575) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503914198) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29949957825) (Tr.node (17179869184, 29475293516) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29548381492) .nil .nil) .nil))) tailBranch109523

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37839467127)`. -/
def tailBranch109525 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37839467127) tailBranch105737 tailBranch109524

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53815961573)`. -/
def tailBranch109526 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53815961573) tailBranch109525 tailBranch107605

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109538 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30593997237) (Tr.node (17179869184, 29734203672) (Tr.node
    (17179869184, 29456374506) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524283868) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30050662423) (Tr.node
    (17179869184, 29498552463) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29559246395) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29436473761) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109539 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31133191629) (Tr.node (17179869184, 30185143650) (Tr.node
    (17179869184, 29606678106) (Tr.node (17179869184, 29450069509) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503900367) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29949646138) (Tr.node (17179869184, 29475238562) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29548336098) .nil .nil) .nil))) tailBranch109538

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37714633271)`. -/
def tailBranch109540 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37714633271) tailBranch105751 tailBranch109539

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53688516837)`. -/
def tailBranch109541 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53688516837) tailBranch109540 tailBranch107620

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109553 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30593987194) (Tr.node (17179869184, 29733506204) (Tr.node
    (17179869184, 29456367603) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524283539) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30050217811) (Tr.node
    (17179869184, 29498505753) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29559166676) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29436441738) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109554 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31132426328) (Tr.node (17179869184, 30184722205) (Tr.node
    (17179869184, 29606667159) (Tr.node (17179869184, 29450069149) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503890271) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29949334564) (Tr.node (17179869184, 29475183616) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29548280449) .nil .nil) .nil))) tailBranch109553

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37642198939)`. -/
def tailBranch109555 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37642198939) tailBranch105765 tailBranch109554

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53562760162)`. -/
def tailBranch109556 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53562760162) tailBranch109555 tailBranch107635

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109568 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30593977158) (Tr.node (17179869184, 29732808948) (Tr.node
    (17179869184, 29456360700) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524283210) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30049773396) (Tr.node
    (17179869184, 29498459049) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29559086976) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29436409718) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109569 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31131662095) (Tr.node (17179869184, 30184301002) (Tr.node
    (17179869184, 29606656214) (Tr.node (17179869184, 29450068789) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503880177) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29949023102) (Tr.node (17179869184, 29475128678) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29548224812) .nil .nil) .nil))) tailBranch109568

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37570118810)`. -/
def tailBranch109570 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37570118810) tailBranch105779 tailBranch109569

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53438647411)`. -/
def tailBranch109571 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53438647411) tailBranch109570 tailBranch107650

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109583 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30593971244) (Tr.node (17179869184, 29732042347) (Tr.node
    (17179869184, 29456351651) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524282881) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30049229002) (Tr.node
    (17179869184, 29498418643) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29558991293) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29436377702) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109584 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31131435188) (Tr.node (17179869184, 30183732751) (Tr.node
    (17179869184, 29606645272) (Tr.node (17179869184, 29450067897) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503866355) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29948650445) (Tr.node (17179869184, 29475079861) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29548179442) .nil .nil) .nil))) tailBranch109583

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37535624757)`. -/
def tailBranch109585 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37535624757) tailBranch105793 tailBranch109584

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53438612564)`. -/
def tailBranch109586 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53438612564) tailBranch109585 tailBranch107665

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109598 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30593961253) (Tr.node (17179869184, 29731345497) (Tr.node
    (17179869184, 29456344751) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524281455) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30048684848) (Tr.node
    (17179869184, 29498378244) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29558895632) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29436342044) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109599 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31131428852) (Tr.node (17179869184, 30182995681) (Tr.node
    (17179869184, 29606626425) (Tr.node (17179869184, 29450067537) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503848222) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29948211158) (Tr.node (17179869184, 29475024939) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29548143289) .nil .nil) .nil))) tailBranch109598

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37524855622)`. -/
def tailBranch109600 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37524855622) tailBranch105807 tailBranch109599

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53320795053)`. -/
def tailBranch109601 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53320795053) tailBranch109600 tailBranch107680

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109613 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30593955371) (Tr.node (17179869184, 29730579385) (Tr.node
    (17179869184, 29456337851) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524278163) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30048240941) (Tr.node
    (17179869184, 29498331565) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29558815980) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29436302549) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109614 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31131203099) (Tr.node (17179869184, 30182068099) (Tr.node
    (17179869184, 29606615487) (Tr.node (17179869184, 29450066644) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503834404) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29947699819) (Tr.node (17179869184, 29474963557) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29548107143) .nil .nil) .nil))) tailBranch109613

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37514138387)`. -/
def tailBranch109615 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37514138387) tailBranch105821 tailBranch109614

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 52853490187)`. -/
def tailBranch109616 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 52853490187) tailBranch109615 tailBranch107695

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109628 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30593949493) (Tr.node (17179869184, 29729813506) (Tr.node
    (17179869184, 29456330952) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524274872) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30047797230) (Tr.node
    (17179869184, 29498284893) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29558736347) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29436263059) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109629 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130977659) (Tr.node (17179869184, 30181141049) (Tr.node
    (17179869184, 29606604552) (Tr.node (17179869184, 29450065753) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503820588) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29947188664) (Tr.node (17179869184, 29474902184) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29548071005) .nil .nil) .nil))) tailBranch109628

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37503472554)`. -/
def tailBranch109630 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37503472554) tailBranch105835 tailBranch109629

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 52391990500)`. -/
def tailBranch109631 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 52391990500) tailBranch109630 tailBranch107710

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109643 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30593943620) (Tr.node (17179869184, 29728975175) (Tr.node
    (17179869184, 29456321909) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524271581) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30047253893) (Tr.node
    (17179869184, 29498231492) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29558671244) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29436219538) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109644 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130971174) (Tr.node (17179869184, 30180405040) (Tr.node
    (17179869184, 29606585724) (Tr.node (17179869184, 29450064861) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503806775) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29946600102) (Tr.node (17179869184, 29474847285) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29548043029) .nil .nil) .nil))) tailBranch109643

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37502930838)`. -/
def tailBranch109645 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37502930838) tailBranch105849 tailBranch109644

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 51936153529)`. -/
def tailBranch109646 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 51936153529) tailBranch109645 tailBranch107725

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109658 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30593933748) (Tr.node (17179869184, 29728209741) (Tr.node
    (17179869184, 29456310433) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524265657) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30046600950) (Tr.node
    (17179869184, 29498178099) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29558619203) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29436171790) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109659 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130964698) (Tr.node (17179869184, 30179669453) (Tr.node
    (17179869184, 29606556877) (Tr.node (17179869184, 29450064501) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503796688) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29945928740) (Tr.node (17179869184, 29474798498) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29548006907) .nil .nil) .nil))) tailBranch109658

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37499798650)`. -/
def tailBranch109660 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37499798650) tailBranch105863 tailBranch109659

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 51815659838)`. -/
def tailBranch109661 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 51815659838) tailBranch109660 tailBranch107740

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109673 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30593927906) (Tr.node (17179869184, 29727444541) (Tr.node
    (17179869184, 29456296235) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524256333) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30045948297) (Tr.node
    (17179869184, 29498117530) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29558578759) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29436119623) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109674 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130867420) (Tr.node (17179869184, 30178744224) (Tr.node
    (17179869184, 29606538057) (Tr.node (17179869184, 29450064435) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503789742) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29945340574) (Tr.node (17179869184, 29474749718) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29547961606) .nil .nil) .nil))) tailBranch109673

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37499279262)`. -/
def tailBranch109675 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37499279262) tailBranch105877 tailBranch109674

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 51375901540)`. -/
def tailBranch109676 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 51375901540) tailBranch109675 tailBranch107755

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109688 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30593922069) (Tr.node (17179869184, 29726679574) (Tr.node
    (17179869184, 29456282038) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524247011) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30045295932) (Tr.node
    (17179869184, 29498056970) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29558538325) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29436067461) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109689 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130770276) (Tr.node (17179869184, 30177819525) (Tr.node
    (17179869184, 29606519242) (Tr.node (17179869184, 29450064370) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503782796) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29944752620) (Tr.node (17179869184, 29474700945) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29547916313) .nil .nil) .nil))) tailBranch109688

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37498762318)`. -/
def tailBranch109690 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37498762318) tailBranch105891 tailBranch109689

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50941347603)`. -/
def tailBranch109691 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50941347603) tailBranch109690 tailBranch107770

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109703 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30593858719) (Tr.node (17179869184, 29725914839) (Tr.node
    (17179869184, 29456267844) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524241089) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30044753417) (Tr.node
    (17179869184, 29497988785) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29558508018) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29436015306) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109704 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130673266) (Tr.node (17179869184, 30176683962) (Tr.node
    (17179869184, 29606490424) (Tr.node (17179869184, 29450064304) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503778406) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29944242252) (Tr.node (17179869184, 29474646081) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29547860811) .nil .nil) .nil))) tailBranch109703

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37495755268)`. -/
def tailBranch109705 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37495755268) tailBranch105905 tailBranch109704

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50819982877)`. -/
def tailBranch109706 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50819982877) tailBranch109705 tailBranch107785

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109718 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30593852870) (Tr.node (17179869184, 29725219520) (Tr.node
    (17179869184, 29456250641) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524231771) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30044101680) (Tr.node
    (17179869184, 29497920611) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29558467604) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29435963157) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109719 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130576390) (Tr.node (17179869184, 30175549048) (Tr.node
    (17179869184, 29606461614) (Tr.node (17179869184, 29450064296) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503775987) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29943654750) (Tr.node (17179869184, 29474597321) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29547794068) .nil .nil) .nil))) tailBranch109718

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37478414075)`. -/
def tailBranch109720 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37478414075) tailBranch105919 tailBranch109719

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50817983282)`. -/
def tailBranch109721 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50817983282) tailBranch109720 tailBranch107800

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109733 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30593789692) (Tr.node (17179869184, 29724455272) (Tr.node
    (17179869184, 29456236451) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524225851) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30043330820) (Tr.node
    (17179869184, 29497844365) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29558427200) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29435906396) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109734 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130570299) (Tr.node (17179869184, 30174625704) (Tr.node
    (17179869184, 29606442809) (Tr.node (17179869184, 29450064110) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503771599) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29943067461) (Tr.node (17179869184, 29474542473) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29547738587) .nil .nil) .nil))) tailBranch109733

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37435224331)`. -/
def tailBranch109735 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37435224331) tailBranch105933 tailBranch109734

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50754478517)`. -/
def tailBranch109736 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50754478517) tailBranch109735 tailBranch107815

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109748 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30593726566) (Tr.node (17179869184, 29723691257) (Tr.node
    (17179869184, 29456222262) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524219933) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30042560300) (Tr.node
    (17179869184, 29497768132) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29558386805) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29435849642) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109749 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130564217) (Tr.node (17179869184, 30173702887) (Tr.node
    (17179869184, 29606424009) (Tr.node (17179869184, 29450063923) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503767212) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29942480383) (Tr.node (17179869184, 29474487634) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29547683117) .nil .nil) .nil))) tailBranch109748

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37392234079)`. -/
def tailBranch109750 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37392234079) tailBranch105947 tailBranch109749

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50691691336)`. -/
def tailBranch109751 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50691691336) tailBranch109750 tailBranch107830

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109763 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30593720688) (Tr.node (17179869184, 29722996531) (Tr.node
    (17179869184, 29456210794) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524214015) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30041909325) (Tr.node
    (17179869184, 29497683380) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29558356520) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29435788083) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109764 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130558143) (Tr.node (17179869184, 30172570167) (Tr.node
    (17179869184, 29606395227) (Tr.node (17179869184, 29450063321) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503764793) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29941810928) (Tr.node (17179869184, 29474426353) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29547627659) .nil .nil) .nil))) tailBranch109763

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37312568161)`. -/
def tailBranch109765 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37312568161) tailBranch105961 tailBranch109764

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50690294537)`. -/
def tailBranch109766 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50690294537) tailBranch109765 tailBranch107845

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109778 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30593714815) (Tr.node (17179869184, 29722233001) (Tr.node
    (17179869184, 29456201757) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524210725) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30041367731) (Tr.node
    (17179869184, 29497607169) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29558316146) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29435726531) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109779 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130342318) (Tr.node (17179869184, 30171648288) (Tr.node
    (17179869184, 29606376434) (Tr.node (17179869184, 29450063135) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503762375) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29941053755) (Tr.node (17179869184, 29474358275) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29547582411) .nil .nil) .nil))) tailBranch109778

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37185493764)`. -/
def tailBranch109780 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37185493764) tailBranch105975 tailBranch109779

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50688913173)`. -/
def tailBranch109781 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50688913173) tailBranch109780 tailBranch107860

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109793 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30593705318) (Tr.node (17179869184, 29721397465) (Tr.node
    (17179869184, 29456190293) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524204810) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30040925381) (Tr.node
    (17179869184, 29497530970) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29558285873) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29435659982) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109794 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130336178) (Tr.node (17179869184, 30170726934) (Tr.node
    (17179869184, 29606347671) (Tr.node (17179869184, 29450062533) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503761343) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29940384751) (Tr.node (17179869184, 29474290206) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29547526978) .nil .nil) .nil))) tailBranch109793

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37000576351)`. -/
def tailBranch109795 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37000576351) tailBranch105989 tailBranch109794

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50631215612)`. -/
def tailBranch109796 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50631215612) tailBranch109795 tailBranch107875

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109808 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30593695829) (Tr.node (17179869184, 29720562182) (Tr.node
    (17179869184, 29456178831) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524198896) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30040483227) (Tr.node
    (17179869184, 29497454783) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29558255606) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29435593441) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109809 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130330046) (Tr.node (17179869184, 30169806104) (Tr.node
    (17179869184, 29606318915) (Tr.node (17179869184, 29450061932) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503760312) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29939715988) (Tr.node (17179869184, 29474222147) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29547471556) .nil .nil) .nil))) tailBranch109808

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 36816497568)`. -/
def tailBranch109810 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 36816497568) tailBranch106003 tailBranch109809

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50574141820)`. -/
def tailBranch109811 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50574141820) tailBranch109810 tailBranch107890

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109823 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30593690012) (Tr.node (17179869184, 29719651741) (Tr.node
    (17179869184, 29456167369) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524192983) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30040130131) (Tr.node
    (17179869184, 29497370090) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29558233981) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29435521709) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109824 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130116079) (Tr.node (17179869184, 30169073802) (Tr.node
    (17179869184, 29606300133) (Tr.node (17179869184, 29450061745) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503757895) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29939047465) (Tr.node (17179869184, 29474154099) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29547404927) .nil .nil) .nil))) tailBranch109823

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 36565069206)`. -/
def tailBranch109825 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 36565069206) tailBranch106017 tailBranch109824

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50318197363)`. -/
def tailBranch109826 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50318197363) tailBranch109825 tailBranch107905

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109838 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30593627679) (Tr.node (17179869184, 29718741577) (Tr.node
    (17179869184, 29456158337) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524183685) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30039856023) (Tr.node
    (17179869184, 29497276442) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29558203730) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29435455183) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109839 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130109882) (Tr.node (17179869184, 30168154133) (Tr.node
    (17179869184, 29606271395) (Tr.node (17179869184, 29450061558) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503753515) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29938291479) (Tr.node (17179869184, 29474078903) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29547349526) .nil .nil) .nil))) tailBranch109838

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 36382363349)`. -/
def tailBranch109840 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 36382363349) tailBranch106031 tailBranch109839

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 49729520818)`. -/
def tailBranch109841 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 49729520818) tailBranch109840 tailBranch107920

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109853 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30593621851) (Tr.node (17179869184, 29717753113) (Tr.node
    (17179869184, 29456146879) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524177774) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30039503274) (Tr.node
    (17179869184, 29497173393) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29558182113) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29435388665) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109854 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130103693) (Tr.node (17179869184, 30167026027) (Tr.node
    (17179869184, 29606242665) (Tr.node (17179869184, 29450060957) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503746592) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29937535764) (Tr.node (17179869184, 29474010873) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29547304315) .nil .nil) .nil))) tailBranch109853

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 36256965421)`. -/
def tailBranch109855 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 36256965421) tailBranch106045 tailBranch109854

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 48682784597)`. -/
def tailBranch109856 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 48682784597) tailBranch109855 tailBranch107935

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109868 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30593616027) (Tr.node (17179869184, 29716764950) (Tr.node
    (17179869184, 29456135423) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524171863) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30039150681) (Tr.node
    (17179869184, 29497070361) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29558160500) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29435322154) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109869 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130097512) (Tr.node (17179869184, 30165898562) (Tr.node
    (17179869184, 29606213942) (Tr.node (17179869184, 29450060356) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503739670) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29936780320) (Tr.node (17179869184, 29473942853) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29547259113) .nil .nil) .nil))) tailBranch109868

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 36132126061)`. -/
def tailBranch109870 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 36132126061) tailBranch106059 tailBranch109869

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 47646895579)`. -/
def tailBranch109871 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 47646895579) tailBranch109870 tailBranch107950

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109883 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30593553982) (Tr.node (17179869184, 29715855567) (Tr.node
    (17179869184, 29456126393) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524162572) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30038876870) (Tr.node
    (17179869184, 29496957485) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29558146068) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29435250459) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109884 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130005929) (Tr.node (17179869184, 30164980234) (Tr.node
    (17179869184, 29606195172) (Tr.node (17179869184, 29450059105) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503735291) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29936112666) (Tr.node (17179869184, 29473881636) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29547213920) .nil .nil) .nil))) tailBranch109883

end TernaryGoldbach.MinorArcs.G2TailNum
