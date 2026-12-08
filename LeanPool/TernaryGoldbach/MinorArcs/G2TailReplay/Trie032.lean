/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Trie028
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Trie029
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Trie030
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Trie031
public import LeanPool.TernaryGoldbach.MinorArcs.T2Kernel

/-! # Shared branches of the rounded tail weights -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.G2TailNum

open TernaryGoldbach.MinorArcs.T2K (Tr)

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31713339258)`. -/
def tailBranch116063 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31713339258) (Tr.node (17179869184, 30254895742) (Tr.node (17179869184,
    29608760917) (Tr.node (17179869184, 29450134496) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29505689435) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29965921520) (Tr.node (17179869184, 29477976773) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551367590) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29409110639) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch116064 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116063 tailBranch108383

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch116065 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch112224 tailBranch116064

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31712881308)`. -/
def tailBranch116078 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31712881308) (Tr.node (17179869184, 30254127453) (Tr.node (17179869184,
    29608731251) (Tr.node (17179869184, 29450133566) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29505671096) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29965858650) (Tr.node (17179869184, 29477933108) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551367234) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29409103304) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch116079 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116078 tailBranch108398

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch116080 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch112239 tailBranch116079

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31712424074)`. -/
def tailBranch116093 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31712424074) (Tr.node (17179869184, 30253149844) (Tr.node (17179869184,
    29608712078) (Tr.node (17179869184, 29450133189) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29505647727) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29965820264) (Tr.node (17179869184, 29477894970) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551367213) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29409097460) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch116094 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116093 tailBranch108413

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41802317817)`. -/
def tailBranch116095 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41802317817) tailBranch112254 tailBranch116094

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31711967553)`. -/
def tailBranch116108 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31711967553) (Tr.node (17179869184, 30252172824) (Tr.node (17179869184,
    29608692910) (Tr.node (17179869184, 29450132811) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29505624363) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29965781892) (Tr.node (17179869184, 29477856838) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551367193) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29409091617) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch116109 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116108 tailBranch108428

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41802171118)`. -/
def tailBranch116110 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41802171118) tailBranch112269 tailBranch116109

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31711925444)`. -/
def tailBranch116123 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31711925444) (Tr.node (17179869184, 30251196389) (Tr.node (17179869184,
    29608681945) (Tr.node (17179869184, 29450131882) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29505595365) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29965761972) (Tr.node (17179869184, 29477813195) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551366413) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29409085775) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch116124 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116123 tailBranch108443

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41778980782)`. -/
def tailBranch116125 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41778980782) tailBranch112284 tailBranch116124

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31711855860)`. -/
def tailBranch116138 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31711855860) (Tr.node (17179869184, 30250220541) (Tr.node (17179869184,
    29608662790) (Tr.node (17179869184, 29450131505) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29505572008) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29965754501) (Tr.node (17179869184, 29477769557) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551366392) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29409081253) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch116139 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116138 tailBranch108458

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41778865018)`. -/
def tailBranch116140 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41778865018) tailBranch112299 tailBranch116139

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31711321027)`. -/
def tailBranch116153 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31711321027) (Tr.node (17179869184, 30249011350) (Tr.node (17179869184,
    29608651829) (Tr.node (17179869184, 29450131435) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29505553681) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29965747033) (Tr.node (17179869184, 29477731441) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551365613) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29409075413) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch116154 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116153 tailBranch108473

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41749513580)`. -/
def tailBranch116155 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41749513580) tailBranch112314 tailBranch116154

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31710787025)`. -/
def tailBranch116168 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31710787025) (Tr.node (17179869184, 30247802883) (Tr.node (17179869184,
    29608640872) (Tr.node (17179869184, 29450131365) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29505535356) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29965739567) (Tr.node (17179869184, 29477693330) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551364833) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29409069572) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch116169 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116168 tailBranch108488

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41720383665)`. -/
def tailBranch116170 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41720383665) tailBranch112329 tailBranch116169

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31709357193)`. -/
def tailBranch116183 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31709357193) (Tr.node (17179869184, 30246336724) (Tr.node (17179869184,
    29608629917) (Tr.node (17179869184, 29450131358) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29505512013) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29965738556) (Tr.node (17179869184, 29477649713) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551362203) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29409065052) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch116184 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116183 tailBranch108503

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41720213760)`. -/
def tailBranch116185 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41720213760) tailBranch112344 tailBranch116184

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31706603859)`. -/
def tailBranch116198 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31706603859) (Tr.node (17179869184, 30244588341) (Tr.node (17179869184,
    29608618965) (Tr.node (17179869184, 29450131169) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29505488674) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29965738038) (Tr.node (17179869184, 29477611613) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551356632) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29409060532) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch116199 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116198 tailBranch108518

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41699975431)`. -/
def tailBranch116200 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41699975431) tailBranch112359 tailBranch116199

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31702103325)`. -/
def tailBranch116213 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31702103325) (Tr.node (17179869184, 30243123774) (Tr.node (17179869184,
    29608599846) (Tr.node (17179869184, 29450131162) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29505459714) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29965737520) (Tr.node (17179869184, 29477568010) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551351062) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29409057163) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch116214 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116213 tailBranch108533

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41679886464)`. -/
def tailBranch116215 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41679886464) tailBranch112374 tailBranch116214

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31697609731)`. -/
def tailBranch116228 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31697609731) (Tr.node (17179869184, 30241660084) (Tr.node (17179869184,
    29608580731) (Tr.node (17179869184, 29450131155) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29505430758) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29965737002) (Tr.node (17179869184, 29477524414) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551345494) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29409053794) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch116229 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116228 tailBranch108548

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41659944670)`. -/
def tailBranch116230 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41659944670) tailBranch112389 tailBranch116229

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31694864391)`. -/
def tailBranch116243 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31694864391) (Tr.node (17179869184, 30240454494) (Tr.node (17179869184,
    29608561622) (Tr.node (17179869184, 29450131085) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29505401808) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29965731040) (Tr.node (17179869184, 29477474949) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551342865) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29409051407) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch116244 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116243 tailBranch108563

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41659854772)`. -/
def tailBranch116245 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41659854772) tailBranch112404 tailBranch116244

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31692123272)`. -/
def tailBranch116258 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31692123272) (Tr.node (17179869184, 30239249625) (Tr.node (17179869184,
    29608550677) (Tr.node (17179869184, 29450130709) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29505378482) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29965713711) (Tr.node (17179869184, 29477419246) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551337299) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29409048039) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch116259 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116258 tailBranch108578

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41634890113)`. -/
def tailBranch116260 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41634890113) tailBranch112419 tailBranch116259

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31687656353)`. -/
def tailBranch116273 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31687656353) (Tr.node (17179869184, 30238045474) (Tr.node (17179869184,
    29608531580) (Tr.node (17179869184, 29450130639) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29505349543) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29965679107) (Tr.node (17179869184, 29477363551) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551327710) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29409043522) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch116274 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116273 tailBranch108593

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41542236021)`. -/
def tailBranch116275 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41542236021) tailBranch112434 tailBranch116274

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31683196280)`. -/
def tailBranch116288 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31683196280) (Tr.node (17179869184, 30236842042) (Tr.node (17179869184,
    29608512489) (Tr.node (17179869184, 29450130569) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29505320608) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29965644516) (Tr.node (17179869184, 29477307864) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551318124) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29409039006) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch116289 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116288 tailBranch108608

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41450241394)`. -/
def tailBranch116290 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41450241394) tailBranch112449 tailBranch116289

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31676605189)`. -/
def tailBranch116303 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31676605189) (Tr.node (17179869184, 30235383356) (Tr.node (17179869184,
    29608493402) (Tr.node (17179869184, 29450130499) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29505285460) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29965627196) (Tr.node (17179869184, 29477258426) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551303431) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29409035639) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch116304 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116303 tailBranch108623

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41425154676)`. -/
def tailBranch116305 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41425154676) tailBranch112464 tailBranch116304

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31667476680)`. -/
def tailBranch116318 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31667476680) (Tr.node (17179869184, 30234181213) (Tr.node (17179869184,
    29608474321) (Tr.node (17179869184, 29450130492) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29505243496) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29965592639) (Tr.node (17179869184, 29477214861) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551288742) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29409031124) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch116319 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116318 tailBranch108638

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41424914378)`. -/
def tailBranch116320 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41424914378) tailBranch112479 tailBranch116319

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31660902133)`. -/
def tailBranch116333 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31660902133) (Tr.node (17179869184, 30233210559) (Tr.node (17179869184,
    29608444859) (Tr.node (17179869184, 29450130422) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29505201539) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29965534968) (Tr.node (17179869184, 29477176799) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551279160) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29409026610) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch116334 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116333 tailBranch108653

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41409190848)`. -/
def tailBranch116335 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41409190848) tailBranch112494 tailBranch116334

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31654337600)`. -/
def tailBranch116348 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31654337600) (Tr.node (17179869184, 30232240483) (Tr.node (17179869184,
    29608415405) (Tr.node (17179869184, 29450130352) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29505159589) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29965477318) (Tr.node (17179869184, 29477138741) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551269579) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29409022096) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch116349 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116348 tailBranch108668

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41393576131)`. -/
def tailBranch116350 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41393576131) tailBranch112509 tailBranch116349

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31647783051)`. -/
def tailBranch116363 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31647783051) (Tr.node (17179869184, 30231270984) (Tr.node (17179869184,
    29608373338) (Tr.node (17179869184, 29450130282) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29505110229) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29965442784) (Tr.node (17179869184, 29477105811) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551260001) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29409018730) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch116364 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116363 tailBranch108683

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41324686109)`. -/
def tailBranch116365 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41324686109) tailBranch112524 tailBranch116364

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31638722455)`. -/
def tailBranch116378 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31638722455) (Tr.node (17179869184, 30230302062) (Tr.node (17179869184,
    29608316426) (Tr.node (17179869184, 29450130275) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29505060876) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29965425464) (Tr.node (17179869184, 29477067766) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551245328) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29409015364) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch116379 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116378 tailBranch108698

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41166203321)`. -/
def tailBranch116380 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41166203321) tailBranch112539 tailBranch116379

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31626760449)`. -/
def tailBranch116393 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31626760449) (Tr.node (17179869184, 30229333715) (Tr.node (17179869184,
    29608242439) (Tr.node (17179869184, 29450130088) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29505018946) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29965390963) (Tr.node (17179869184, 29477024238) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551235752) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29409010852) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch116394 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116393 tailBranch108713

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41008795001)`. -/
def tailBranch116395 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41008795001) tailBranch112554 tailBranch116394

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31614816553)`. -/
def tailBranch116408 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31614816553) (Tr.node (17179869184, 30228365942) (Tr.node (17179869184,
    29608168472) (Tr.node (17179869184, 29450129901) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29504977023) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29965356474) (Tr.node (17179869184, 29476980716) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551226179) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29409006341) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch116409 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116408 tailBranch108728

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40852446677)`. -/
def tailBranch116410 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40852446677) tailBranch112569 tailBranch116409

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31599589773)`. -/
def tailBranch116423 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31599589773) (Tr.node (17179869184, 30227603508) (Tr.node (17179869184,
    29608075214) (Tr.node (17179869184, 29450129894) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29504941913) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29965321999) (Tr.node (17179869184, 29476942686) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551211517) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29409002976) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch116424 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116423 tailBranch108743

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40783983280)`. -/
def tailBranch116425 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40783983280) tailBranch112584 tailBranch116424

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31587677259)`. -/
def tailBranch116438 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31587677259) (Tr.node (17179869184, 30226637012) (Tr.node (17179869184,
    29608001282) (Tr.node (17179869184, 29450129887) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29504906809) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29965264534) (Tr.node (17179869184, 29476899178) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551190690) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29409000590) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch116439 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116438 tailBranch108758

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40715974792)`. -/
def tailBranch116440 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40715974792) tailBranch112599 tailBranch116439

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31572501634)`. -/
def tailBranch116453 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31572501634) (Tr.node (17179869184, 30225875367) (Tr.node (17179869184,
    29607927369) (Tr.node (17179869184, 29450129700) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29504877911) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29965178264) (Tr.node (17179869184, 29476861159) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551176033) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408997227) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch116454 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116453 tailBranch108773

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40699045548)`. -/
def tailBranch116455 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40699045548) tailBranch112614 tailBranch116454

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31557348848)`. -/
def tailBranch116468 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31557348848) (Tr.node (17179869184, 30225114173) (Tr.node (17179869184,
    29607853476) (Tr.node (17179869184, 29450129513) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29504849017) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29965092025) (Tr.node (17179869184, 29476823145) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551161379) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408993863) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch116469 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116468 tailBranch108788

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40682227316)`. -/
def tailBranch116470 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40682227316) tailBranch112629 tailBranch116469

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31538561302)`. -/
def tailBranch116483 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31538561302) (Tr.node (17179869184, 30224533056) (Tr.node (17179869184,
    29607796641) (Tr.node (17179869184, 29450129506) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29504825721) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29964971203) (Tr.node (17179869184, 29476790246) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551146729) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408989355) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch116484 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116483 tailBranch108803

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40665518650)`. -/
def tailBranch116485 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40665518650) tailBranch112644 tailBranch116484

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31519801944)`. -/
def tailBranch116498 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31519801944) (Tr.node (17179869184, 30223952283) (Tr.node (17179869184,
    29607754621) (Tr.node (17179869184, 29450129319) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29504807421) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29964810011) (Tr.node (17179869184, 29476762093) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551125923) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408985992) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch116499 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116498 tailBranch108818

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40665510789)`. -/
def tailBranch116500 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40665510789) tailBranch112659 tailBranch116499

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31504706915)`. -/
def tailBranch116513 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31504706915) (Tr.node (17179869184, 30223526973) (Tr.node (17179869184,
    29607697820) (Tr.node (17179869184, 29450128711) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29504789123) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29964602678) (Tr.node (17179869184, 29476733943) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551097888) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408981485) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch116514 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116513 tailBranch108833

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40649224561)`. -/
def tailBranch116515 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40649224561) tailBranch112674 tailBranch116514

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31489634466)`. -/
def tailBranch116528 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31489634466) (Tr.node (17179869184, 30223101914) (Tr.node (17179869184,
    29607641035) (Tr.node (17179869184, 29450128102) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29504770828) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29964395422) (Tr.node (17179869184, 29476705798) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551069859) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408976978) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch116529 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116528 tailBranch108848

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40633042400)`. -/
def tailBranch116530 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40633042400) tailBranch112689 tailBranch116529

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31477809958)`. -/
def tailBranch116543 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31477809958) (Tr.node (17179869184, 30222522367) (Tr.node (17179869184,
    29607567265) (Tr.node (17179869184, 29450126830) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29504747552) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29964136303) (Tr.node (17179869184, 29476677657) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551033533) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408973617) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch116544 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116543 tailBranch108863

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40633023417)`. -/
def tailBranch116545 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40633023417) tailBranch112704 tailBranch116544

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31462787564)`. -/
def tailBranch116558 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31462787564) (Tr.node (17179869184, 30221943162) (Tr.node (17179869184,
    29607510505) (Tr.node (17179869184, 29450124654) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29504718696) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29963877280) (Tr.node (17179869184, 29476653886) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29550987839) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408969111) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch116559 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116558 tailBranch108878

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40617240155)`. -/
def tailBranch116560 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40617240155) tailBranch112719 tailBranch116559

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31450993776)`. -/
def tailBranch116573 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31450993776) (Tr.node (17179869184, 30221186012) (Tr.node (17179869184,
    29607468523) (Tr.node (17179869184, 29450122478) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29504695426) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29963560698) (Tr.node (17179869184, 29476625754) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29550951526) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408965750) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch116574 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116573 tailBranch108893

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40557026794)`. -/
def tailBranch116575 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40557026794) tailBranch112734 tailBranch116574

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31439217526)`. -/
def tailBranch116588 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31439217526) (Tr.node (17179869184, 30220429309) (Tr.node (17179869184,
    29607426552) (Tr.node (17179869184, 29450120302) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29504672161) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29963244232) (Tr.node (17179869184, 29476597625) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29550915221) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408962389) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch116589 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116588 tailBranch108908

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40497188596)`. -/
def tailBranch116590 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40497188596) tailBranch112749 tailBranch116589

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31424272116)`. -/
def tailBranch116603 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31424272116) (Tr.node (17179869184, 30219471356) (Tr.node (17179869184,
    29607369846) (Tr.node (17179869184, 29450119030) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29504643322) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29962985454) (Tr.node (17179869184, 29476573864) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29550869560) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408959029) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch116604 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116603 tailBranch108923

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40366305594)`. -/
def tailBranch116605 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40366305594) tailBranch112764 tailBranch116604

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31412526345)`. -/
def tailBranch116618 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31412526345) (Tr.node (17179869184, 30218288731) (Tr.node (17179869184,
    29607327894) (Tr.node (17179869184, 29450118422) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29504608315) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29962778528) (Tr.node (17179869184, 29476545745) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29550823908) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408954526) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch116619 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116618 tailBranch108938

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40236228031)`. -/
def tailBranch116620 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40236228031) tailBranch112779 tailBranch116619

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31400797962)`. -/
def tailBranch116633 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31400797962) (Tr.node (17179869184, 30216858093) (Tr.node (17179869184,
    29607298470) (Tr.node (17179869184, 29450118234) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29504579485) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29962617631) (Tr.node (17179869184, 29476521989) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29550767839) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408951166) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch116634 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116633 tailBranch108953

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40176788700)`. -/
def tailBranch116635 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40176788700) tailBranch112794 tailBranch116634

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31389086916)`. -/
def tailBranch116648 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31389086916) (Tr.node (17179869184, 30215428296) (Tr.node (17179869184,
    29607269053) (Tr.node (17179869184, 29450118047) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29504550660) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29962456794) (Tr.node (17179869184, 29476498238) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29550711782) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408947806) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch116649 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116648 tailBranch108968

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40117710704)`. -/
def tailBranch116650 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40117710704) tailBranch112809 tailBranch116649

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31374244597)`. -/
def tailBranch116663 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31374244597) (Tr.node (17179869184, 30213999339) (Tr.node (17179869184,
    29607249939) (Tr.node (17179869184, 29450118040) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29504527410) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29962296015) (Tr.node (17179869184, 29476478480) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29550666155) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408944447) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch116664 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116663 tailBranch108983

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40101156232)`. -/
def tailBranch116665 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40101156232) tailBranch112824 tailBranch116664

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31355911345)`. -/
def tailBranch116678 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31355911345) (Tr.node (17179869184, 30212299763) (Tr.node (17179869184,
    29607230830) (Tr.node (17179869184, 29450117853) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29504509135) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29962089447) (Tr.node (17179869184, 29476458725) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29550610123) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408942064) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch116679 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116678 tailBranch108998

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40043117265)`. -/
def tailBranch116680 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40043117265) tailBranch112839 tailBranch116679

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31341107820)`. -/
def tailBranch116693 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31341107820) (Tr.node (17179869184, 30210872332) (Tr.node (17179869184,
    29607211726) (Tr.node (17179869184, 29450117846) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29504485894) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29961882954) (Tr.node (17179869184, 29476434985) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29550554103) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408938706) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch116694 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116693 tailBranch109013

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40026588004)`. -/
def tailBranch116695 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40026588004) tailBranch112854 tailBranch116694

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31326326049)`. -/
def tailBranch116708 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31326326049) (Tr.node (17179869184, 30209445738) (Tr.node (17179869184,
    29607192627) (Tr.node (17179869184, 29450117838) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29504462657) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29961676537) (Tr.node (17179869184, 29476411249) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29550498095) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408935348) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch116709 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116708 tailBranch109028

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40010156840)`. -/
def tailBranch116710 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40010156840) tailBranch112869 tailBranch116709

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch116711 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116710 tailBranch114790

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31314679295)`. -/
def tailBranch116723 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31314679295) (Tr.node (17179869184, 30207749483) (Tr.node (17179869184,
    29607173533) (Tr.node (17179869184, 29450117651) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29504444389) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29961418717) (Tr.node (17179869184, 29476387516) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29550430628) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408930849) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch116724 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116723 tailBranch109043

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39993822616)`. -/
def tailBranch116725 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39993822616) tailBranch112884 tailBranch116724

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch116726 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116725 tailBranch114805

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31299945668)`. -/
def tailBranch116738 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31299945668) (Tr.node (17179869184, 30206324410) (Tr.node (17179869184,
    29607162509) (Tr.node (17179869184, 29450117464) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29504430493) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29961103830) (Tr.node (17179869184, 29476367771) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29550350644) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408926351) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch116739 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116738 tailBranch109058

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39993471332)`. -/
def tailBranch116740 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39993471332) tailBranch112899 tailBranch116739

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch116741 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116740 tailBranch114820

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31281773356)`. -/
def tailBranch116753 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31281773356) (Tr.node (17179869184, 30205146637) (Tr.node (17179869184,
    29607157350) (Tr.node (17179869184, 29450116857) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29504412233) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29960726222) (Tr.node (17179869184, 29476344045) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29550270677) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408921854) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch116754 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116753 tailBranch109073

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39993122096)`. -/
def tailBranch116755 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39993122096) tailBranch112914 tailBranch116754

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch116756 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116755 tailBranch114835

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31263627592)`. -/
def tailBranch116768 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31263627592) (Tr.node (17179869184, 30203969553) (Tr.node (17179869184,
    29607152193) (Tr.node (17179869184, 29450116250) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29504393976) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29960348752) (Tr.node (17179869184, 29476320323) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29550190726) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408917357) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch116769 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116768 tailBranch109088

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39992774885)`. -/
def tailBranch116770 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39992774885) tailBranch112929 tailBranch116769

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch116771 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116770 tailBranch114850

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31248948902)`. -/
def tailBranch116783 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31248948902) (Tr.node (17179869184, 30202547282) (Tr.node (17179869184,
    29607147037) (Tr.node (17179869184, 29450116063) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29504375722) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29960034166) (Tr.node (17179869184, 29476292258) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29550097211) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408914001) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch116784 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116783 tailBranch109103

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39985154378)`. -/
def tailBranch116785 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39985154378) tailBranch112944 tailBranch116784

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch116786 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116785 tailBranch114865

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31234291593)`. -/
def tailBranch116798 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31234291593) (Tr.node (17179869184, 30201125843) (Tr.node (17179869184,
    29607145540) (Tr.node (17179869184, 29450116056) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29504352514) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29959776699) (Tr.node (17179869184, 29476259486) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29550017291) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408911618) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch116799 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116798 tailBranch109118

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39948286605)`. -/
def tailBranch116800 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39948286605) tailBranch112959 tailBranch116799

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch116801 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116800 tailBranch114880

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31222716910)`. -/
def tailBranch116813 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31222716910) (Tr.node (17179869184, 30199950549) (Tr.node (17179869184,
    29607140388) (Tr.node (17179869184, 29450115869) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29504334266) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29959570597) (Tr.node (17179869184, 29476226719) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29549949894) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408908263) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch116814 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116813 tailBranch109133

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39911628905)`. -/
def tailBranch116815 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39911628905) tailBranch112974 tailBranch116814

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch116816 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116815 tailBranch114895

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31211159038)`. -/
def tailBranch116828 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31211159038) (Tr.node (17179869184, 30198775942) (Tr.node (17179869184,
    29607135237) (Tr.node (17179869184, 29450115682) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29504316021) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29959364571) (Tr.node (17179869184, 29476193956) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29549882512) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408904907) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch116829 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116828 tailBranch109148

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39875178899)`. -/
def tailBranch116830 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39875178899) tailBranch112989 tailBranch116829

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch116831 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116830 tailBranch114910

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31202305316)`. -/
def tailBranch116843 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31202305316) (Tr.node (17179869184, 30197823596) (Tr.node (17179869184,
    29607124247) (Tr.node (17179869184, 29450115495) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29504292827) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29959107425) (Tr.node (17179869184, 29476156127) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29549802647) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408900414) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch116844 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116843 tailBranch109163

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39867422529)`. -/
def tailBranch116845 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39867422529) tailBranch113004 tailBranch116844

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch116846 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116845 tailBranch114925

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31195789645)`. -/
def tailBranch116858 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31195789645) (Tr.node (17179869184, 30197070004) (Tr.node (17179869184,
    29607113260) (Tr.node (17179869184, 29450114889) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29504264094) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29958850373) (Tr.node (17179869184, 29476123373) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29549709247) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408894615) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch116859 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116858 tailBranch109178

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39867236843)`. -/
def tailBranch116860 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39867236843) tailBranch113019 tailBranch116859

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch116861 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116860 tailBranch114940

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31186965145)`. -/
def tailBranch116873 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31186965145) (Tr.node (17179869184, 30196316851) (Tr.node (17179869184,
    29607108110) (Tr.node (17179869184, 29450113624) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29504240907) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29958536629) (Tr.node (17179869184, 29476095328) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29549629413) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408888818) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch116874 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116873 tailBranch109193

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39859665570)`. -/
def tailBranch116875 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39859665570) tailBranch113034 tailBranch116874

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch116876 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116875 tailBranch114955

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31178153388)`. -/
def tailBranch116888 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31178153388) (Tr.node (17179869184, 30195564136) (Tr.node (17179869184,
    29607102963) (Tr.node (17179869184, 29450112359) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29504217724) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29958222999) (Tr.node (17179869184, 29476067288) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29549549596) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408883021) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch116889 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116888 tailBranch109208

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39852136244)`. -/
def tailBranch116890 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39852136244) tailBranch113049 tailBranch116889

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch116891 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116890 tailBranch114970

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31169354337)`. -/
def tailBranch116903 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31169354337) (Tr.node (17179869184, 30194986355) (Tr.node (17179869184,
    29607091988) (Tr.node (17179869184, 29450110196) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29504199491) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29957847127) (Tr.node (17179869184, 29476034550) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29549482272) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408875755) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch116904 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116903 tailBranch109223

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39817736109)`. -/
def tailBranch116905 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39817736109) tailBranch113064 tailBranch116904

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch116906 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116905 tailBranch114985

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31162866971)`. -/
def tailBranch116918 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31162866971) (Tr.node (17179869184, 30194560242) (Tr.node (17179869184,
    29607073010) (Tr.node (17179869184, 29450106896) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29504181260) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29957403432) (Tr.node (17179869184, 29475996753) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29549426372) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408869959) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch116919 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116918 tailBranch109238

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39737595750)`. -/
def tailBranch116920 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39737595750) tailBranch113079 tailBranch116919

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch116921 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116920 tailBranch115000

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31158334557)`. -/
def tailBranch116933 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31158334557) (Tr.node (17179869184, 30194134377) (Tr.node (17179869184,
    29607043860) (Tr.node (17179869184, 29450102218) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29504158091) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29957027810) (Tr.node (17179869184, 29475964024) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29549359078) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408865467) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch116934 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116933 tailBranch109253

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39703372985)`. -/
def tailBranch116935 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39703372985) tailBranch113094 tailBranch116934

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch116936 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116935 tailBranch115015

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31153808650)`. -/
def tailBranch116948 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31153808650) (Tr.node (17179869184, 30193708760) (Tr.node (17179869184,
    29607014717) (Tr.node (17179869184, 29450097542) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29504134926) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29956652325) (Tr.node (17179869184, 29475931300) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29549291798) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408860976) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch116949 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116948 tailBranch109268

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39669335710)`. -/
def tailBranch116950 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39669335710) tailBranch113109 tailBranch116949

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch116951 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116950 tailBranch115030

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31150879658)`. -/
def tailBranch116963 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31150879658) (Tr.node (17179869184, 30193132604) (Tr.node (17179869184,
    29606973239) (Tr.node (17179869184, 29450092866) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29504116704) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29956276976) (Tr.node (17179869184, 29475893520) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29549235930) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408855183) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch116964 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116963 tailBranch109283

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39661549026)`. -/
def tailBranch116965 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39661549026) tailBranch113124 tailBranch116964

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch116966 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116965 tailBranch115045

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31149198404)`. -/
def tailBranch116978 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31149198404) (Tr.node (17179869184, 30192707400) (Tr.node (17179869184,
    29606944109) (Tr.node (17179869184, 29450088191) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29504093548) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29955963902) (Tr.node (17179869184, 29475850325) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29549168680) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408847922) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch116979 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116978 tailBranch109298

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39628064923)`. -/
def tailBranch116980 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39628064923) tailBranch113139 tailBranch116979

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch116981 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116980 tailBranch115060

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31148418680)`. -/
def tailBranch116993 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31148418680) (Tr.node (17179869184, 30192132006) (Tr.node (17179869184,
    29606914986) (Tr.node (17179869184, 29450084892) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29504070396) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29955707418) (Tr.node (17179869184, 29475812557) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29549112832) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408839028) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch116994 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116993 tailBranch109313

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39620272119)`. -/
def tailBranch116995 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39620272119) tailBranch113154 tailBranch116994

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch116996 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116995 tailBranch115075

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31147640070)`. -/
def tailBranch117008 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31147640070) (Tr.node (17179869184, 30191556947) (Tr.node (17179869184,
    29606885871) (Tr.node (17179869184, 29450081593) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29504047247) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29955451027) (Tr.node (17179869184, 29475774793) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29549056996) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408830135) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch117009 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117008 tailBranch109328

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39612520656)`. -/
def tailBranch117010 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39612520656) tailBranch113169 tailBranch117009

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch117011 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117010 tailBranch115090

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31145969047)`. -/
def tailBranch117023 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31145969047) (Tr.node (17179869184, 30190982220) (Tr.node (17179869184,
    29606856764) (Tr.node (17179869184, 29450079431) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29504029035) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29955138337) (Tr.node (17179869184, 29475737036) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29549001172) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408822876) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch117024 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117023 tailBranch109343

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39604810097)`. -/
def tailBranch117025 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39604810097) tailBranch113184 tailBranch117024

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch117026 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117025 tailBranch115105

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31144300402)`. -/
def tailBranch117038 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31144300402) (Tr.node (17179869184, 30190557760) (Tr.node (17179869184,
    29606837808) (Tr.node (17179869184, 29450078165) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29504015165) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29954825762) (Tr.node (17179869184, 29475704336) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29548933986) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408813985) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch117039 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117038 tailBranch109358

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39572561351)`. -/
def tailBranch117040 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39572561351) tailBranch113199 tailBranch117039

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch117041 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117040 tailBranch115120

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31143523055)`. -/
def tailBranch117053 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31143523055) (Tr.node (17179869184, 30190260704) (Tr.node (17179869184,
    29606818857) (Tr.node (17179869184, 29450076004) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29504001298) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29954451396) (Tr.node (17179869184, 29475676329) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29548878182) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408806727) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch117054 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117053 tailBranch109373

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39499450992)`. -/
def tailBranch117055 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39499450992) tailBranch113214 tailBranch117054

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 56167791775)`. -/
def tailBranch117056 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 56167791775) tailBranch117055 tailBranch115135

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31142746812)`. -/
def tailBranch117068 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31142746812) (Tr.node (17179869184, 30189963820) (Tr.node (17179869184,
    29606799911) (Tr.node (17179869184, 29450073842) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503987434) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29954077167) (Tr.node (17179869184, 29475648326) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29548822390) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408799471) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch117069 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117068 tailBranch109388

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39426720428)`. -/
def tailBranch117070 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39426720428) tailBranch113229 tailBranch117069

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 55937245030)`. -/
def tailBranch117071 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 55937245030) tailBranch117070 tailBranch115150

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31141088249)`. -/
def tailBranch117083 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31141088249) (Tr.node (17179869184, 30189540256) (Tr.node (17179869184,
    29606788936) (Tr.node (17179869184, 29450072577) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503973571) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29953635680) (Tr.node (17179869184, 29475620328) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29548776917) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408793681) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch117084 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117083 tailBranch109403

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39297944429)`. -/
def tailBranch117085 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39297944429) tailBranch113244 tailBranch117084

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 55062831137)`. -/
def tailBranch117086 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 55062831137) tailBranch117085 tailBranch115165

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31140313188)`. -/
def tailBranch117098 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31140313188) (Tr.node (17179869184, 30188967748) (Tr.node (17179869184,
    29606783767) (Tr.node (17179869184, 29450071970) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503963457) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29953194354) (Tr.node (17179869184, 29475592333) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29548731453) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408789192) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch117099 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117098 tailBranch109418

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39225713605)`. -/
def tailBranch117100 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39225713605) tailBranch113259 tailBranch117099

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54832648480)`. -/
def tailBranch117101 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54832648480) tailBranch117100 tailBranch115180

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31140088464)`. -/
def tailBranch117113 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31140088464) (Tr.node (17179869184, 30188544593) (Tr.node (17179869184,
    29606772800) (Tr.node (17179869184, 29450071362) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503956499) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29952680323) (Tr.node (17179869184, 29475559660) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29548675701) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408783404) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch117114 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117113 tailBranch109433

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39098580488)`. -/
def tailBranch117115 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39098580488) tailBranch113274 tailBranch117114

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54831211280)`. -/
def tailBranch117116 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54831211280) tailBranch117115 tailBranch115195

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31139864057)`. -/
def tailBranch117128 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31139864057) (Tr.node (17179869184, 30188121683) (Tr.node (17179869184,
    29606761835) (Tr.node (17179869184, 29450070755) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503949543) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29952166479) (Tr.node (17179869184, 29475526992) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29548619960) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408777616) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch117129 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117128 tailBranch109448

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 38972094362)`. -/
def tailBranch117130 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 38972094362) tailBranch113289 tailBranch117129

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54829795061)`. -/
def tailBranch117131 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54829795061) tailBranch117130 tailBranch115210

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31139094279)`. -/
def tailBranch117143 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31139094279) (Tr.node (17179869184, 30187550351) (Tr.node (17179869184,
    29606756668) (Tr.node (17179869184, 29450070567) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503945153) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29951725582) (Tr.node (17179869184, 29475489287) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29548564230) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408771829) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch117144 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117143 tailBranch109463

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 38776825810)`. -/
def tailBranch117145 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 38776825810) tailBranch113304 tailBranch117144

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54621143406)`. -/
def tailBranch117146 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54621143406) tailBranch117145 tailBranch115225

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31137456171)`. -/
def tailBranch117158 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31137456171) (Tr.node (17179869184, 30186979347) (Tr.node (17179869184,
    29606745712) (Tr.node (17179869184, 29450069960) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503938199) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29951212138) (Tr.node (17179869184, 29475446185) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29548508513) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408764578) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch117159 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117158 tailBranch109478

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 38582540984)`. -/
def tailBranch117160 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 38582540984) tailBranch113319 tailBranch117159

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54619290608)`. -/
def tailBranch117161 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54619290608) tailBranch117160 tailBranch115240

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31135820364)`. -/
def tailBranch117173 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31135820364) (Tr.node (17179869184, 30186557010) (Tr.node (17179869184,
    29606726820) (Tr.node (17179869184, 29450069771) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503931247) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29950771535) (Tr.node (17179869184, 29475397328) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29548463088) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408755699) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch117174 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117173 tailBranch109493

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 38306383649)`. -/
def tailBranch117175 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 38306383649) tailBranch113334 tailBranch117174

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54490319955)`. -/
def tailBranch117176 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54490319955) tailBranch117175 tailBranch115255

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31134186854)`. -/
def tailBranch117188 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31134186854) (Tr.node (17179869184, 30186134916) (Tr.node (17179869184,
    29606707933) (Tr.node (17179869184, 29450069583) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503924296) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29950331092) (Tr.node (17179869184, 29475348478) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29548417672) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408746821) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch117189 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117188 tailBranch109508

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 38031603663)`. -/
def tailBranch117190 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 38031603663) tailBranch113349 tailBranch117189

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54363128265)`. -/
def tailBranch117191 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54363128265) tailBranch117190 tailBranch115270

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31133418427)`. -/
def tailBranch117203 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31133418427) (Tr.node (17179869184, 30185713065) (Tr.node (17179869184,
    29606696981) (Tr.node (17179869184, 29450069575) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503914198) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29949957825) (Tr.node (17179869184, 29475293516) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29548381492) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408739572) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch117204 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117203 tailBranch109523

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37839467127)`. -/
def tailBranch117205 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37839467127) tailBranch113364 tailBranch117204

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53815961573)`. -/
def tailBranch117206 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53815961573) tailBranch117205 tailBranch115285

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31133191629)`. -/
def tailBranch117218 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31133191629) (Tr.node (17179869184, 30185143650) (Tr.node (17179869184,
    29606678106) (Tr.node (17179869184, 29450069509) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503900367) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29949646138) (Tr.node (17179869184, 29475238562) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29548336098) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408733787) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch117219 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117218 tailBranch109538

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37714633271)`. -/
def tailBranch117220 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37714633271) tailBranch113379 tailBranch117219

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53688516837)`. -/
def tailBranch117221 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53688516837) tailBranch117220 tailBranch115300

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31132426328)`. -/
def tailBranch117233 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31132426328) (Tr.node (17179869184, 30184722205) (Tr.node (17179869184,
    29606667159) (Tr.node (17179869184, 29450069149) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503890271) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29949334564) (Tr.node (17179869184, 29475183616) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29548280449) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408726540) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch117234 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117233 tailBranch109553

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37642198939)`. -/
def tailBranch117235 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37642198939) tailBranch113394 tailBranch117234

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53562760162)`. -/
def tailBranch117236 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53562760162) tailBranch117235 tailBranch115315

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31131662095)`. -/
def tailBranch117248 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31131662095) (Tr.node (17179869184, 30184301002) (Tr.node (17179869184,
    29606656214) (Tr.node (17179869184, 29450068789) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503880177) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29949023102) (Tr.node (17179869184, 29475128678) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29548224812) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408719294) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch117249 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117248 tailBranch109568

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37570118810)`. -/
def tailBranch117250 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37570118810) tailBranch113409 tailBranch117249

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53438647411)`. -/
def tailBranch117251 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53438647411) tailBranch117250 tailBranch115330

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31131435188)`. -/
def tailBranch117263 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31131435188) (Tr.node (17179869184, 30183732751) (Tr.node (17179869184,
    29606645272) (Tr.node (17179869184, 29450067897) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503866355) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29948650445) (Tr.node (17179869184, 29475079861) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29548179442) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408710422) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch117264 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117263 tailBranch109583

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37535624757)`. -/
def tailBranch117265 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37535624757) tailBranch113424 tailBranch117264

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53438612564)`. -/
def tailBranch117266 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53438612564) tailBranch117265 tailBranch115345

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31131428852)`. -/
def tailBranch117278 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31131428852) (Tr.node (17179869184, 30182995681) (Tr.node (17179869184,
    29606626425) (Tr.node (17179869184, 29450067537) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503848222) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29948211158) (Tr.node (17179869184, 29475024939) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29548143289) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408701551) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch117279 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117278 tailBranch109598

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37524855622)`. -/
def tailBranch117280 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37524855622) tailBranch113439 tailBranch117279

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53320795053)`. -/
def tailBranch117281 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53320795053) tailBranch117280 tailBranch115360

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31131203099)`. -/
def tailBranch117293 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31131203099) (Tr.node (17179869184, 30182068099) (Tr.node (17179869184,
    29606615487) (Tr.node (17179869184, 29450066644) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503834404) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29947699819) (Tr.node (17179869184, 29474963557) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29548107143) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408694307) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch117294 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117293 tailBranch109613

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37514138387)`. -/
def tailBranch117295 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37514138387) tailBranch113454 tailBranch117294

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 52853490187)`. -/
def tailBranch117296 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 52853490187) tailBranch117295 tailBranch115375

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31130977659)`. -/
def tailBranch117308 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31130977659) (Tr.node (17179869184, 30181141049) (Tr.node (17179869184,
    29606604552) (Tr.node (17179869184, 29450065753) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503820588) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29947188664) (Tr.node (17179869184, 29474902184) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29548071005) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408687064) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch117309 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117308 tailBranch109628

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37503472554)`. -/
def tailBranch117310 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37503472554) tailBranch113469 tailBranch117309

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 52391990500)`. -/
def tailBranch117311 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 52391990500) tailBranch117310 tailBranch115390

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31130971174)`. -/
def tailBranch117323 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31130971174) (Tr.node (17179869184, 30180405040) (Tr.node (17179869184,
    29606585724) (Tr.node (17179869184, 29450064861) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503806775) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29946600102) (Tr.node (17179869184, 29474847285) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29548043029) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408678196) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch117324 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117323 tailBranch109643

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37502930838)`. -/
def tailBranch117325 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37502930838) tailBranch113484 tailBranch117324

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 51936153529)`. -/
def tailBranch117326 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 51936153529) tailBranch117325 tailBranch115405

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31130964698)`. -/
def tailBranch117338 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31130964698) (Tr.node (17179869184, 30179669453) (Tr.node (17179869184,
    29606556877) (Tr.node (17179869184, 29450064501) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503796688) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29945928740) (Tr.node (17179869184, 29474798498) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29548006907) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408667540) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch117339 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117338 tailBranch109658

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37499798650)`. -/
def tailBranch117340 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37499798650) tailBranch113499 tailBranch117339

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 51815659838)`. -/
def tailBranch117341 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 51815659838) tailBranch117340 tailBranch115420

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31130867420)`. -/
def tailBranch117353 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31130867420) (Tr.node (17179869184, 30178744224) (Tr.node (17179869184,
    29606538057) (Tr.node (17179869184, 29450064435) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503789742) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29945340574) (Tr.node (17179869184, 29474749718) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29547961606) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408654931) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch117354 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117353 tailBranch109673

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37499279262)`. -/
def tailBranch117355 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37499279262) tailBranch113514 tailBranch117354

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 51375901540)`. -/
def tailBranch117356 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 51375901540) tailBranch117355 tailBranch115435

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31130770276)`. -/
def tailBranch117368 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31130770276) (Tr.node (17179869184, 30177819525) (Tr.node (17179869184,
    29606519242) (Tr.node (17179869184, 29450064370) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503782796) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29944752620) (Tr.node (17179869184, 29474700945) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29547916313) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408642325) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch117369 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117368 tailBranch109688

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37498762318)`. -/
def tailBranch117370 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37498762318) tailBranch113529 tailBranch117369

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50941347603)`. -/
def tailBranch117371 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50941347603) tailBranch117370 tailBranch115450

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31130673266)`. -/
def tailBranch117383 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31130673266) (Tr.node (17179869184, 30176683962) (Tr.node (17179869184,
    29606490424) (Tr.node (17179869184, 29450064304) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503778406) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29944242252) (Tr.node (17179869184, 29474646081) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29547860811) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408627603) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch117384 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117383 tailBranch109703

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37495755268)`. -/
def tailBranch117385 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37495755268) tailBranch113544 tailBranch117384

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50819982877)`. -/
def tailBranch117386 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50819982877) tailBranch117385 tailBranch115465

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31130576390)`. -/
def tailBranch117398 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31130576390) (Tr.node (17179869184, 30175549048) (Tr.node (17179869184,
    29606461614) (Tr.node (17179869184, 29450064296) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503775987) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29943654750) (Tr.node (17179869184, 29474597321) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29547794068) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408612882) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch117399 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117398 tailBranch109718

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37478414075)`. -/
def tailBranch117400 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37478414075) tailBranch113559 tailBranch117399

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50817983282)`. -/
def tailBranch117401 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50817983282) tailBranch117400 tailBranch115480

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31130570299)`. -/
def tailBranch117413 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31130570299) (Tr.node (17179869184, 30174625704) (Tr.node (17179869184,
    29606442809) (Tr.node (17179869184, 29450064110) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503771599) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29943067461) (Tr.node (17179869184, 29474542473) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29547738587) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408598164) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch117414 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117413 tailBranch109733

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37435224331)`. -/
def tailBranch117415 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37435224331) tailBranch113574 tailBranch117414

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50754478517)`. -/
def tailBranch117416 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50754478517) tailBranch117415 tailBranch115495

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31130564217)`. -/
def tailBranch117428 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31130564217) (Tr.node (17179869184, 30173702887) (Tr.node (17179869184,
    29606424009) (Tr.node (17179869184, 29450063923) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503767212) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29942480383) (Tr.node (17179869184, 29474487634) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29547683117) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408583447) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch117429 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117428 tailBranch109748

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37392234079)`. -/
def tailBranch117430 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37392234079) tailBranch113589 tailBranch117429

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50691691336)`. -/
def tailBranch117431 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50691691336) tailBranch117430 tailBranch115510

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31130558143)`. -/
def tailBranch117443 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31130558143) (Tr.node (17179869184, 30172570167) (Tr.node (17179869184,
    29606395227) (Tr.node (17179869184, 29450063321) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503764793) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29941810928) (Tr.node (17179869184, 29474426353) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29547627659) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408566452) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch117444 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117443 tailBranch109763

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37312568161)`. -/
def tailBranch117445 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37312568161) tailBranch113604 tailBranch117444

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50690294537)`. -/
def tailBranch117446 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50690294537) tailBranch117445 tailBranch115525

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31130342318)`. -/
def tailBranch117458 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31130342318) (Tr.node (17179869184, 30171648288) (Tr.node (17179869184,
    29606376434) (Tr.node (17179869184, 29450063135) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503762375) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29941053755) (Tr.node (17179869184, 29474358275) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29547582411) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408551738) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch117459 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117458 tailBranch109778

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37185493764)`. -/
def tailBranch117460 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37185493764) tailBranch113619 tailBranch117459

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50688913173)`. -/
def tailBranch117461 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50688913173) tailBranch117460 tailBranch115540

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31130336178)`. -/
def tailBranch117473 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31130336178) (Tr.node (17179869184, 30170726934) (Tr.node (17179869184,
    29606347671) (Tr.node (17179869184, 29450062533) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503761343) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29940384751) (Tr.node (17179869184, 29474290206) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29547526978) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408539140) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch117474 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117473 tailBranch109793

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37000576351)`. -/
def tailBranch117475 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37000576351) tailBranch113634 tailBranch117474

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50631215612)`. -/
def tailBranch117476 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50631215612) tailBranch117475 tailBranch115555

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31130330046)`. -/
def tailBranch117488 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31130330046) (Tr.node (17179869184, 30169806104) (Tr.node (17179869184,
    29606318915) (Tr.node (17179869184, 29450061932) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503760312) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29939715988) (Tr.node (17179869184, 29474222147) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29547471556) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408526543) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch117489 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117488 tailBranch109808

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 36816497568)`. -/
def tailBranch117490 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 36816497568) tailBranch113649 tailBranch117489

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50574141820)`. -/
def tailBranch117491 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50574141820) tailBranch117490 tailBranch115570

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31130116079)`. -/
def tailBranch117503 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31130116079) (Tr.node (17179869184, 30169073802) (Tr.node (17179869184,
    29606300133) (Tr.node (17179869184, 29450061745) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503757895) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29939047465) (Tr.node (17179869184, 29474154099) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29547404927) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408513947) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch117504 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117503 tailBranch109823

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 36565069206)`. -/
def tailBranch117505 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 36565069206) tailBranch113664 tailBranch117504

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50318197363)`. -/
def tailBranch117506 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50318197363) tailBranch117505 tailBranch115585

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31130109882)`. -/
def tailBranch117518 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31130109882) (Tr.node (17179869184, 30168154133) (Tr.node (17179869184,
    29606271395) (Tr.node (17179869184, 29450061558) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503753515) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29938291479) (Tr.node (17179869184, 29474078903) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29547349526) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408499240) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch117519 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117518 tailBranch109838

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 36382363349)`. -/
def tailBranch117520 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 36382363349) tailBranch113679 tailBranch117519

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 49729520818)`. -/
def tailBranch117521 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 49729520818) tailBranch117520 tailBranch115600

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31130103693)`. -/
def tailBranch117533 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31130103693) (Tr.node (17179869184, 30167026027) (Tr.node (17179869184,
    29606242665) (Tr.node (17179869184, 29450060957) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503746592) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29937535764) (Tr.node (17179869184, 29474010873) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29547304315) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408482260) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch117534 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117533 tailBranch109853

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 36256965421)`. -/
def tailBranch117535 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 36256965421) tailBranch113694 tailBranch117534

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 48682784597)`. -/
def tailBranch117536 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 48682784597) tailBranch117535 tailBranch115615

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31130097512)`. -/
def tailBranch117548 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31130097512) (Tr.node (17179869184, 30165898562) (Tr.node (17179869184,
    29606213942) (Tr.node (17179869184, 29450060356) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503739670) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29936780320) (Tr.node (17179869184, 29473942853) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29547259113) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408465281) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch117549 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117548 tailBranch109868

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 36132126061)`. -/
def tailBranch117550 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 36132126061) tailBranch113709 tailBranch117549

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 47646895579)`. -/
def tailBranch117551 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 47646895579) tailBranch117550 tailBranch115630

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31130005929)`. -/
def tailBranch117563 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31130005929) (Tr.node (17179869184, 30164980234) (Tr.node (17179869184,
    29606195172) (Tr.node (17179869184, 29450059105) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503735291) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29936112666) (Tr.node (17179869184, 29473881636) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29547213920) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408450579) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch117564 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117563 tailBranch109883

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 36007840313)`. -/
def tailBranch117565 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 36007840313) tailBranch113724 tailBranch117564

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 47068293000)`. -/
def tailBranch117566 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 47068293000) tailBranch117565 tailBranch115645

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31129914470)`. -/
def tailBranch117578 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31129914470) (Tr.node (17179869184, 30164249407) (Tr.node (17179869184,
    29606184242) (Tr.node (17179869184, 29450058504) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503732875) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29935357797) (Tr.node (17179869184, 29473826861) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29547158572) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408433604) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch117579 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117578 tailBranch109898

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35829168689)`. -/
def tailBranch117580 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35829168689) tailBranch113739 tailBranch117579

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 46495564660)`. -/
def tailBranch117581 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 46495564660) tailBranch117580 tailBranch115660

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31129908475)`. -/
def tailBranch117593 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31129908475) (Tr.node (17179869184, 30163684518) (Tr.node (17179869184,
    29606179043) (Tr.node (17179869184, 29450058318) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503730460) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29934690591) (Tr.node (17179869184, 29473765662) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29547092044) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408418905) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch117594 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117593 tailBranch109913

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35705756599)`. -/
def tailBranch117595 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35705756599) tailBranch113754 tailBranch117594

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45928592482)`. -/
def tailBranch117596 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45928592482) tailBranch117595 tailBranch115675

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31129902488)`. -/
def tailBranch117608 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31129902488) (Tr.node (17179869184, 30163119949) (Tr.node (17179869184,
    29606173845) (Tr.node (17179869184, 29450058131) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503728044) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29934023625) (Tr.node (17179869184, 29473704472) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29547025530) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408404208) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch117609 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117608 tailBranch109928

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35582884607)`. -/
def tailBranch117610 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35582884607) tailBranch113769 tailBranch117609

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45367261911)`. -/
def tailBranch117611 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45367261911) tailBranch117610 tailBranch115690

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31129695072)`. -/
def tailBranch117623 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31129695072) (Tr.node (17179869184, 30162699669) (Tr.node (17179869184,
    29606162927) (Tr.node (17179869184, 29450057530) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503727012) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29933269632) (Tr.node (17179869184, 29473643291) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29546946819) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408391621) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch117624 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117623 tailBranch109943

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35504360313)`. -/
def tailBranch117625 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35504360313) tailBranch113784 tailBranch117624

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45108774239)`. -/
def tailBranch117626 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45108774239) tailBranch117625 tailBranch115705

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31129002071)`. -/
def tailBranch117638 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31129002071) (Tr.node (17179869184, 30162402297) (Tr.node (17179869184,
    29606157731) (Tr.node (17179869184, 29450056281) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503726783) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29932515910) (Tr.node (17179869184, 29473575336) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29546880331) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408380981) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch117639 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117638 tailBranch109958

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35460041032)`. -/
def tailBranch117640 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35460041032) tailBranch113799 tailBranch117639

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45034626924)`. -/
def tailBranch117641 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45034626924) tailBranch117640 tailBranch115720

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31127541622)`. -/
def tailBranch117653 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31127541622) (Tr.node (17179869184, 30161982568) (Tr.node (17179869184,
    29606146821) (Tr.node (17179869184, 29450055031) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503726779) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29931669961) (Tr.node (17179869184, 29473514172) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29546801655) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408368397) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch117654 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117653 tailBranch109973

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35440040791)`. -/
def tailBranch117655 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35440040791) tailBranch113814 tailBranch117654

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45032967219)`. -/
def tailBranch117656 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45032967219) tailBranch117655 tailBranch115735

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31126083136)`. -/
def tailBranch117668 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31126083136) (Tr.node (17179869184, 30161563077) (Tr.node (17179869184,
    29606135914) (Tr.node (17179869184, 29450053782) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503726776) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29930824316) (Tr.node (17179869184, 29473453016) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29546722995) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408355815) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch117669 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117668 tailBranch109988

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35420126572)`. -/
def tailBranch117670 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35420126572) tailBranch113829 tailBranch117669

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45031323397)`. -/
def tailBranch117671 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45031323397) tailBranch117670 tailBranch115750

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 64045733940)`. -/
def tailBranch117672 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 64045733940) tailBranch117671 tailBranch116711

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31125391244)`. -/
def tailBranch117683 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31125391244) (Tr.node (17179869184, 30161266082) (Tr.node (17179869184,
    29606130719) (Tr.node (17179869184, 29450051649) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503726547) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29929978973) (Tr.node (17179869184, 29473391870) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29546631136) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408343234) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch117684 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117683 tailBranch110003

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35414789905)`. -/
def tailBranch117685 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35414789905) tailBranch113844 tailBranch117684

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44997704789)`. -/
def tailBranch117686 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44997704789) tailBranch117685 tailBranch115765

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 63090765716)`. -/
def tailBranch117687 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 63090765716) tailBranch117686 tailBranch116726

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31125182461)`. -/
def tailBranch117698 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31125182461) (Tr.node (17179869184, 30161070384) (Tr.node (17179869184,
    29606119819) (Tr.node (17179869184, 29450050400) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503726544) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29929036295) (Tr.node (17179869184, 29473337151) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29546539295) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408332599) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch117699 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117698 tailBranch110018

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35409475997)`. -/
def tailBranch117700 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35409475997) tailBranch113859 tailBranch117699

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44996256144)`. -/
def tailBranch117701 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44996256144) tailBranch117700 tailBranch115780

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 63083626260)`. -/
def tailBranch117702 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 63083626260) tailBranch117701 tailBranch116741

end TernaryGoldbach.MinorArcs.G2TailNum
