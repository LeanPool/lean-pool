/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Trie017
public import LeanPool.TernaryGoldbach.MinorArcs.T2Kernel

/-! # Shared branches of the rounded tail weights -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.G2TailNum

open TernaryGoldbach.MinorArcs.T2K (Tr)

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35460041032)`. -/
def tailBranch81056 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35460041032) tailBranch77471 tailBranch81055

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45034626924)`. -/
def tailBranch81057 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45034626924) tailBranch81056 tailBranch79264

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81069 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31127541622) (Tr.node (17179869184, 30161982568) (Tr.node
    (17179869184, 29606146821) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503726779) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29931669961) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29546801655) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30593282128) (Tr.node (17179869184, 29711551365) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524116998) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30037706610) (Tr.node (17179869184, 29496320003) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29558071000) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35440040791)`. -/
def tailBranch81070 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35440040791) tailBranch77485 tailBranch81069

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45032967219)`. -/
def tailBranch81071 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45032967219) tailBranch81070 tailBranch79278

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81083 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31126083136) (Tr.node (17179869184, 30161563077) (Tr.node
    (17179869184, 29606135914) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503726776) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29930824316) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29546722995) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30593211097) (Tr.node (17179869184, 29710924525) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524111095) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30037502144) (Tr.node (17179869184, 29496217095) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29558056593) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35420126572)`. -/
def tailBranch81084 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35420126572) tailBranch77499 tailBranch81083

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45031323397)`. -/
def tailBranch81085 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45031323397) tailBranch81084 tailBranch79292

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81097 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31125391244) (Tr.node (17179869184, 30161266082) (Tr.node
    (17179869184, 29606130719) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503726547) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29929978973) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29546631136) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30593019629) (Tr.node (17179869184, 29710232694) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524101820) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30037356179) (Tr.node (17179869184, 29496123590) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29558042190) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35414789905)`. -/
def tailBranch81098 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35414789905) tailBranch77513 tailBranch81097

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44997704789)`. -/
def tailBranch81099 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44997704789) tailBranch81098 tailBranch79306

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81111 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31125182461) (Tr.node (17179869184, 30161070384) (Tr.node
    (17179869184, 29606119819) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503726544) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29929036295) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29546539295) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30592948638) (Tr.node (17179869184, 29709472709) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524088417) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30037258840) (Tr.node (17179869184, 29496020716) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29558020648) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35409475997)`. -/
def tailBranch81112 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35409475997) tailBranch77527 tailBranch81111

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44996256144)`. -/
def tailBranch81113 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44996256144) tailBranch81112 tailBranch79320

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81125 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31124973956) (Tr.node (17179869184, 30160773788) (Tr.node
    (17179869184, 29606101128) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503726189) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29927991057) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29546433243) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30592939502) (Tr.node (17179869184, 29708781276) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524075016) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30037113025) (Tr.node (17179869184, 29495908029) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29558006250) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35389976171)`. -/
def tailBranch81126 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35389976171) tailBranch77541 tailBranch81125

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44964004112)`. -/
def tailBranch81127 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44964004112) tailBranch81126 tailBranch79334

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81139 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31124765731) (Tr.node (17179869184, 30160477359) (Tr.node
    (17179869184, 29606082443) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503725834) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29926946192) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29546327212) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30592930373) (Tr.node (17179869184, 29708090053) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524061618) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30036967274) (Tr.node (17179869184, 29495795360) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29557991855) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35370558798)`. -/
def tailBranch81140 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35370558798) tailBranch77555 tailBranch81139

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44932049338)`. -/
def tailBranch81141 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44932049338) tailBranch81140 tailBranch79348

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81153 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31124758684) (Tr.node (17179869184, 30160181097) (Tr.node
    (17179869184, 29606053889) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503724553) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29925793627) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29546205961) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30592859695) (Tr.node (17179869184, 29707330799) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524043340) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30036763394) (Tr.node (17179869184, 29495682709) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29557983166) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35328489401)`. -/
def tailBranch81154 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35328489401) tailBranch77569 tailBranch81153

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44780367088)`. -/
def tailBranch81155 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44780367088) tailBranch81154 tailBranch79362

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81167 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31124751646) (Tr.node (17179869184, 30159985687) (Tr.node
    (17179869184, 29606025344) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503721770) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29924749471) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29546068475) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30592669693) (Tr.node (17179869184, 29706639973) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524019428) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30036559603) (Tr.node (17179869184, 29495579895) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29557968780) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35309157917)`. -/
def tailBranch81168 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35309157917) tailBranch77583 tailBranch81167

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44424736831)`. -/
def tailBranch81169 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44424736831) tailBranch81168 tailBranch79376

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81181 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31124545152) (Tr.node (17179869184, 30159790387) (Tr.node
    (17179869184, 29605984859) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503716910) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29923705688) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29545913743) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30592302869) (Tr.node (17179869184, 29706014305) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29523989129) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30036413996) (Tr.node (17179869184, 29495486466) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29557954397) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35303752979)`. -/
def tailBranch81182 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35303752979) tailBranch77597 tailBranch81181

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44274327414)`. -/
def tailBranch81183 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44274327414) tailBranch81182 tailBranch79390

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81195 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31124338933) (Tr.node (17179869184, 30159595197) (Tr.node
    (17179869184, 29605944385) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503712051) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29922662278) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29545759043) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30591936334) (Tr.node (17179869184, 29705388825) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29523958835) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30036268454) (Tr.node (17179869184, 29495393052) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29557940017) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35298370515)`. -/
def tailBranch81196 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35298370515) tailBranch77611 tailBranch81195

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44125254987)`. -/
def tailBranch81197 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44125254987) tailBranch81196 tailBranch79404

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81209 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31124331758) (Tr.node (17179869184, 30159299789) (Tr.node
    (17179869184, 29605903922) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503709269) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29921511478) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29545586093) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30591746549) (Tr.node (17179869184, 29704825204) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29523921404) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30036171260) (Tr.node (17179869184, 29495308569) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29557918522) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35298293179)`. -/
def tailBranch81210 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35298293179) tailBranch77625 tailBranch81209

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 43783261201)`. -/
def tailBranch81211 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 43783261201) tailBranch81210 tailBranch79418

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81223 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31124126528) (Tr.node (17179869184, 30158883621) (Tr.node
    (17179869184, 29605875398) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503707987) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29920248110) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29545413179) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30591675722) (Tr.node (17179869184, 29704200121) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29523891120) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30036112659) (Tr.node (17179869184, 29495215186) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29557897032) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35298216161)`. -/
def tailBranch81224 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35298216161) tailBranch77639 tailBranch81223

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 43174824277)`. -/
def tailBranch81225 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 43174824277) tailBranch81224 tailBranch79432

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81237 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31124119289) (Tr.node (17179869184, 30158588483) (Tr.node
    (17179869184, 29605856725) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503706706) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29918867011) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29545240300) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30591486353) (Tr.node (17179869184, 29703510437) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29523853704) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30036015569) (Tr.node (17179869184, 29495130728) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29557867009) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35298139460)`. -/
def tailBranch81238 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35298139460) tailBranch77653 tailBranch81237

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 42836764224)`. -/
def tailBranch81239 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 42836764224) tailBranch81238 tailBranch79446

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81251 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31124112060) (Tr.node (17179869184, 30158293511) (Tr.node
    (17179869184, 29605838058) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503705425) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29917486403) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29545067457) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30591297133) (Tr.node (17179869184, 29702820961) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29523816295) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30035918522) (Tr.node (17179869184, 29495046283) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29557836994) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35298063073)`. -/
def tailBranch81252 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35298063073) tailBranch77667 tailBranch81251

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 42501606009)`. -/
def tailBranch81253 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 42501606009) tailBranch81252 tailBranch79460

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81265 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31123908520) (Tr.node (17179869184, 30158098617) (Tr.node
    (17179869184, 29605827156) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503704144) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29916224305) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29544875379) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30591108062) (Tr.node (17179869184, 29702063790) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29523786026) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30035859967) (Tr.node (17179869184, 29494952947) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29557815515) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35297986997)`. -/
def tailBranch81266 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35297986997) tailBranch77681 tailBranch81265

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 42169300240)`. -/
def tailBranch81267 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 42169300240) tailBranch81266 tailBranch79474

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81279 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31123901227) (Tr.node (17179869184, 30157903832) (Tr.node
    (17179869184, 29605808501) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503703788) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29914844725) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29544702603) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30591037246) (Tr.node (17179869184, 29701235799) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29523748632) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30035830212) (Tr.node (17179869184, 29494859625) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29557785515) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35295096646)`. -/
def tailBranch81280 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35295096646) tailBranch77695 tailBranch81279

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 42020150900)`. -/
def tailBranch81281 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 42020150900) tailBranch81280 tailBranch79488

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81293 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31123698656) (Tr.node (17179869184, 30157609479) (Tr.node
    (17179869184, 29605797603) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503702508) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29913583484) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29544510609) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30590848587) (Tr.node (17179869184, 29700479064) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29523703366) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30035800470) (Tr.node (17179869184, 29494756972) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29557764044) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35295025506)`. -/
def tailBranch81294 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35295025506) tailBranch77709 tailBranch81293

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41980504147)`. -/
def tailBranch81295 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41980504147) tailBranch81294 tailBranch79502

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81307 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31123496351) (Tr.node (17179869184, 30157315292) (Tr.node
    (17179869184, 29605786708) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503701228) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29912322692) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29544318653) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30590660077) (Tr.node (17179869184, 29699722556) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29523658108) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30035770741) (Tr.node (17179869184, 29494654336) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29557742578) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35294954652)`. -/
def tailBranch81308 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35294954652) tailBranch77723 tailBranch81307

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41941186417)`. -/
def tailBranch81309 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41941186417) tailBranch81308 tailBranch79516

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81321 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31122835720) (Tr.node (17179869184, 30157120734) (Tr.node
    (17179869184, 29605768071) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503698452) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29911062350) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29544106483) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30590297733) (Tr.node (17179869184, 29698966276) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29523620733) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30035760114) (Tr.node (17179869184, 29494561055) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29557712603) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35290090666)`. -/
def tailBranch81322 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35290090666) tailBranch77737 tailBranch81321

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41902192292)`. -/
def tailBranch81323 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41902192292) tailBranch81322 tailBranch79530

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81335 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31121455452) (Tr.node (17179869184, 30156826937) (Tr.node
    (17179869184, 29605749440) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503693608) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29909684861) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29543914602) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30589935674) (Tr.node (17179869184, 29698277925) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29523575493) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30035758970) (Tr.node (17179869184, 29494458452) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29557672707) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35285246096)`. -/
def tailBranch81336 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35285246096) tailBranch77751 tailBranch81335

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41901868767)`. -/
def tailBranch81337 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41901868767) tailBranch81336 tailBranch79544

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81349 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31120795780) (Tr.node (17179869184, 30156413668) (Tr.node
    (17179869184, 29605721014) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503686126) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29908425374) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29543702523) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30589573898) (Tr.node (17179869184, 29697654270) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29523521643) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30035757827) (Tr.node (17179869184, 29494365199) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29557632821) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35285167704)`. -/
def tailBranch81350 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35285167704) tailBranch77765 tailBranch81349

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41876718170)`. -/
def tailBranch81351 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41876718170) tailBranch81350 tailBranch79558

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81363 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31120136971) (Tr.node (17179869184, 30156000630) (Tr.node
    (17179869184, 29605692595) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503678645) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29907166335) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29543490488) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30589212406) (Tr.node (17179869184, 29697030802) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29523467802) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30035756685) (Tr.node (17179869184, 29494271960) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29557592943) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35285089622)`. -/
def tailBranch81364 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35285089622) tailBranch77779 tailBranch81363

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41851769587)`. -/
def tailBranch81365 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41851769587) tailBranch81364 tailBranch79572

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81377 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31119479023) (Tr.node (17179869184, 30155448115) (Tr.node
    (17179869184, 29605673973) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503667957) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29906019857) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29543298718) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30589024178) (Tr.node (17179869184, 29696407521) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29523413972) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30035755437) (Tr.node (17179869184, 29494169408) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29557541744) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35280368197)`. -/
def tailBranch81378 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35280368197) tailBranch77793 tailBranch81377

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41827019801)`. -/
def tailBranch81379 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41827019801) tailBranch81378 tailBranch79586

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81391 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31119275751) (Tr.node (17179869184, 30154736060) (Tr.node
    (17179869184, 29605645572) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503657271) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29904980595) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29543086774) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30588836097) (Tr.node (17179869184, 29695720058) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29523350791) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30035754298) (Tr.node (17179869184, 29494057103) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29557490558) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35263953968)`. -/
def tailBranch81392 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35263953968) tailBranch77807 tailBranch81391

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41802465666)`. -/
def tailBranch81393 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41802465666) tailBranch81392 tailBranch79600

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35259237548)`. -/
def tailBranch81405 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35259237548) (Tr.node (17179869184, 31119267377) (Tr.node (17179869184,
    30154024402) (Tr.node (17179869184, 29605626958) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503646587) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29904043217) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29542853656) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30588764942) (Tr.node (17179869184, 29694965308) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29523287622) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30035753159) (Tr.node (17179869184, 29493944816) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29557450703) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81406 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch81405 tailBranch77821

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81407 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch79614 tailBranch81406

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35254539516)`. -/
def tailBranch81419 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35254539516) (Tr.node (17179869184, 31119259013) (Tr.node (17179869184,
    30153313142) (Tr.node (17179869184, 29605608349) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503635905) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29903106172) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29542620586) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30588693842) (Tr.node (17179869184, 29694210785) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29523224464) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30035752020) (Tr.node (17179869184, 29493832545) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29557410857) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81420 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch81419 tailBranch77835

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81421 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch79628 tailBranch81420

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35254441362)`. -/
def tailBranch81433 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35254441362) (Tr.node (17179869184, 31119057372) (Tr.node (17179869184,
    30152761609) (Tr.node (17179869184, 29605597460) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503621450) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29902169460) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29542408764) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30588683808) (Tr.node (17179869184, 29693523901) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29523151220) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30035741479) (Tr.node (17179869184, 29493730053) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29557380918) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81434 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch81433 tailBranch77849

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81435 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch79642 tailBranch81434

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35252110978)`. -/
def tailBranch81447 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35252110978) (Tr.node (17179869184, 31119048945) (Tr.node (17179869184,
    30152349376) (Tr.node (17179869184, 29605578863) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503610770) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29901329174) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29542217167) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30588612888) (Tr.node (17179869184, 29692837224) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29523067146) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30035712054) (Tr.node (17179869184, 29493636891) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29557341093) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81448 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch81447 tailBranch77863

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81449 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch79656 tailBranch81448

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35252017954)`. -/
def tailBranch81461 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35252017954) (Tr.node (17179869184, 31118978974) (Tr.node (17179869184,
    30152056080) (Tr.node (17179869184, 29605560271) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503603295) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29900393162) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29542005436) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30588602844) (Tr.node (17179869184, 29692214934) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29522993927) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30035654288) (Tr.node (17179869184, 29493552610) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29557289979) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81462 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch81461 tailBranch77877

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81463 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch79670 tailBranch81462

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35251925288)`. -/
def tailBranch81475 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35251925288) (Tr.node (17179869184, 31118909093) (Tr.node (17179869184,
    30151762947) (Tr.node (17179869184, 29605541683) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503595821) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29899457480) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29541793749) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30588592807) (Tr.node (17179869184, 29691592831) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29522920721) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30035596548) (Tr.node (17179869184, 29493468342) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29557238876) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81476 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch81475 tailBranch77891

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81477 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch79684 tailBranch81476

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35251832976)`. -/
def tailBranch81489 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35251832976) (Tr.node (17179869184, 31118900866) (Tr.node (17179869184,
    30151568355) (Tr.node (17179869184, 29605530801) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503590979) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29898421055) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29541582105) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30588522190) (Tr.node (17179869184, 29691031874) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29522857614) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30035567140) (Tr.node (17179869184, 29493392506) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29557175090) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81490 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch81489 tailBranch77905

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81491 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch79698 tailBranch81490

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35247420600)`. -/
def tailBranch81503 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35247420600) (Tr.node (17179869184, 31118892650) (Tr.node (17179869184,
    30151275608) (Tr.node (17179869184, 29605512225) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503583508) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29897278812) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29541390653) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30588336395) (Tr.node (17179869184, 29690410163) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29522794518) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30035556585) (Tr.node (17179869184, 29493324655) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29557124008) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81504 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch81503 tailBranch77919

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81505 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch79712 tailBranch81504

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35247324813)`. -/
def tailBranch81517 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35247324813) (Tr.node (17179869184, 31118884445) (Tr.node (17179869184,
    30151081183) (Tr.node (17179869184, 29605483918) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503576039) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29896243084) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29541218373) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30588150745) (Tr.node (17179869184, 29689849525) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29522721357) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30035555426) (Tr.node (17179869184, 29493264343) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29557084217) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81518 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch81517 tailBranch77933

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81519 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch79726 tailBranch81518

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35247229388)`. -/
def tailBranch81531 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35247229388) (Tr.node (17179869184, 31118876251) (Tr.node (17179869184,
    30150886866) (Tr.node (17179869184, 29605455619) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503568570) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29895207723) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29541046128) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30587965238) (Tr.node (17179869184, 29689289055) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29522648210) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30035554267) (Tr.node (17179869184, 29493204040) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29557044434) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81532 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch81531 tailBranch77947

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81533 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch79740 tailBranch81532

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35242922819)`. -/
def tailBranch81545 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35242922819) (Tr.node (17179869184, 31118680348) (Tr.node (17179869184,
    30150594727) (Tr.node (17179869184, 29605437053) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503557907) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29894172728) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29540854802) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30587894636) (Tr.node (17179869184, 29688667941) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29522585145) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30035553109) (Tr.node (17179869184, 29493136224) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29557004661) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81546 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch81545 tailBranch77961

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81547 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch79754 tailBranch81546

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35242823985)`. -/
def tailBranch81559 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35242823985) (Tr.node (17179869184, 31118672092) (Tr.node (17179869184,
    30150185034) (Tr.node (17179869184, 29605418492) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503543485) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29893138100) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29540643401) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30587709527) (Tr.node (17179869184, 29687983105) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29522512027) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30035551918) (Tr.node (17179869184, 29493060455) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29556953634) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81560 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch81559 tailBranch77975

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81561 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch79768 tailBranch81560

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35238576729)`. -/
def tailBranch81573 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35238576729) (Tr.node (17179869184, 31118604500) (Tr.node (17179869184,
    30149893160) (Tr.node (17179869184, 29605390220) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503532825) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29892204491) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29540432043) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30587638966) (Tr.node (17179869184, 29687298475) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29522448984) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30035550763) (Tr.node (17179869184, 29492992658) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29556889960) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81574 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch81573 tailBranch77989

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81575 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch79782 tailBranch81574

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35234345292)`. -/
def tailBranch81587 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35234345292) (Tr.node (17179869184, 31118536994) (Tr.node (17179869184,
    30149601447) (Tr.node (17179869184, 29605361956) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503522167) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29891271214) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29540220729) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30587568460) (Tr.node (17179869184, 29686614049) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29522385953) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30035549608) (Tr.node (17179869184, 29492924872) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29556826301) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81588 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch81587 tailBranch78003

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81589 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch79796 tailBranch81588

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35234239300)`. -/
def tailBranch81601 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35234239300) (Tr.node (17179869184, 31118165998) (Tr.node (17179869184,
    30149309896) (Tr.node (17179869184, 29605321957) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503507753) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29890237755) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29540029548) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30587383999) (Tr.node (17179869184, 29685862914) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29522312880) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30035539128) (Tr.node (17179869184, 29492857096) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29556762656) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81602 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch81601 tailBranch78017

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81603 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch79810 tailBranch81602

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35234133699)`. -/
def tailBranch81615 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35234133699) (Tr.node (17179869184, 31118098433) (Tr.node (17179869184,
    30149115932) (Tr.node (17179869184, 29605268199) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503489019) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29889099085) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29539838406) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30587032118) (Tr.node (17179869184, 29685178879) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29522239820) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30035537972) (Tr.node (17179869184, 29492781378) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29556684985) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81616 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch81615 tailBranch78031

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81617 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch79824 tailBranch81616

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35232217635)`. -/
def tailBranch81629 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35232217635) (Tr.node (17179869184, 31118030954) (Tr.node (17179869184,
    30148999664) (Tr.node (17179869184, 29605198662) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503465401) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29888066320) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29539666374) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30586847832) (Tr.node (17179869184, 29684558767) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29522166774) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30035527506) (Tr.node (17179869184, 29492713623) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29556621366) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81630 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch81629 tailBranch78045

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81631 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch79838 tailBranch81630

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35230308601)`. -/
def tailBranch81643 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35230308601) (Tr.node (17179869184, 31117963561) (Tr.node (17179869184,
    30148883460) (Tr.node (17179869184, 29605129142) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503441786) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29887033919) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29539494377) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30586663690) (Tr.node (17179869184, 29683938840) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29522093741) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30035517045) (Tr.node (17179869184, 29492645878) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29556557762) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81644 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch81643 tailBranch78059

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81645 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch79852 tailBranch81644

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35220889824)`. -/
def tailBranch81657 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35220889824) (Tr.node (17179869184, 31117596070) (Tr.node (17179869184,
    30148767320) (Tr.node (17179869184, 29605041834) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503423060) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29885896532) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29539303360) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30586593120) (Tr.node (17179869184, 29683379631) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29522030761) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30035487982) (Tr.node (17179869184, 29492578143) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29556506798) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81658 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch81657 tailBranch78073

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81659 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch79866 tailBranch81658

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35218977712)`. -/
def tailBranch81671 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35218977712) (Tr.node (17179869184, 31117528619) (Tr.node (17179869184,
    30148573930) (Tr.node (17179869184, 29604934723) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503408654) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29884649153) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29539092335) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30586582628) (Tr.node (17179869184, 29682877976) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29521957757) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30035458931) (Tr.node (17179869184, 29492517922) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29556467070) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81672 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch81671 tailBranch78087

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81673 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch79880 tailBranch81672

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35217072541)`. -/
def tailBranch81685 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35217072541) (Tr.node (17179869184, 31117521239) (Tr.node (17179869184,
    30148283817) (Tr.node (17179869184, 29604847455) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503389935) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29883402215) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29538860313) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30586512233) (Tr.node (17179869184, 29682430720) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29521894799) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30035402028) (Tr.node (17179869184, 29492457710) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29556416132) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81686 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch81685 tailBranch78101

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81687 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch79894 tailBranch81686

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35215174261)`. -/
def tailBranch81699 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35215174261) (Tr.node (17179869184, 31117513869) (Tr.node (17179869184,
    30147993864) (Tr.node (17179869184, 29604760210) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503371219) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29882155716) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29538628340) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30586441893) (Tr.node (17179869184, 29681983598) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29521831852) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30035345151) (Tr.node (17179869184, 29492397507) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29556365206) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81700 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch81699 tailBranch78115

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81701 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch79908 tailBranch81700

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35206001234)`. -/
def tailBranch81713 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35206001234) (Tr.node (17179869184, 31117447127) (Tr.node (17179869184,
    30147704071) (Tr.node (17179869184, 29604672987) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503356819) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29880794398) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29538374392) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30586431373) (Tr.node (17179869184, 29681482426) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29521778201) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30035288297) (Tr.node (17179869184, 29492329818) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29556301690) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81714 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch81713 tailBranch78129

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81715 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch79922 tailBranch81714

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35204100250)`. -/
def tailBranch81727 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35204100250) (Tr.node (17179869184, 31117439850) (Tr.node (17179869184,
    30147510963) (Tr.node (17179869184, 29604603549) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503346169) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29879548738) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29538142509) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30586361207) (Tr.node (17179869184, 29680981403) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29521715280) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30035194422) (Tr.node (17179869184, 29492262140) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29556238188) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81728 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch81727 tailBranch78143

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81729 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch79936 tailBranch81728

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35202206068)`. -/
def tailBranch81741 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35202206068) (Tr.node (17179869184, 31117373501) (Tr.node (17179869184,
    30147317962) (Tr.node (17179869184, 29604516376) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503338704) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29878413526) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29537910673) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30586350678) (Tr.node (17179869184, 29680423318) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29521661647) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30035054333) (Tr.node (17179869184, 29492201963) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29556174701) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81742 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch81741 tailBranch78157

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81743 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch79950 tailBranch81742

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35200318638)`. -/
def tailBranch81755 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35200318638) (Tr.node (17179869184, 31117307235) (Tr.node (17179869184,
    30147125066) (Tr.node (17179869184, 29604429226) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503331240) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29877278714) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29537678884) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30586340158) (Tr.node (17179869184, 29679865399) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29521608024) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30034914304) (Tr.node (17179869184, 29492141796) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29556111228) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81756 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch81755 tailBranch78171

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81757 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch79964 tailBranch81756

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35191380678)`. -/
def tailBranch81769 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35191380678) (Tr.node (17179869184, 31116948674) (Tr.node (17179869184,
    30147009067) (Tr.node (17179869184, 29604359834) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503323777) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29876249078) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29537468132) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30586329645) (Tr.node (17179869184, 29679247413) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29521545141) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30034718944) (Tr.node (17179869184, 29492081638) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29556060349) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81770 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch81769 tailBranch78185

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81771 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch79978 tailBranch81770

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35170275862)`. -/
def tailBranch81783 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35170275862) (Tr.node (17179869184, 31116066353) (Tr.node (17179869184,
    30146893132) (Tr.node (17179869184, 29604306170) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503318932) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29875219804) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29537236442) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30586259890) (Tr.node (17179869184, 29678566329) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29521491536) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30034579014) (Tr.node (17179869184, 29492021489) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29555996908) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81784 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch81783 tailBranch78199

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81785 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch79992 tailBranch81784

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35131996631)`. -/
def tailBranch81797 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35131996631) (Tr.node (17179869184, 31115708181) (Tr.node (17179869184,
    30146834534) (Tr.node (17179869184, 29604266211) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503314088) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29874086265) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29536982834) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30586249368) (Tr.node (17179869184, 29677948693) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29521428679) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30034439143) (Tr.node (17179869184, 29491953869) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29555946050) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81798 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch81797 tailBranch78213

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81799 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch80006 tailBranch81798

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35093851950)`. -/
def tailBranch81811 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35093851950) (Tr.node (17179869184, 31115350458) (Tr.node (17179869184,
    30146775969) (Tr.node (17179869184, 29604226262) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503309245) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29872953124) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29536729278) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30586238854) (Tr.node (17179869184, 29677331241) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29521365832) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30034299333) (Tr.node (17179869184, 29491886258) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29555895203) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81812 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch81811 tailBranch78227

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81813 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch80020 tailBranch81812

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35033795181)`. -/
def tailBranch81825 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35033795181) (Tr.node (17179869184, 31115283506) (Tr.node (17179869184,
    30146755299) (Tr.node (17179869184, 29604197989) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503306454) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29871924864) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29536497722) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30586235425) (Tr.node (17179869184, 29676713973) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29521312254) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30034205615) (Tr.node (17179869184, 29491826136) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29555855539) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81826 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch81825 tailBranch78241

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81827 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch80034 tailBranch81826

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34947079704)`. -/
def tailBranch81839 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34947079704) (Tr.node (17179869184, 31114927186) (Tr.node (17179869184,
    30146753215) (Tr.node (17179869184, 29604169723) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503301613) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29870996324) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29536244273) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30586187279) (Tr.node (17179869184, 29676156946) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29521249433) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30034148773) (Tr.node (17179869184, 29491758548) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29555804718) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81840 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch81839 tailBranch78255

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81841 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch80048 tailBranch81840

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34887356024)`. -/
def tailBranch81853 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34887356024) (Tr.node (17179869184, 31114054355) (Tr.node (17179869184,
    30146732584) (Tr.node (17179869184, 29604141465) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503298823) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29869968822) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29536012807) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30586042853) (Tr.node (17179869184, 29675657035) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29521195873) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30034055152) (Tr.node (17179869184, 29491698442) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29555753908) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81854 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch81853 tailBranch78269

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81855 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch80062 tailBranch81854

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34827839359)`. -/
def tailBranch81867 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34827839359) (Tr.node (17179869184, 31113182615) (Tr.node (17179869184,
    30146711963) (Tr.node (17179869184, 29604113213) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503296034) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29868941680) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29535781389) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30585898538) (Tr.node (17179869184, 29675157272) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29521142323) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033961572) (Tr.node (17179869184, 29491638346) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29555703110) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81868 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch81867 tailBranch78283

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81869 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch80076 tailBranch81868

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34768528279)`. -/
def tailBranch81881 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34768528279) (Tr.node (17179869184, 31112311962) (Tr.node (17179869184,
    30146691354) (Tr.node (17179869184, 29604094606) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503294733) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29867810715) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29535528105) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30585850394) (Tr.node (17179869184, 29674711473) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29521088783) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033904775) (Tr.node (17179869184, 29491585290) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29555663476) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81882 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch81881 tailBranch78297

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81883 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch80090 tailBranch81882

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34683304980)`. -/
def tailBranch81895 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34683304980) (Tr.node (17179869184, 31110703336) (Tr.node (17179869184,
    30146633137) (Tr.node (17179869184, 29604066372) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503293432) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29866680147) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29535296776) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30585802288) (Tr.node (17179869184, 29674265806) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29521043756) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033875606) (Tr.node (17179869184, 29491538833) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29555633616) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81896 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch81895 tailBranch78311

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81897 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch80104 tailBranch81896

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34624319530)`. -/
def tailBranch81909 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34624319530) (Tr.node (17179869184, 31108134659) (Tr.node (17179869184,
    30146574951) (Tr.node (17179869184, 29604038146) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503290645) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29865440912) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29535086400) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30585798773) (Tr.node (17179869184, 29673870962) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520990238) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033864932) (Tr.node (17179869184, 29491492383) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29555612147) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81910 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch81909 tailBranch78325

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81911 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch80118 tailBranch81910

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34565535739)`. -/
def tailBranch81923 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34565535739) (Tr.node (17179869184, 31105569175) (Tr.node (17179869184,
    30146516797) (Tr.node (17179869184, 29604009926) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503287858) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29864202112) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29534876066) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30585795261) (Tr.node (17179869184, 29673476236) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520936729) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033854263) (Tr.node (17179869184, 29491445940) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29555590683) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81924 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch81923 tailBranch78339

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81925 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch80132 tailBranch81924

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 36200444588)`. -/
def tailBranch81926 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 36200444588) tailBranch81029 tailBranch81925

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34481375321)`. -/
def tailBranch81937 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34481375321) (Tr.node (17179869184, 31103964435) (Tr.node (17179869184,
    30146496187) (Tr.node (17179869184, 29603970099) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503285071) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29862963746) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29534665775) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30585785189) (Tr.node (17179869184, 29673030998) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520891724) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033852972) (Tr.node (17179869184, 29491405653) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29555576222) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81938 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch81937 tailBranch78353

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81939 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch80146 tailBranch81938

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 36198758414)`. -/
def tailBranch81940 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 36198758414) tailBranch81043 tailBranch81939

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34397500677)`. -/
def tailBranch81951 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34397500677) (Tr.node (17179869184, 31103094534) (Tr.node (17179869184,
    30146494063) (Tr.node (17179869184, 29603916678) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503283771) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29861834650) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29534434649) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30585717726) (Tr.node (17179869184, 29672585892) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520838237) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033842318) (Tr.node (17179869184, 29491371083) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29555554770) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81952 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch81951 tailBranch78367

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81953 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch80160 tailBranch81952

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 35732226025)`. -/
def tailBranch81954 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 35732226025) tailBranch81057 tailBranch81953

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34339156900)`. -/
def tailBranch81965 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34339156900) (Tr.node (17179869184, 31101494812) (Tr.node (17179869184,
    30146473491) (Tr.node (17179869184, 29603863270) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503280986) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29860809707) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29534224440) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30585707646) (Tr.node (17179869184, 29672191488) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520784759) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033841027) (Tr.node (17179869184, 29491341789) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29555524955) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81966 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch81965 tailBranch78381

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81967 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch80174 tailBranch81966

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 67708721175)`. -/
def tailBranch81968 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 67708721175) tailBranch81071 tailBranch81967

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34281009897)`. -/
def tailBranch81979 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34281009897) (Tr.node (17179869184, 31099897069) (Tr.node (17179869184,
    30146452930) (Tr.node (17179869184, 29603809876) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503278201) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29859785122) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29534014273) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30585697573) (Tr.node (17179869184, 29671797201) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520731292) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033839736) (Tr.node (17179869184, 29491312501) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29555495147) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81980 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch81979 tailBranch78395

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81981 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch80188 tailBranch81980

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 64045733940)`. -/
def tailBranch81982 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 64045733940) tailBranch81085 tailBranch81981

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34223058347)`. -/
def tailBranch81993 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34223058347) (Tr.node (17179869184, 31099028862) (Tr.node (17179869184,
    30146395063) (Tr.node (17179869184, 29603740919) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503275417) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29858657286) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29533804150) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30585694145) (Tr.node (17179869184, 29671352522) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520686316) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033838759) (Tr.node (17179869184, 29491277948) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29555473705) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81994 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch81993 tailBranch78409

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81995 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch80202 tailBranch81994

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 63090765716)`. -/
def tailBranch81996 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 63090765716) tailBranch81099 tailBranch81995

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34185628575)`. -/
def tailBranch82007 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34185628575) (Tr.node (17179869184, 31098161726) (Tr.node (17179869184,
    30146281078) (Tr.node (17179869184, 29603654423) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503270591) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29857633383) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29533613928) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30585684112) (Tr.node (17179869184, 29670958454) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520641349) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033837471) (Tr.node (17179869184, 29491248668) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29555452268) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch82008 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch82007 tailBranch78423

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch82009 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch80216 tailBranch82008

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 63083626260)`. -/
def tailBranch82010 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 63083626260) tailBranch81113 tailBranch82009

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34164160668)`. -/
def tailBranch82021 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34164160668) (Tr.node (17179869184, 31097801257) (Tr.node (17179869184,
    30146223248) (Tr.node (17179869184, 29603585498) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503265766) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29856708323) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29533403894) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30585674086) (Tr.node (17179869184, 29670611914) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520604134) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033836497) (Tr.node (17179869184, 29491224223) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29555422485) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch82022 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch82021 tailBranch78437

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch82023 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch80230 tailBranch82022

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 62495028173)`. -/
def tailBranch82024 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 62495028173) tailBranch81127 tailBranch82023

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34142764203)`. -/
def tailBranch82035 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34142764203) (Tr.node (17179869184, 31097441232) (Tr.node (17179869184,
    30146165449) (Tr.node (17179869184, 29603516591) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503260941) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29855783586) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29533193904) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30585664067) (Tr.node (17179869184, 29670265476) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520566927) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033835523) (Tr.node (17179869184, 29491199781) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29555392708) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch82036 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch82035 tailBranch78451

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch82037 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch80244 tailBranch82036

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 61919658134)`. -/
def tailBranch82038 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 61919658134) tailBranch81141 tailBranch82037

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34132789985)`. -/
def tailBranch82049 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34132789985) (Tr.node (17179869184, 31096578801) (Tr.node (17179869184,
    30146144869) (Tr.node (17179869184, 29603463247) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503258158) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29854760827) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29533003790) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30585654057) (Tr.node (17179869184, 29669963461) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520536734) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033834549) (Tr.node (17179869184, 29491179736) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29555353224) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch82050 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch82049 tailBranch78465

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch82051 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch80258 tailBranch82050

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 61356934621)`. -/
def tailBranch82052 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 61356934621) tailBranch81155 tailBranch82051

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34129898425)`. -/
def tailBranch82063 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34129898425) (Tr.node (17179869184, 31096219176) (Tr.node (17179869184,
    30146142696) (Tr.node (17179869184, 29603394379) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503256857) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29853738425) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29532832558) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30585587496) (Tr.node (17179869184, 29669702798) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520499541) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033833576) (Tr.node (17179869184, 29491155303) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29555302671) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch82064 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch82063 tailBranch78479

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch82065 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch80272 tailBranch82064

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 61356199286)`. -/
def tailBranch82066 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 61356199286) tailBranch81169 tailBranch82065

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34129834759)`. -/
def tailBranch82077 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34129834759) (Tr.node (17179869184, 31095359607) (Tr.node (17179869184,
    30146140183) (Tr.node (17179869184, 29603325529) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503256482) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29852814591) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29532642526) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30585577477) (Tr.node (17179869184, 29669442212) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520469358) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033823950) (Tr.node (17179869184, 29491126049) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29555263202) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch82078 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch82077 tailBranch78493

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch82079 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch80286 tailBranch82078

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 60840684598)`. -/
def tailBranch82080 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 60840684598) tailBranch81183 tailBranch82079

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34129771302)`. -/
def tailBranch82091 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34129771302) (Tr.node (17179869184, 31094501092) (Tr.node (17179869184,
    30146137671) (Tr.node (17179869184, 29603256697) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503256107) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29851891078) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29532452533) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30585567465) (Tr.node (17179869184, 29669181704) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520439181) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033814328) (Tr.node (17179869184, 29491096800) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29555223743) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch82092 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch82091 tailBranch78507

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch82093 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch80300 tailBranch82092

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 60335799840)`. -/
def tailBranch82094 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 60335799840) tailBranch81197 tailBranch82093

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34128379716)`. -/
def tailBranch82105 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34128379716) (Tr.node (17179869184, 31092932085) (Tr.node (17179869184,
    30146116158) (Tr.node (17179869184, 29603170390) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503256099) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29850869817) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29532262578) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30585501177) (Tr.node (17179869184, 29668880084) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520409009) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033813352) (Tr.node (17179869184, 29491062300) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29555184292) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch82106 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch82105 tailBranch78521

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch82107 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch80314 tailBranch82106

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 59841115476)`. -/
def tailBranch82108 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 59841115476) tailBranch81211 tailBranch82107

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34126992671)`. -/
def tailBranch82119 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34126992671) (Tr.node (17179869184, 31090442499) (Tr.node (17179869184,
    30146113644) (Tr.node (17179869184, 29603064643) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503255904) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29849946916) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29532072662) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30585329257) (Tr.node (17179869184, 29668619718) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520371848) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033803744) (Tr.node (17179869184, 29491027806) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29555133793) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch82120 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch82119 tailBranch78535

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch82121 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch80328 tailBranch82120

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 59356227488)`. -/
def tailBranch82122 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 59356227488) tailBranch81225 tailBranch82121

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34126934406)`. -/
def tailBranch82133 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34126934406) (Tr.node (17179869184, 31087955951) (Tr.node (17179869184,
    30146092170) (Tr.node (17179869184, 29602978375) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503255897) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29849117331) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29531862999) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30585157466) (Tr.node (17179869184, 29668318290) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520334694) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033776601) (Tr.node (17179869184, 29490987631) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29555070889) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch82134 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch82133 tailBranch78549

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch82135 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch80342 tailBranch82134

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 59355307223)`. -/
def tailBranch82136 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 59355307223) tailBranch81239 tailBranch82135

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34126876329)`. -/
def tailBranch82147 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34126876329) (Tr.node (17179869184, 31085472433) (Tr.node (17179869184,
    30146070707) (Tr.node (17179869184, 29602892130) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503255890) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29848288036) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29531653379) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30584985804) (Tr.node (17179869184, 29668016951) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520297546) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033749470) (Tr.node (17179869184, 29490947462) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29555008000) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch82148 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch82147 tailBranch78563

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch82149 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch80356 tailBranch82148

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 59354404487)`. -/
def tailBranch82150 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 59354404487) tailBranch81253 tailBranch82149

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34125524077)`. -/
def tailBranch82161 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34125524077) (Tr.node (17179869184, 31083908093) (Tr.node (17179869184,
    30146049256) (Tr.node (17179869184, 29602823365) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503255694) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29847546965) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29531463570) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30584659877) (Tr.node (17179869184, 29667715701) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520252691) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033695949) (Tr.node (17179869184, 29490907300) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554957530) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch82162 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch82161 tailBranch78577

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch82163 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch80370 tailBranch82162

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 58929135870)`. -/
def tailBranch82164 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 58929135870) tailBranch81267 tailBranch82163

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34125468526)`. -/
def tailBranch82175 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34125468526) (Tr.node (17179869184, 31083049979) (Tr.node (17179869184,
    30146046732) (Tr.node (17179869184, 29602770095) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503254757) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29846889101) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29531254039) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30584488376) (Tr.node (17179869184, 29667455607) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520199405) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033642450) (Tr.node (17179869184, 29490861030) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554918110) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch82176 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch82175 tailBranch78591

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch82177 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch80384 tailBranch82176

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 58511670788)`. -/
def tailBranch82178 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 58511670788) tailBranch81281 tailBranch82177

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34122827026)`. -/
def tailBranch82189 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34122827026) (Tr.node (17179869184, 31082686683) (Tr.node (17179869184,
    30146044628) (Tr.node (17179869184, 29602701370) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503254561) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29846231466) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29531064305) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30584422023) (Tr.node (17179869184, 29667154548) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520154565) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033615334) (Tr.node (17179869184, 29490820879) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554867666) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch82190 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch82189 tailBranch78605

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch82191 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch80398 tailBranch82190

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 58509024506)`. -/
def tailBranch82192 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 58509024506) tailBranch81295 tailBranch82191

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34120193979)`. -/
def tailBranch82203 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34120193979) (Tr.node (17179869184, 31082323828) (Tr.node (17179869184,
    30146042525) (Tr.node (17179869184, 29602632662) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503254366) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29845574060) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29530874608) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30584355719) (Tr.node (17179869184, 29666853578) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520109733) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033588230) (Tr.node (17179869184, 29490780734) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554817233) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch82204 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch82203 tailBranch78619

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch82205 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch80412 tailBranch82204

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 58506425063)`. -/
def tailBranch82206 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 58506425063) tailBranch81309 tailBranch82205

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34111213540)`. -/
def tailBranch82217 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34111213540) (Tr.node (17179869184, 31081961413) (Tr.node (17179869184,
    30146040423) (Tr.node (17179869184, 29602563972) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503254359) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29844916883) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29530703711) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30584184795) (Tr.node (17179869184, 29666508699) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520056479) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033578606) (Tr.node (17179869184, 29490746271) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554754429) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch82218 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch82217 tailBranch78633

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch82219 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch80426 tailBranch82218

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 58248709796)`. -/
def tailBranch82220 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 58248709796) tailBranch81323 tailBranch82219

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34108583058)`. -/
def tailBranch82231 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34108583058) (Tr.node (17179869184, 31081882810) (Tr.node (17179869184,
    30146038322) (Tr.node (17179869184, 29602510746) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503253986) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29844177219) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29530550625) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30584118531) (Tr.node (17179869184, 29666116954) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519994084) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033577606) (Tr.node (17179869184, 29490717055) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554691640) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch82232 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch82231 tailBranch78647

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch82233 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch80440 tailBranch82232

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 57152162210)`. -/
def tailBranch82234 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 57152162210) tailBranch81337 tailBranch82233

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34105960913)`. -/
def tailBranch82245 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34105960913) (Tr.node (17179869184, 31081881169) (Tr.node (17179869184,
    30146035825) (Tr.node (17179869184, 29602471009) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503253979) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29843437813) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29530397570) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30583947958) (Tr.node (17179869184, 29665675386) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519921826) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033576396) (Tr.node (17179869184, 29490692651) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554641236) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch82246 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch82245 tailBranch78661

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch82247 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch80454 tailBranch82246

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 56893903635)`. -/
def tailBranch82248 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 56893903635) tailBranch81351 tailBranch82247

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34103347053)`. -/
def tailBranch82259 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34103347053) (Tr.node (17179869184, 31081879530) (Tr.node (17179869184,
    30146033330) (Tr.node (17179869184, 29602431282) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503253972) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29842698664) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29530244545) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30583777513) (Tr.node (17179869184, 29665233949) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519849581) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033575186) (Tr.node (17179869184, 29490668251) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554590843) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch82260 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch82259 tailBranch78675

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch82261 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch80468 tailBranch82260

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 56639913992)`. -/
def tailBranch82262 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 56639913992) tailBranch81365 tailBranch82261

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34094556443)`. -/
def tailBranch82273 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34094556443) (Tr.node (17179869184, 31081749929) (Tr.node (17179869184,
    30146012138) (Tr.node (17179869184, 29602403065) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503253965) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29841872338) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29530091552) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30583607195) (Tr.node (17179869184, 29664842522) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519787217) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033574190) (Tr.node (17179869184, 29490639050) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554551467) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch82274 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch82273 tailBranch78689

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch82275 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch80482 tailBranch82274

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 56639893876)`. -/
def tailBranch82276 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 56639893876) tailBranch81379 tailBranch82275

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34076027069)`. -/
def tailBranch82287 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34076027069) (Tr.node (17179869184, 31081289229) (Tr.node (17179869184,
    30145990957) (Tr.node (17179869184, 29602384389) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503253957) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29841133673) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29529955364) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30583540949) (Tr.node (17179869184, 29664401360) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519715001) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033573195) (Tr.node (17179869184, 29490609853) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554521746) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch82288 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch82287 tailBranch78703

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch82289 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch80496 tailBranch82288

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 56401969326)`. -/
def tailBranch82290 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 56401969326) tailBranch81393 tailBranch82289

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34067266596)`. -/
def tailBranch82301 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34067266596) (Tr.node (17179869184, 31081159664) (Tr.node (17179869184,
    30145988455) (Tr.node (17179869184, 29602373289) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503253763) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29840307953) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29529802437) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30583370980) (Tr.node (17179869184, 29664010149) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519642798) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033572201) (Tr.node (17179869184, 29490585463) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554500322) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch82302 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch82301 tailBranch78717

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 56167791775)`. -/
def tailBranch82303 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 56167791775) tailBranch80510 tailBranch82302

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch82304 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch82303 tailBranch81407

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34058533458)`. -/
def tailBranch82315 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34058533458) (Tr.node (17179869184, 31081030254) (Tr.node (17179869184,
    30145985955) (Tr.node (17179869184, 29602362192) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503253569) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29839482519) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29529649540) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30583201137) (Tr.node (17179869184, 29663619053) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519570608) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033571207) (Tr.node (17179869184, 29490561076) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554478902) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch82316 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch82315 tailBranch78731

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 55937245030)`. -/
def tailBranch82317 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 55937245030) tailBranch80524 tailBranch82316

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch82318 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch82317 tailBranch81421

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34055892693)`. -/
def tailBranch82329 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34055892693) (Tr.node (17179869184, 31080901000) (Tr.node (17179869184,
    30145964838) (Tr.node (17179869184, 29602343535) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503253562) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29838744564) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29529513428) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30582880091) (Tr.node (17179869184, 29663228073) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519508284) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033570007) (Tr.node (17179869184, 29490531895) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554464418) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch82330 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch82329 tailBranch78745

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 55062831137)`. -/
def tailBranch82331 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 55062831137) tailBranch80538 tailBranch82330

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch82332 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch82331 tailBranch81435

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34047237914)`. -/
def tailBranch82343 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34047237914) (Tr.node (17179869184, 31080444055) (Tr.node (17179869184,
    30145906985) (Tr.node (17179869184, 29602324883) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503253190) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29837919735) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29529360597) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30582360442) (Tr.node (17179869184, 29662787477) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519455098) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033559857) (Tr.node (17179869184, 29490497490) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554449937) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch82344 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch82343 tailBranch78759

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54832648480)`. -/
def tailBranch82345 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54832648480) tailBranch80552 tailBranch82344

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch82346 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch82345 tailBranch81449

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34044600244)`. -/
def tailBranch82357 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34044600244) (Tr.node (17179869184, 31080314837) (Tr.node (17179869184,
    30145849164) (Tr.node (17179869184, 29602296728) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503251903) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29837095191) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29529224537) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30581594997) (Tr.node (17179869184, 29662396712) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519410323) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033558656) (Tr.node (17179869184, 29490468316) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554435459) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch82358 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch82357 tailBranch78773

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54831211280)`. -/
def tailBranch82359 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54831211280) tailBranch80566 tailBranch82358

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch82360 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch82359 tailBranch81463

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34041970703)`. -/
def tailBranch82371 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34041970703) (Tr.node (17179869184, 31080185775) (Tr.node (17179869184,
    30145791373) (Tr.node (17179869184, 29602268580) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503250616) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29836270933) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29529088504) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30580830120) (Tr.node (17179869184, 29662006063) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519365555) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033557456) (Tr.node (17179869184, 29490439148) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554420985) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch82372 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch82371 tailBranch78787

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54829795061)`. -/
def tailBranch82373 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54829795061) tailBranch80580 tailBranch82372

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch82374 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch82373 tailBranch81477

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch82375 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch81926 tailBranch82374

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34039349240)`. -/
def tailBranch82385 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34039349240) (Tr.node (17179869184, 31080056866) (Tr.node (17179869184,
    30145770257) (Tr.node (17179869184, 29602249937) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503247864) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29835533913) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29528968255) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30579772920) (Tr.node (17179869184, 29661565886) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519320796) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033556473) (Tr.node (17179869184, 29490404760) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554399596) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch82386 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch82385 tailBranch78801

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54621143406)`. -/
def tailBranch82387 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54621143406) tailBranch80594 tailBranch82386

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch82388 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch82387 tailBranch81491

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch82389 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch81940 tailBranch82388

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34039245923)`. -/
def tailBranch82399 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34039245923) (Tr.node (17179869184, 31080054893) (Tr.node (17179869184,
    30145749153) (Tr.node (17179869184, 29602238846) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503245112) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29834879197) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29528832280) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30578716502) (Tr.node (17179869184, 29661073257) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519283717) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033555276) (Tr.node (17179869184, 29490364727) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554385127) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch82400 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch82399 tailBranch78815

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54619290608)`. -/
def tailBranch82401 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54619290608) tailBranch80608 tailBranch82400

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch82402 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch82401 tailBranch81505

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch82403 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch81954 tailBranch82402

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34038308297)`. -/
def tailBranch82413 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34038308297) (Tr.node (17179869184, 31079926560) (Tr.node (17179869184,
    30145728059) (Tr.node (17179869184, 29602220215) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503243825) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29834142717) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29528679622) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30577321613) (Tr.node (17179869184, 29660633323) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519238976) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033554079) (Tr.node (17179869184, 29490324700) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554363749) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch82414 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch82413 tailBranch78829

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54490319955)`. -/
def tailBranch82415 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54490319955) tailBranch80622 tailBranch82414

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch82416 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch82415 tailBranch81519

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch82417 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch81968 tailBranch82416

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34037373526)`. -/
def tailBranch82427 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34037373526) (Tr.node (17179869184, 31079798379) (Tr.node (17179869184,
    30145706977) (Tr.node (17179869184, 29602201589) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503242539) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29833406491) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29528526994) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30575927756) (Tr.node (17179869184, 29660193519) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519194243) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033552883) (Tr.node (17179869184, 29490284679) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554342377) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch82428 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch82427 tailBranch78843

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54363128265)`. -/
def tailBranch82429 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54363128265) tailBranch80636 tailBranch82428

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch82430 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch82429 tailBranch81533

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch82431 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch81982 tailBranch82430

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34032342995)`. -/
def tailBranch82441 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34032342995) (Tr.node (17179869184, 31079670351) (Tr.node (17179869184,
    30145649439) (Tr.node (17179869184, 29602173490) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503242167) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29832670521) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29528391096) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30574873213) (Tr.node (17179869184, 29659701356) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519157181) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033551907) (Tr.node (17179869184, 29490238589) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554321009) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch82442 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch82441 tailBranch78857

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53815961573)`. -/
def tailBranch82443 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53815961573) tailBranch80650 tailBranch82442

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch82444 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch82443 tailBranch81547

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch82445 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch81996 tailBranch82444

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34020014428)`. -/
def tailBranch82455 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34020014428) (Tr.node (17179869184, 31079668288) (Tr.node (17179869184,
    30145628365) (Tr.node (17179869184, 29602133985) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503240881) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29831934805) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29528270950) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30573481681) (Tr.node (17179869184, 29659209338) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519120125) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033542493) (Tr.node (17179869184, 29490198579) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554306549) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch82456 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch82455 tailBranch78871

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53688516837)`. -/
def tailBranch82457 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53688516837) tailBranch80664 tailBranch82456

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch82458 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch82457 tailBranch81561

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch82459 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch82010 tailBranch82458

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34014997076)`. -/
def tailBranch82469 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34014997076) (Tr.node (17179869184, 31079597417) (Tr.node (17179869184,
    30145625808) (Tr.node (17179869184, 29602094489) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503240509) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29831199343) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29528135110) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30571707111) (Tr.node (17179869184, 29658662083) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519090015) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033516005) (Tr.node (17179869184, 29490158576) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554297649) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch82470 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch82469 tailBranch78885

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53562760162)`. -/
def tailBranch82471 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53562760162) tailBranch80678 tailBranch82470

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch82472 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch82471 tailBranch81575

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch82473 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch82024 tailBranch82472

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34009994814)`. -/
def tailBranch82483 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34009994814) (Tr.node (17179869184, 31079526630) (Tr.node (17179869184,
    30145623252) (Tr.node (17179869184, 29602055004) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503240137) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29830464136) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29527999297) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30569933848) (Tr.node (17179869184, 29658114989) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519059910) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033489529) (Tr.node (17179869184, 29490118579) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554288752) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch82484 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch82483 tailBranch78899

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53438647411)`. -/
def tailBranch82485 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53438647411) tailBranch80692 tailBranch82484

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch82486 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch82485 tailBranch81589

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch82487 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch82038 tailBranch82486

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34005007551)`. -/
def tailBranch82497 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34005007551) (Tr.node (17179869184, 31079455926) (Tr.node (17179869184,
    30145621328) (Tr.node (17179869184, 29602002194) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503240129) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29829810840) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29527863512) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30567732354) (Tr.node (17179869184, 29657623373) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519036026) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033437389) (Tr.node (17179869184, 29490072520) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554284068) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch82498 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch82497 tailBranch78913

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53438612564)`. -/
def tailBranch82499 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53438612564) tailBranch80706 tailBranch82498

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch82500 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch82499 tailBranch81603

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch82501 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch82052 tailBranch82500

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33992905298)`. -/
def tailBranch82511 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33992905298) (Tr.node (17179869184, 31079385306) (Tr.node (17179869184,
    30145618780) (Tr.node (17179869184, 29601934134) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503239758) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29829234566) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29527743454) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30565961404) (Tr.node (17179869184, 29657184238) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519012146) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033351004) (Tr.node (17179869184, 29490019974) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554275176) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch82512 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch82511 tailBranch78927

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53320795053)`. -/
def tailBranch82513 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53320795053) tailBranch80720 tailBranch82512

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch82514 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch82513 tailBranch81617

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch82515 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch82066 tailBranch82514

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33970655140)`. -/
def tailBranch82525 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33970655140) (Tr.node (17179869184, 31079314770) (Tr.node (17179869184,
    30145616862) (Tr.node (17179869184, 29601848903) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503239386) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29828581748) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29527638150) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30564191756) (Tr.node (17179869184, 29656794597) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29518982060) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033221815) (Tr.node (17179869184, 29489960516) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554260739) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch82526 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch82525 tailBranch78941

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 52853490187)`. -/
def tailBranch82527 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 52853490187) tailBranch80734 tailBranch82526

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch82528 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch82527 tailBranch81631

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 67016459577)`. -/
def tailBranch82529 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 67016459577) tailBranch82080 tailBranch82528

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33948471104)`. -/
def tailBranch82539 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33948471104) (Tr.node (17179869184, 31079244316) (Tr.node (17179869184,
    30145614945) (Tr.node (17179869184, 29601763693) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503239015) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29827929155) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29527532867) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30562423409) (Tr.node (17179869184, 29656405069) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29518951979) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033092679) (Tr.node (17179869184, 29489901067) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554246305) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch82540 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch82539 tailBranch78955

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 52391990500)`. -/
def tailBranch82541 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 52391990500) tailBranch80748 tailBranch82540

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch82542 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch82541 tailBranch81645

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 60507100976)`. -/
def tailBranch82543 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 60507100976) tailBranch82094 tailBranch82542

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33936425413)`. -/
def tailBranch82553 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33936425413) (Tr.node (17179869184, 31078915306) (Tr.node (17179869184,
    30145595935) (Tr.node (17179869184, 29601695678) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503239007) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29827195361) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29527441360) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30561037183) (Tr.node (17179869184, 29655966351) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29518928110) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30032963598) (Tr.node (17179869184, 29489834284) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554224996) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch82554 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch82553 tailBranch78969

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 51936153529)`. -/
def tailBranch82555 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 51936153529) tailBranch80762 tailBranch82554

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch82556 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch82555 tailBranch81659

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 60500995781)`. -/
def tailBranch82557 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 60500995781) tailBranch82108 tailBranch82556

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33924415307)`. -/
def tailBranch82567 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33924415307) (Tr.node (17179869184, 31078586684) (Tr.node (17179869184,
    30145594015) (Tr.node (17179869184, 29601610516) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503238816) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29826461821) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29527336122) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30559986162) (Tr.node (17179869184, 29655475550) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29518898042) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30032877310) (Tr.node (17179869184, 29489759742) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554195482) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch82568 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch82567 tailBranch78983

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 51815659838)`. -/
def tailBranch82569 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 51815659838) tailBranch80776 tailBranch82568

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch82570 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch82569 tailBranch81673

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 60495220763)`. -/
def tailBranch82571 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 60495220763) tailBranch82122 tailBranch82570

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33902495230)`. -/
def tailBranch82581 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33902495230) (Tr.node (17179869184, 31077812014) (Tr.node (17179869184,
    30145592097) (Tr.node (17179869184, 29601506293) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503237896) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29825809849) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29527244649) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30558602232) (Tr.node (17179869184, 29654984893) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29518861063) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30032748356) (Tr.node (17179869184, 29489692978) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554174181) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch82582 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch82581 tailBranch78997

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 51375901540)`. -/
def tailBranch82583 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 51375901540) tailBranch80790 tailBranch82582

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch82584 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch82583 tailBranch81687

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 56655513447)`. -/
def tailBranch82585 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 56655513447) tailBranch82136 tailBranch82584

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33880639530)`. -/
def tailBranch82595 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33880639530) (Tr.node (17179869184, 31077038254) (Tr.node (17179869184,
    30145590180) (Tr.node (17179869184, 29601402097) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503236976) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29825158102) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29527153195) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30557219315) (Tr.node (17179869184, 29654494379) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29518824090) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30032619457) (Tr.node (17179869184, 29489626225) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554152885) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch82596 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch82595 tailBranch79011

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50941347603)`. -/
def tailBranch82597 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50941347603) tailBranch80804 tailBranch82596

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch82598 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch82597 tailBranch81701

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 53003185156)`. -/
def tailBranch82599 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 53003185156) tailBranch82150 tailBranch82598

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch82600 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch82599 tailBranch82375

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33846078427)`. -/
def tailBranch82609 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33846078427) (Tr.node (17179869184, 31076709962) (Tr.node (17179869184,
    30145571251) (Tr.node (17179869184, 29601297927) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503236785) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29824583013) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29527061759) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30555458918) (Tr.node (17179869184, 29654056131) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29518779497) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30032439442) (Tr.node (17179869184, 29489566817) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554131594) .nil .nil) .nil)))

end TernaryGoldbach.MinorArcs.G2TailNum
