/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.T2Kernel

/-! # Shared branches of the rounded tail weights -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.G2TailNum

open TernaryGoldbach.MinorArcs.T2K (Tr)

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 53003185156)`. -/
def tailBranch4183 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 53003185156) (Tr.node (17179869184, 59354404487) (Tr.node (17179869184,
    42501606009) (Tr.node (17179869184, 35298063073) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 33531234753) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    39852136244) (Tr.node (17179869184, 33294828098) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 34126876329) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    50941347603) (Tr.node (17179869184, 37498762318) (Tr.node (17179869184, 32911760019) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 33880639530) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 40852446677) (Tr.node (17179869184, 33421063140) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 35215174261) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 52990200922)`. -/
def tailBranch4193 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 52990200922) (Tr.node (17179869184, 58929135870) (Tr.node (17179869184,
    42169300240) (Tr.node (17179869184, 35297986997) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 33531228088) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    39817736109) (Tr.node (17179869184, 33289556689) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 34125524077) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    50819982877) (Tr.node (17179869184, 37495755268) (Tr.node (17179869184, 32902527804) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 33846078427) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 40783983280) (Tr.node (17179869184, 33416993669) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 35206001234) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 50669042356)`. -/
def tailBranch4203 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 50669042356) (Tr.node (17179869184, 58511670788) (Tr.node (17179869184,
    42020150900) (Tr.node (17179869184, 35295096646) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 33530282143) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    39737595750) (Tr.node (17179869184, 33279790070) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 34125468526) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    50817983282) (Tr.node (17179869184, 37478414075) (Tr.node (17179869184, 32888212262) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 33811618233) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 40715974792) (Tr.node (17179869184, 33415821275) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 35204100250) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 50667487166)`. -/
def tailBranch4213 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 50667487166) (Tr.node (17179869184, 58509024506) (Tr.node (17179869184,
    41980504147) (Tr.node (17179869184, 35295025506) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 33529338717) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    39703372985) (Tr.node (17179869184, 33264182941) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 34122827026) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    50754478517) (Tr.node (17179869184, 37435224331) (Tr.node (17179869184, 32879009580) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 33777258359) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 40699045548) (Tr.node (17179869184, 33411780977) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 35202206068) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 50665995471)`. -/
def tailBranch4223 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 50665995471) (Tr.node (17179869184, 58506425063) (Tr.node (17179869184,
    41941186417) (Tr.node (17179869184, 35294954652) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 33528397797) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    39669335710) (Tr.node (17179869184, 33248611244) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 34120193979) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    50691691336) (Tr.node (17179869184, 37392234079) (Tr.node (17179869184, 32869826376) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 33742998224) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 40682227316) (Tr.node (17179869184, 33407750569) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 35200318638) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 50664562289)`. -/
def tailBranch4233 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 50664562289) (Tr.node (17179869184, 58248709796) (Tr.node (17179869184,
    41902192292) (Tr.node (17179869184, 35290090666) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 33528392490) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    39661549026) (Tr.node (17179869184, 33233074816) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 34111213540) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    50690294537) (Tr.node (17179869184, 37312568161) (Tr.node (17179869184, 32864600940) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 33721329082) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 40665518650) (Tr.node (17179869184, 33406576970) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 35191380678) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 49133022635)`. -/
def tailBranch4243 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 49133022635) (Tr.node (17179869184, 57152162210) (Tr.node (17179869184,
    41901868767) (Tr.node (17179869184, 35285246096) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 33528387197) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    39628064923) (Tr.node (17179869184, 33210438793) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 34108583058) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    50688913173) (Tr.node (17179869184, 37185493764) (Tr.node (17179869184, 32855465888) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 33687306763) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 40665510789) (Tr.node (17179869184, 33406550215) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 35170275862) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 47657187841)`. -/
def tailBranch4253 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 47657187841) (Tr.node (17179869184, 56893903635) (Tr.node (17179869184,
    41876718170) (Tr.node (17179869184, 35285167704) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 33527464277) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    39620272119) (Tr.node (17179869184, 33179412200) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 34105960913) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    50631215612) (Tr.node (17179869184, 37000576351) (Tr.node (17179869184, 32846350048) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 33665730679) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 40649224561) (Tr.node (17179869184, 33405387139) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 35131996631) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 46233147546)`. -/
def tailBranch4263 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 46233147546) (Tr.node (17179869184, 56639913992) (Tr.node (17179869184,
    41851769587) (Tr.node (17179869184, 35285089622) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 33526543783) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    39612520656) (Tr.node (17179869184, 33148455408) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 34103347053) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    50574141820) (Tr.node (17179869184, 36816497568) (Tr.node (17179869184, 32837253338) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 33644216506) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 40633042400) (Tr.node (17179869184, 33404226882) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 35093851950) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 46225086814)`. -/
def tailBranch4273 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 46225086814) (Tr.node (17179869184, 56639893876) (Tr.node (17179869184,
    41827019801) (Tr.node (17179869184, 35280368197) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 33526539287) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    39604810097) (Tr.node (17179869184, 33125937026) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 34094556443) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    50318197363) (Tr.node (17179869184, 36565069206) (Tr.node (17179869184, 32828175679) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 33632228599) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 40633023417) (Tr.node (17179869184, 33400289430) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 35033795181) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 45338791172)`. -/
def tailBranch4283 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 45338791172) (Tr.node (17179869184, 56401969326) (Tr.node (17179869184,
    41802465666) (Tr.node (17179869184, 35263953968) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 33525355174) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    39572561351) (Tr.node (17179869184, 33110488313) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 34076027069) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    49729520818) (Tr.node (17179869184, 36382363349) (Tr.node (17179869184, 32822976804) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 33620274894) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 40617240155) (Tr.node (17179869184, 33396361476) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 34947079704) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch4293 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (34359738368, 41702404677) (Tr.node (17179869184, 48682784597) (Tr.node
    (17179869184, 36256965421) (Tr.node (17179869184, 32813946156) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 33608355197) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 40557026794) (Tr.node (17179869184, 33388058916) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 34887356024) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 56167791775) (Tr.node (17179869184, 39499450992) (Tr.node (17179869184,
    33100758570) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 34067266596) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 41802317817) (Tr.node (17179869184, 33525350338)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 35259237548) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch4303 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (34359738368, 38177924936) (Tr.node (17179869184, 47646895579) (Tr.node
    (17179869184, 36132126061) (Tr.node (17179869184, 32804934303) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 33596469314) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 40497188596) (Tr.node (17179869184, 33379776290) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 34827839359) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 55937245030) (Tr.node (17179869184, 39426720428) (Tr.node (17179869184,
    33091050522) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 34058533458) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 41802171118) (Tr.node (17179869184, 33525345514)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 35254539516) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch4313 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (34359738368, 37264160492) (Tr.node (17179869184, 47068293000) (Tr.node
    (17179869184, 36007840313) (Tr.node (17179869184, 32799754090) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 33591210641) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 40366305594) (Tr.node (17179869184, 33365563958) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 34768528279) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 55062831137) (Tr.node (17179869184, 39297944429) (Tr.node (17179869184,
    33075732997) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 34055892693) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 41778980782) (Tr.node (17179869184, 33524462047)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 35254441362) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch4323 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (34359738368, 37256474546) (Tr.node (17179869184, 46495564660) (Tr.node
    (17179869184, 35829168689) (Tr.node (17179869184, 32797342132) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 33589898982) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 40236228031) (Tr.node (17179869184, 33357308624) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 34683304980) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 54832648480) (Tr.node (17179869184, 39225713605) (Tr.node (17179869184,
    33060449472) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 34047237914) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 41778865018) (Tr.node (17179869184, 33524457603)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 35252110978) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch4333 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (34359738368, 36721125082) (Tr.node (17179869184, 45928592482) (Tr.node
    (17179869184, 35705756599) (Tr.node (17179869184, 32792190115) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 33584684609) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 40176788700) (Tr.node (17179869184, 33353385190) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 34624319530) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 54831211280) (Tr.node (17179869184, 39098580488) (Tr.node (17179869184,
    33050783892) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 34044600244) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 41749513580) (Tr.node (17179869184, 33524453171)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 35252017954) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch4343 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (34359738368, 36200444588) (Tr.node (17179869184, 45367261911) (Tr.node
    (17179869184, 35582884607) (Tr.node (17179869184, 32787048732) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 33579484863) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 40117710704) (Tr.node (17179869184, 33349471087) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 34565535739) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 54829795061) (Tr.node (17179869184, 38972094362) (Tr.node (17179869184,
    33041139671) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 34041970703) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 41720383665) (Tr.node (17179869184, 33524448750)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 35251925288) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch4344 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch4183 tailBranch4343

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch4353 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (34359738368, 36198758414) (Tr.node (17179869184, 45108774239) (Tr.node
    (17179869184, 35504360313) (Tr.node (17179869184, 32784642515) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 33578169645) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 40101156232) (Tr.node (17179869184, 33348275632) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 34481375321) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 54621143406) (Tr.node (17179869184, 38776825810) (Tr.node (17179869184,
    33035797925) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 34039349240) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 41720213760) (Tr.node (17179869184, 33523588741)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 35251832976) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch4354 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch4193 tailBranch4353

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch4363 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (34359738368, 35732226025) (Tr.node (17179869184, 45034626924) (Tr.node
    (17179869184, 35460041032) (Tr.node (17179869184, 32782241245) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 33573013236) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 40043117265) (Tr.node (17179869184, 33344388300) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 34397500677) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 54619290608) (Tr.node (17179869184, 38582540984) (Tr.node (17179869184,
    33033486242) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 34039245923) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 41699975431) (Tr.node (17179869184, 33523584673)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 35247420600) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch4364 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch4203 tailBranch4363

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch4373 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 67708721175) (Tr.node (17179869184, 45032967219) (Tr.node
    (17179869184, 35440040791) (Tr.node (17179869184, 32777144720) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 33571698165) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 40026588004) (Tr.node (17179869184, 33340510147) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 34339156900) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 54490319955) (Tr.node (17179869184, 38306383649) (Tr.node (17179869184,
    33028175929) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 34038308297) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 41679886464) (Tr.node (17179869184, 33522482480)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 35247324813) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 110219816452)`. -/
def tailBranch4374 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 110219816452) tailBranch4213 tailBranch4373

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch4383 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 64045733940) (Tr.node (17179869184, 45031323397) (Tr.node
    (17179869184, 35420126572) (Tr.node (17179869184, 32772058629) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 33570386742) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 40010156840) (Tr.node (17179869184, 33336641130) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 34281009897) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 54363128265) (Tr.node (17179869184, 38031603663) (Tr.node (17179869184,
    33022877248) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 34037373526) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 41659944670) (Tr.node (17179869184, 33521383094)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 35247229388) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 109908892417)`. -/
def tailBranch4384 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 109908892417) tailBranch4223 tailBranch4383

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch4393 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 63090765716) (Tr.node (17179869184, 44997704789) (Tr.node
    (17179869184, 35414789905) (Tr.node (17179869184, 32769663118) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 33569078946) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 39993822616) (Tr.node (17179869184, 33332781206) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 34223058347) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 53815961573) (Tr.node (17179869184, 37839467127) (Tr.node (17179869184,
    33013391592) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 34032342995) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 41659854772) (Tr.node (17179869184, 33517279116)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 35242922819) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 109630761389)`. -/
def tailBranch4394 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 109630761389) tailBranch4233 tailBranch4393

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch4403 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 63083626260) (Tr.node (17179869184, 44996256144) (Tr.node
    (17179869184, 35409475997) (Tr.node (17179869184, 32767272492) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 33564021128) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 39993471332) (Tr.node (17179869184, 33331581828) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 34185628575) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 53688516837) (Tr.node (17179869184, 37714633271) (Tr.node (17179869184,
    33008108202) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 34020014428) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 41634890113) (Tr.node (17179869184, 33508290021)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 35242823985) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 86923850639)`. -/
def tailBranch4404 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 86923850639) tailBranch4243 tailBranch4403

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch4413 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 62495028173) (Tr.node (17179869184, 44964004112) (Tr.node
    (17179869184, 35389976171) (Tr.node (17179869184, 32762230327) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 33558977224) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 39993122096) (Tr.node (17179869184, 33327747910) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 34164160668) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 53562760162) (Tr.node (17179869184, 37642198939) (Tr.node (17179869184,
    33002836309) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 34014997076) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 41542236021) (Tr.node (17179869184, 33492563925)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 35238576729) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 86923376067)`. -/
def tailBranch4414 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 86923376067) tailBranch4253 tailBranch4413

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch4423 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 61919658134) (Tr.node (17179869184, 44932049338) (Tr.node
    (17179869184, 35370558798) (Tr.node (17179869184, 32757198399) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 33553947157) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 39992774885) (Tr.node (17179869184, 33323922939) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 34142764203) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 53438647411) (Tr.node (17179869184, 37570118810) (Tr.node (17179869184,
    32997575865) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 34009994814) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 41450241394) (Tr.node (17179869184, 33476877491)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 35234345292) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 86922939503)`. -/
def tailBranch4424 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 86922939503) tailBranch4263 tailBranch4423

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(68719476736, 98112967458)`. -/
def tailBranch4425 : Tr (ℕ × ℕ) :=
  Tr.node (68719476736, 98112967458) tailBranch4424 tailBranch4344

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch4433 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 61356934621) (Tr.node (17179869184, 44780367088) (Tr.node
    (17179869184, 35328489401) (Tr.node (17179869184, 32754813550) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 33542837956) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 39985154378) (Tr.node (17179869184, 33322723151) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 34132789985) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 53438612564) (Tr.node (17179869184, 37535624757) (Tr.node (17179869184,
    32988203348) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 34005007551) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 41425154676) (Tr.node (17179869184, 33467927060)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 35234239300) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 74016607389)`. -/
def tailBranch4434 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 74016607389) tailBranch4273 tailBranch4433

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(68719476736, 95165047638)`. -/
def tailBranch4435 : Tr (ℕ × ℕ) :=
  Tr.node (68719476736, 95165047638) tailBranch4434 tailBranch4354

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch4443 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 61356199286) (Tr.node (17179869184, 44424736831) (Tr.node
    (17179869184, 35309157917) (Tr.node (17179869184, 32749808279) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 33537821986) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 39948286605) (Tr.node (17179869184, 33322666058) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 34129898425) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 53320795053) (Tr.node (17179869184, 37524855622) (Tr.node (17179869184,
    32982958025) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 33992905298) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 41424914378) (Tr.node (17179869184, 33452338459)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 35234133699) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 73946059550)`. -/
def tailBranch4444 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 73946059550) tailBranch4283 tailBranch4443

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 110572313052)`. -/
def tailBranch4445 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 110572313052) tailBranch4444 tailBranch4364

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 67016459577)`. -/
def tailBranch4453 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 67016459577) (Tr.node (17179869184, 60840684598) (Tr.node (17179869184,
    44274327414) (Tr.node (17179869184, 35303752979) (Tr.node (17179869184, 32744813111) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 33536494485) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 39911628905) (Tr.node (17179869184, 33322289677) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 34129834759) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 52853490187) (Tr.node (17179869184, 37514138387) (Tr.node (17179869184,
    32973636069) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 33970655140) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 41409190848) (Tr.node (17179869184, 33443418484)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 35232217635) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch4454 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch4453 tailBranch4293

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch4455 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch4374 tailBranch4454

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 60507100976)`. -/
def tailBranch4463 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 60507100976) (Tr.node (17179869184, 60335799840) (Tr.node (17179869184,
    44125254987) (Tr.node (17179869184, 35298370515) (Tr.node (17179869184, 32739828003) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 33535170587) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 39875178899) (Tr.node (17179869184, 33321914165) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 34129771302) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 52391990500) (Tr.node (17179869184, 37503472554) (Tr.node (17179869184,
    32964334182) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 33948471104) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 41393576131) (Tr.node (17179869184, 33434520781)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 35230308601) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch4464 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch4463 tailBranch4303

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch4465 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch4384 tailBranch4464

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch4466 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch4425 tailBranch4465

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 60500995781)`. -/
def tailBranch4473 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 60500995781) (Tr.node (17179869184, 59841115476) (Tr.node (17179869184,
    43783261201) (Tr.node (17179869184, 35298293179) (Tr.node (17179869184, 32737449453) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 33533850271) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 39867422529) (Tr.node (17179869184, 33319787380) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 34128379716) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 51936153529) (Tr.node (17179869184, 37502930838) (Tr.node (17179869184,
    32949840297) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 33936425413) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 41324686109) (Tr.node (17179869184, 33430401233)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 35220889824) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch4474 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch4473 tailBranch4313

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch4475 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch4394 tailBranch4474

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(274877906944, 444918075802)`. -/
def tailBranch4476 : Tr (ℕ × ℕ) :=
  Tr.node (274877906944, 444918075802) tailBranch4435 tailBranch4475

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 60495220763)`. -/
def tailBranch4483 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 60495220763) (Tr.node (17179869184, 59356227488) (Tr.node (17179869184,
    43174824277) (Tr.node (17179869184, 35298216161) (Tr.node (17179869184, 32732490496) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 33533844459) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 39867236843) (Tr.node (17179869184, 33314497303) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 34126992671) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 51815659838) (Tr.node (17179869184, 37499798650) (Tr.node (17179869184,
    32940568365) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 33924415307) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 41166203321) (Tr.node (17179869184, 33429232313)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 35218977712) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch4484 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch4483 tailBranch4323

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch4485 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch4404 tailBranch4484

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(137438953472, 152299416690)`. -/
def tailBranch4486 : Tr (ℕ × ℕ) :=
  Tr.node (137438953472, 152299416690) tailBranch4445 tailBranch4485

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(549755813888, 1483286220167)`. -/
def tailBranch4487 : Tr (ℕ × ℕ) :=
  Tr.node (549755813888, 1483286220167) tailBranch4486 tailBranch4466

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 56655513447)`. -/
def tailBranch4493 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 56655513447) (Tr.node (17179869184, 59355307223) (Tr.node (17179869184,
    42836764224) (Tr.node (17179869184, 35298139460) (Tr.node (17179869184, 32724029700) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 33532537852) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 39859665570) (Tr.node (17179869184, 33304651422) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 34126934406) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 51375901540) (Tr.node (17179869184, 37499279262) (Tr.node (17179869184,
    32926148803) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 33902495230) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 41008795001) (Tr.node (17179869184, 33425142671)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 35217072541) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch4494 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch4493 tailBranch4333

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(68719476736, 188312024189)`. -/
def tailBranch4495 : Tr (ℕ × ℕ) :=
  Tr.node (68719476736, 188312024189) tailBranch4414 tailBranch4494

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch4496 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch4495 tailBranch4455

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch4497 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch4476 tailBranch4496

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch4498 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch4487 tailBranch4497

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 64045733940)`. -/
def tailBranch9288 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 64045733940) (Tr.node (17179869184, 45031323397) (Tr.node (17179869184,
    35420126572) (Tr.node (17179869184, 32772058629) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 31126083136) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    33570386742) (Tr.node (17179869184, 31072174994) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 31724610319) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    40010156840) (Tr.node (17179869184, 33336641130) (Tr.node (17179869184, 31010758401) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 31326326049) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 34281009897) (Tr.node (17179869184, 31099897069) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 32560228626) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 63090765716)`. -/
def tailBranch9299 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 63090765716) (Tr.node (17179869184, 44997704789) (Tr.node (17179869184,
    35414789905) (Tr.node (17179869184, 32769663118) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 31125391244) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    33569078946) (Tr.node (17179869184, 31070851523) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 31724532263) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    39993822616) (Tr.node (17179869184, 33332781206) (Tr.node (17179869184, 31008123646) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 31314679295) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 34223058347) (Tr.node (17179869184, 31099028862) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 32544505313) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 63083626260)`. -/
def tailBranch9310 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 63083626260) (Tr.node (17179869184, 44996256144) (Tr.node (17179869184,
    35409475997) (Tr.node (17179869184, 32767272492) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 31125182461) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    33564021128) (Tr.node (17179869184, 31070121223) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 31723930770) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    39993471332) (Tr.node (17179869184, 33331581828) (Tr.node (17179869184, 31006282673) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 31299945668) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 34185628575) (Tr.node (17179869184, 31098161726) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 32523834505) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 62495028173)`. -/
def tailBranch9321 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 62495028173) (Tr.node (17179869184, 44964004112) (Tr.node (17179869184,
    35389976171) (Tr.node (17179869184, 32762230327) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 31124973956) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    33558977224) (Tr.node (17179869184, 31069391757) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 31722317537) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    39993122096) (Tr.node (17179869184, 33327747910) (Tr.node (17179869184, 31003654443) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 31281773356) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 34164160668) (Tr.node (17179869184, 31097801257) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 32508159466) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 61919658134)`. -/
def tailBranch9332 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 61919658134) (Tr.node (17179869184, 44932049338) (Tr.node (17179869184,
    35370558798) (Tr.node (17179869184, 32757198399) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 31124765731) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    33553947157) (Tr.node (17179869184, 31068663123) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 31720706904) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    39992774885) (Tr.node (17179869184, 33323922939) (Tr.node (17179869184, 31001029008) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 31263627592) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 34142764203) (Tr.node (17179869184, 31097441232) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 32492512595) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 61356934621)`. -/
def tailBranch9343 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 61356934621) (Tr.node (17179869184, 44780367088) (Tr.node (17179869184,
    35328489401) (Tr.node (17179869184, 32754813550) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 31124758684) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    33542837956) (Tr.node (17179869184, 31068350151) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 31719098863) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    39985154378) (Tr.node (17179869184, 33322723151) (Tr.node (17179869184, 30999192376) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 31248948902) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 34132789985) (Tr.node (17179869184, 31096578801) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 32481142545) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 61356199286)`. -/
def tailBranch9354 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 61356199286) (Tr.node (17179869184, 44424736831) (Tr.node (17179869184,
    35309157917) (Tr.node (17179869184, 32749808279) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 31124751646) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    33537821986) (Tr.node (17179869184, 31067623746) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 31718497546) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    39948286605) (Tr.node (17179869184, 33322666058) (Tr.node (17179869184, 30998002771) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 31234291593) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 34129898425) (Tr.node (17179869184, 31096219176) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 32469792853) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 60840684598)`. -/
def tailBranch9365 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 60840684598) (Tr.node (17179869184, 44274327414) (Tr.node (17179869184,
    35303752979) (Tr.node (17179869184, 32744813111) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 31124545152) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    33536494485) (Tr.node (17179869184, 31066313905) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 31718416670) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    39911628905) (Tr.node (17179869184, 33322289677) (Tr.node (17179869184, 30996170789) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 31222716910) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 34129834759) (Tr.node (17179869184, 31095359607) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 32454246221) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 60335799840)`. -/
def tailBranch9376 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 60335799840) (Tr.node (17179869184, 44125254987) (Tr.node (17179869184,
    35298370515) (Tr.node (17179869184, 32739828003) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 31124338933) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    33535170587) (Tr.node (17179869184, 31065005551) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 31718335924) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    39875178899) (Tr.node (17179869184, 33321914165) (Tr.node (17179869184, 30994340747) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 31211159038) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 34129771302) (Tr.node (17179869184, 31094501092) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 32438727327) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 59841115476)`. -/
def tailBranch9387 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 59841115476) (Tr.node (17179869184, 43783261201) (Tr.node (17179869184,
    35298293179) (Tr.node (17179869184, 32737449453) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 31124331758) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    33533850271) (Tr.node (17179869184, 31064280489) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 31718255307) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    39867422529) (Tr.node (17179869184, 33319787380) (Tr.node (17179869184, 30992512641) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 31202305316) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 34128379716) (Tr.node (17179869184, 31092932085) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 32427424472) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 59356227488)`. -/
def tailBranch9398 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 59356227488) (Tr.node (17179869184, 43174824277) (Tr.node (17179869184,
    35298216161) (Tr.node (17179869184, 32732490496) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 31124126528) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    33533844459) (Tr.node (17179869184, 31063556248) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 31718214012) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    39867236843) (Tr.node (17179869184, 33314497303) (Tr.node (17179869184, 30991326247) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 31195789645) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 34126992671) (Tr.node (17179869184, 31090442499) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 32411968779) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 59355307223)`. -/
def tailBranch9409 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 59355307223) (Tr.node (17179869184, 42836764224) (Tr.node (17179869184,
    35298139460) (Tr.node (17179869184, 32724029700) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 31124119289) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    33532537852) (Tr.node (17179869184, 31063242811) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 31718134091) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    39859665570) (Tr.node (17179869184, 33304651422) (Tr.node (17179869184, 30990642460) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 31186965145) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 34126934406) (Tr.node (17179869184, 31087955951) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 32400699222) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 59354404487)`. -/
def tailBranch9420 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 59354404487) (Tr.node (17179869184, 42501606009) (Tr.node (17179869184,
    35298063073) (Tr.node (17179869184, 32715585808) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 31124112060) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    33531234753) (Tr.node (17179869184, 31062929728) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 31718054298) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    39852136244) (Tr.node (17179869184, 33294828098) (Tr.node (17179869184, 30989959394) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 31178153388) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 34126876329) (Tr.node (17179869184, 31085472433) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 32389449628) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 58929135870)`. -/
def tailBranch9431 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 58929135870) (Tr.node (17179869184, 42169300240) (Tr.node (17179869184,
    35297986997) (Tr.node (17179869184, 32710644406) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 31123908520) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    33531228088) (Tr.node (17179869184, 31062857087) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 31718013822) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    39817736109) (Tr.node (17179869184, 33289556689) (Tr.node (17179869184, 30988777947) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 31169354337) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 34125524077) (Tr.node (17179869184, 31083908093) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 32374091743) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 58511670788)`. -/
def tailBranch9442 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 58511670788) (Tr.node (17179869184, 42020150900) (Tr.node (17179869184,
    35295096646) (Tr.node (17179869184, 32708264387) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 31123901227) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    33530282143) (Tr.node (17179869184, 31062545076) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 31717973411) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    39737595750) (Tr.node (17179869184, 33279790070) (Tr.node (17179869184, 30987597742) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 31162866971) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 34125468526) (Tr.node (17179869184, 31083049979) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 32354005313) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 58509024506)`. -/
def tailBranch9453 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 58509024506) (Tr.node (17179869184, 41980504147) (Tr.node (17179869184,
    35295025506) (Tr.node (17179869184, 32703348586) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 31123698656) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    33529338717) (Tr.node (17179869184, 31062472424) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 31717894856) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    39703372985) (Tr.node (17179869184, 33264182941) (Tr.node (17179869184, 30985786349) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 31158334557) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 34122827026) (Tr.node (17179869184, 31082686683) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 32333954277) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 58506425063)`. -/
def tailBranch9464 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 58506425063) (Tr.node (17179869184, 41941186417) (Tr.node (17179869184,
    35294954652) (Tr.node (17179869184, 32698442530) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 31123496351) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    33528397797) (Tr.node (17179869184, 31062399853) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 31717816426) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    39669335710) (Tr.node (17179869184, 33248611244) (Tr.node (17179869184, 30983976858) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 31153808650) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 34120193979) (Tr.node (17179869184, 31082323828) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 32313938511) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 58248709796)`. -/
def tailBranch9475 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 58248709796) (Tr.node (17179869184, 41902192292) (Tr.node (17179869184,
    35290090666) (Tr.node (17179869184, 32696068409) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 31122835720) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    33528392490) (Tr.node (17179869184, 31062089617) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 31717776812) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    39661549026) (Tr.node (17179869184, 33233074816) (Tr.node (17179869184, 30982799184) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 31150879658) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 34111213540) (Tr.node (17179869184, 31081961413) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 32298665227) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 57152162210)`. -/
def tailBranch9486 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 57152162210) (Tr.node (17179869184, 41901868767) (Tr.node (17179869184,
    35285246096) (Tr.node (17179869184, 32691187588) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 31121455452) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    33528387197) (Tr.node (17179869184, 31062017036) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 31717319015) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    39628064923) (Tr.node (17179869184, 33210438793) (Tr.node (17179869184, 30981622743) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 31149198404) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 34108583058) (Tr.node (17179869184, 31081882810) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 32278728426) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 56893903635)`. -/
def tailBranch9497 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 56893903635) (Tr.node (17179869184, 41876718170) (Tr.node (17179869184,
    35285167704) (Tr.node (17179869184, 32686316385) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 31120795780) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    33527464277) (Tr.node (17179869184, 31061944535) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 31715990344) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    39620272119) (Tr.node (17179869184, 33179412200) (Tr.node (17179869184, 30979820390) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 31148418680) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 34105960913) (Tr.node (17179869184, 31081881169) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 32263500940) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 56639913992)`. -/
def tailBranch9508 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 56639913992) (Tr.node (17179869184, 41851769587) (Tr.node (17179869184,
    35285089622) (Tr.node (17179869184, 32681454761) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 31120136971) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    33526543783) (Tr.node (17179869184, 31061872116) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 31714663761) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    39612520656) (Tr.node (17179869184, 33148455408) (Tr.node (17179869184, 30978019920) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 31147640070) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 34103347053) (Tr.node (17179869184, 31081879530) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 32248300052) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 56639893876)`. -/
def tailBranch9519 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 56639893876) (Tr.node (17179869184, 41827019801) (Tr.node (17179869184,
    35280368197) (Tr.node (17179869184, 32673236257) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 31119479023) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    33526539287) (Tr.node (17179869184, 31061564339) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 31713339258) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    39604810097) (Tr.node (17179869184, 33125937026) (Tr.node (17179869184, 30976845997) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 31145969047) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 34094556443) (Tr.node (17179869184, 31081749929) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 32228484883) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 56401969326)`. -/
def tailBranch9530 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 56401969326) (Tr.node (17179869184, 41802465666) (Tr.node (17179869184,
    35263953968) (Tr.node (17179869184, 32668387953) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 31119275751) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    33525355174) (Tr.node (17179869184, 31061491910) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 31712881308) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    39572561351) (Tr.node (17179869184, 33110488313) (Tr.node (17179869184, 30975050005) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 31144300402) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 34076027069) (Tr.node (17179869184, 31081289229) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 32213329380) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch9541 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 56167791775) (Tr.node (17179869184, 39499450992) (Tr.node
    (17179869184, 33100758570) (Tr.node (17179869184, 30972501897) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 31143523055) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 34067266596) (Tr.node (17179869184, 31081159664) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 32198200211) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 41802317817) (Tr.node (17179869184, 33525350338) (Tr.node (17179869184,
    31061185174) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 31712424074) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 35259237548) (Tr.node (17179869184, 31119267377)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 32666017655) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch9552 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 55937245030) (Tr.node (17179869184, 39426720428) (Tr.node
    (17179869184, 33091050522) (Tr.node (17179869184, 30969956441) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 31142746812) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 34058533458) (Tr.node (17179869184, 31081030254) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 32183097286) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 41802171118) (Tr.node (17179869184, 33525345514) (Tr.node (17179869184,
    31060878780) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 31711967553) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 35254539516) (Tr.node (17179869184, 31119259013)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 32663651982) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch9563 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 55062831137) (Tr.node (17179869184, 39297944429) (Tr.node
    (17179869184, 33075732997) (Tr.node (17179869184, 30967413633) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 31141088249) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 34055892693) (Tr.node (17179869184, 31080901000) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 32171990666) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 41778980782) (Tr.node (17179869184, 33524462047) (Tr.node (17179869184,
    31060806251) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 31711925444) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 35254441362) (Tr.node (17179869184, 31119057372)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 32661290916) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch9574 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 54832648480) (Tr.node (17179869184, 39225713605) (Tr.node
    (17179869184, 33060449472) (Tr.node (17179869184, 30965622966) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 31140313188) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 34047237914) (Tr.node (17179869184, 31080444055) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 32160903245) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 41778865018) (Tr.node (17179869184, 33524457603) (Tr.node (17179869184,
    31060500888) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 31711855860) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 35252110978) (Tr.node (17179869184, 31119048945)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 32660515291) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch9585 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 54831211280) (Tr.node (17179869184, 39098580488) (Tr.node
    (17179869184, 33050783892) (Tr.node (17179869184, 30963834157) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 31140088464) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 34044600244) (Tr.node (17179869184, 31080314837) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 32145893210) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 41749513580) (Tr.node (17179869184, 33524453171) (Tr.node (17179869184,
    31059803242) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 31711321027) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 35252017954) (Tr.node (17179869184, 31118978974)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 32660463599) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch9596 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 54829795061) (Tr.node (17179869184, 38972094362) (Tr.node
    (17179869184, 33041139671) (Tr.node (17179869184, 30962047202) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 31139864057) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 34041970703) (Tr.node (17179869184, 31080185775) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 32130909033) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 41720383665) (Tr.node (17179869184, 33524448750) (Tr.node (17179869184,
    31059106370) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 31710787025) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 35251925288) (Tr.node (17179869184, 31118909093)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 32660412007) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch9607 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 54621143406) (Tr.node (17179869184, 38776825810) (Tr.node
    (17179869184, 33035797925) (Tr.node (17179869184, 30959517453) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 31139094279) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 34039349240) (Tr.node (17179869184, 31080056866) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 32111441859) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 41720213760) (Tr.node (17179869184, 33523588741) (Tr.node (17179869184,
    31057860139) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 31709357193) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 35251832976) (Tr.node (17179869184, 31118900866)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 32660234107) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch9618 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 54619290608) (Tr.node (17179869184, 38582540984) (Tr.node
    (17179869184, 33033486242) (Tr.node (17179869184, 30956118072) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 31137456171) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 34039245923) (Tr.node (17179869184, 31080054893) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 32096501904) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 41699975431) (Tr.node (17179869184, 33523584673) (Tr.node (17179869184,
    31057164290) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 31706603859) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 35247420600) (Tr.node (17179869184, 31118892650)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 32660183280) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch9629 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 54490319955) (Tr.node (17179869184, 38306383649) (Tr.node
    (17179869184, 33028175929) (Tr.node (17179869184, 30953592718) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 31135820364) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 34038308297) (Tr.node (17179869184, 31079926560) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 32077109655) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 41679886464) (Tr.node (17179869184, 33522482480) (Tr.node (17179869184,
    31056858892) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 31702103325) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 35247324813) (Tr.node (17179869184, 31118884445)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 32660007112) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch9640 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 54363128265) (Tr.node (17179869184, 38031603663) (Tr.node
    (17179869184, 33022877248) (Tr.node (17179869184, 30951069972) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 31134186854) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 34037373526) (Tr.node (17179869184, 31079798379) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 32057750584) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 41659944670) (Tr.node (17179869184, 33521383094) (Tr.node (17179869184,
    31056553832) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 31697609731) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 35247229388) (Tr.node (17179869184, 31118876251)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 32659831283) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch9641 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch9288 tailBranch9640

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch9651 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 53815961573) (Tr.node (17179869184, 37839467127) (Tr.node
    (17179869184, 33013391592) (Tr.node (17179869184, 30949288737) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 31133418427) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 34032342995) (Tr.node (17179869184, 31079670351) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 32038424577) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 41659854772) (Tr.node (17179869184, 33517279116) (Tr.node (17179869184,
    31055861322) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 31694864391) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 35242922819) (Tr.node (17179869184, 31118680348)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 32659781853) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch9652 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch9299 tailBranch9651

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch9662 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 53688516837) (Tr.node (17179869184, 37714633271) (Tr.node
    (17179869184, 33008108202) (Tr.node (17179869184, 30948119170) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 31133191629) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 34020014428) (Tr.node (17179869184, 31079668288) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 32014119823) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 41634890113) (Tr.node (17179869184, 33508290021) (Tr.node (17179869184,
    31055556593) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 31692123272) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 35242823985) (Tr.node (17179869184, 31118672092)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 32659732517) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch9663 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch9310 tailBranch9662

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch9673 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 53562760162) (Tr.node (17179869184, 37642198939) (Tr.node
    (17179869184, 33002836309) (Tr.node (17179869184, 30947432225) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 31132426328) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 34014997076) (Tr.node (17179869184, 31079597417) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 31994851574) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 41542236021) (Tr.node (17179869184, 33492563925) (Tr.node (17179869184,
    31055482342) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 31687656353) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 35238576729) (Tr.node (17179869184, 31118604500)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 32658993817) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch9674 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch9321 tailBranch9673

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch9684 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 53438647411) (Tr.node (17179869184, 37570118810) (Tr.node
    (17179869184, 32997575865) (Tr.node (17179869184, 30946745985) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 31131662095) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 34009994814) (Tr.node (17179869184, 31079526630) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 31975616067) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 41450241394) (Tr.node (17179869184, 33476877491) (Tr.node (17179869184,
    31055408174) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 31683196280) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 35234345292) (Tr.node (17179869184, 31118536994)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 32658256525) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch9685 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch9332 tailBranch9684

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch9695 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 53438612564) (Tr.node (17179869184, 37535624757) (Tr.node
    (17179869184, 32988203348) (Tr.node (17179869184, 30945581141) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 31131435188) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 34005007551) (Tr.node (17179869184, 31079455926) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 31951452875) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 41425154676) (Tr.node (17179869184, 33467927060) (Tr.node (17179869184,
    31055334086) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 31676605189) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 35234239300) (Tr.node (17179869184, 31118165998)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 32657520636) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch9696 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch9343 tailBranch9695

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch9706 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 53320795053) (Tr.node (17179869184, 37524855622) (Tr.node
    (17179869184, 32982958025) (Tr.node (17179869184, 30943813175) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 31131428852) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 33992905298) (Tr.node (17179869184, 31079385306) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 31932274605) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 41424914378) (Tr.node (17179869184, 33452338459) (Tr.node (17179869184,
    31055031708) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 31667476680) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 35234133699) (Tr.node (17179869184, 31118098433)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 32657470058) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch9707 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch9354 tailBranch9706

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch9717 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 52853490187) (Tr.node (17179869184, 37514138387) (Tr.node
    (17179869184, 32973636069) (Tr.node (17179869184, 30942047022) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 31131203099) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 33970655140) (Tr.node (17179869184, 31079314770) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 31908201944) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 41409190848) (Tr.node (17179869184, 33443418484) (Tr.node (17179869184,
    31054957617) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 31660902133) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 35232217635) (Tr.node (17179869184, 31118030954)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 32657305508) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 67016459577)`. -/
def tailBranch9718 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 67016459577) tailBranch9365 tailBranch9717

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch9728 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 52391990500) (Tr.node (17179869184, 37503472554) (Tr.node
    (17179869184, 32964334182) (Tr.node (17179869184, 30940282677) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 31130977659) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 33948471104) (Tr.node (17179869184, 31079244316) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 31884169911) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 41393576131) (Tr.node (17179869184, 33434520781) (Tr.node (17179869184,
    31054883608) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 31654337600) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 35230308601) (Tr.node (17179869184, 31117963561)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 32657141270) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 60507100976)`. -/
def tailBranch9729 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 60507100976) tailBranch9376 tailBranch9728

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch9739 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 51936153529) (Tr.node (17179869184, 37502930838) (Tr.node
    (17179869184, 32949840297) (Tr.node (17179869184, 30939120941) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 31130971174) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 33936425413) (Tr.node (17179869184, 31078915306) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 31865072966) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 41324686109) (Tr.node (17179869184, 33430401233) (Tr.node (17179869184,
    31054582889) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 31647783051) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 35220889824) (Tr.node (17179869184, 31117596070)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 32656977342) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 60500995781)`. -/
def tailBranch9740 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 60500995781) tailBranch9387 tailBranch9739

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch9750 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 51815659838) (Tr.node (17179869184, 37499798650) (Tr.node
    (17179869184, 32940568365) (Tr.node (17179869184, 30938435519) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 31130964698) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 33924415307) (Tr.node (17179869184, 31078586684) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 31846008144) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 41166203321) (Tr.node (17179869184, 33429232313) (Tr.node (17179869184,
    31053903738) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 31638722455) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 35218977712) (Tr.node (17179869184, 31117528619)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 32656928727) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 60495220763)`. -/
def tailBranch9751 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 60495220763) tailBranch9398 tailBranch9750

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch9761 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 51375901540) (Tr.node (17179869184, 37499279262) (Tr.node
    (17179869184, 32926148803) (Tr.node (17179869184, 30937276704) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 31130867420) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 33902495230) (Tr.node (17179869184, 31077812014) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 31831283967) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 41008795001) (Tr.node (17179869184, 33425142671) (Tr.node (17179869184,
    31053603345) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 31626760449) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 35217072541) (Tr.node (17179869184, 31117521239)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 32656880203) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 56655513447)`. -/
def tailBranch9762 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 56655513447) tailBranch9409 tailBranch9761

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch9772 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 50941347603) (Tr.node (17179869184, 37498762318) (Tr.node
    (17179869184, 32911760019) (Tr.node (17179869184, 30936119070) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 31130770276) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 33880639530) (Tr.node (17179869184, 31077038254) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 31816584474) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 40852446677) (Tr.node (17179869184, 33421063140) (Tr.node (17179869184,
    31053303281) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 31614816553) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 35215174261) (Tr.node (17179869184, 31117513869)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 32656831770) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 53003185156)`. -/
def tailBranch9773 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 53003185156) tailBranch9420 tailBranch9772

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch9783 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 50819982877) (Tr.node (17179869184, 37495755268) (Tr.node
    (17179869184, 32902527804) (Tr.node (17179869184, 30934962616) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 31130673266) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 33846078427) (Tr.node (17179869184, 31076709962) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 31797630679) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 40783983280) (Tr.node (17179869184, 33416993669) (Tr.node (17179869184,
    31052627338) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 31599589773) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 35206001234) (Tr.node (17179869184, 31117447127)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 32656671888) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 52990200922)`. -/
def tailBranch9784 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 52990200922) tailBranch9431 tailBranch9783

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch9794 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 50817983282) (Tr.node (17179869184, 37478414075) (Tr.node
    (17179869184, 32888212262) (Tr.node (17179869184, 30933213076) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 31130576390) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 33811618233) (Tr.node (17179869184, 31076638665) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 31782973620) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 40715974792) (Tr.node (17179869184, 33415821275) (Tr.node (17179869184,
    31051952131) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 31587677259) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 35204100250) (Tr.node (17179869184, 31117439850)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 32656624145) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 50669042356)`. -/
def tailBranch9795 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 50669042356) tailBranch9442 tailBranch9794

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch9805 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 50754478517) (Tr.node (17179869184, 37435224331) (Tr.node
    (17179869184, 32879009580) (Tr.node (17179869184, 30932058432) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 31130570299) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 33777258359) (Tr.node (17179869184, 31076567450) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 31772050188) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 40699045548) (Tr.node (17179869184, 33411780977) (Tr.node (17179869184,
    31051652392) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 31572501634) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 35202206068) (Tr.node (17179869184, 31117373501)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 32656465780) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 50667487166)`. -/
def tailBranch9806 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 50667487166) tailBranch9453 tailBranch9805

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch9816 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 50691691336) (Tr.node (17179869184, 37392234079) (Tr.node
    (17179869184, 32869826376) (Tr.node (17179869184, 30930904961) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 31130564217) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 33742998224) (Tr.node (17179869184, 31076496319) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 31761144947) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 40682227316) (Tr.node (17179869184, 33407750569) (Tr.node (17179869184,
    31051352979) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 31557348848) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 35200318638) (Tr.node (17179869184, 31117307235)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 32656307711) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 50665995471)`. -/
def tailBranch9817 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 50665995471) tailBranch9464 tailBranch9816

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 109908892417)`. -/
def tailBranch9818 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 109908892417) tailBranch9817 tailBranch9641

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch9827 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 50690294537) (Tr.node (17179869184, 37312568161) (Tr.node
    (17179869184, 32864600940) (Tr.node (17179869184, 30929162073) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 31130558143) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 33721329082) (Tr.node (17179869184, 31076494916) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 31753405657) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 40665518650) (Tr.node (17179869184, 33406576970) (Tr.node (17179869184,
    31050680944) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 31538561302) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 35191380678) (Tr.node (17179869184, 31116948674)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 32655287570) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 50664562289)`. -/
def tailBranch9828 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 50664562289) tailBranch9475 tailBranch9827

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 109630761389)`. -/
def tailBranch9829 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 109630761389) tailBranch9828 tailBranch9652

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch9838 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 50688913173) (Tr.node (17179869184, 37185493764) (Tr.node
    (17179869184, 32855465888) (Tr.node (17179869184, 30928010403) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 31130342318) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 33687306763) (Tr.node (17179869184, 31076424139) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 31748282981) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 40665510789) (Tr.node (17179869184, 33406550215) (Tr.node (17179869184,
    31049488970) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 31519801944) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 35170275862) (Tr.node (17179869184, 31116066353)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 32652662568) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 49133022635)`. -/
def tailBranch9839 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 49133022635) tailBranch9486 tailBranch9838

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 86923850639)`. -/
def tailBranch9840 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 86923850639) tailBranch9839 tailBranch9663

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch9849 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 50631215612) (Tr.node (17179869184, 37000576351) (Tr.node
    (17179869184, 32846350048) (Tr.node (17179869184, 30927327082) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 31130336178) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 33665730679) (Tr.node (17179869184, 31076422765) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 31743168793) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 40649224561) (Tr.node (17179869184, 33405387139) (Tr.node (17179869184,
    31047630696) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 31504706915) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 35131996631) (Tr.node (17179869184, 31115708181)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 32650042432) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 47657187841)`. -/
def tailBranch9850 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 47657187841) tailBranch9497 tailBranch9849

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 86923376067)`. -/
def tailBranch9851 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 86923376067) tailBranch9850 tailBranch9674

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch9860 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 50574141820) (Tr.node (17179869184, 36816497568) (Tr.node
    (17179869184, 32837253338) (Tr.node (17179869184, 30926644452) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 31130330046) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 33644216506) (Tr.node (17179869184, 31076421392) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 31738063066) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 40633042400) (Tr.node (17179869184, 33404226882) (Tr.node (17179869184,
    31045774432) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 31489634466) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 35093851950) (Tr.node (17179869184, 31115350458)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 32647427143) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 46233147546)`. -/
def tailBranch9861 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 46233147546) tailBranch9508 tailBranch9860

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 86922939503)`. -/
def tailBranch9862 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 86922939503) tailBranch9861 tailBranch9685

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch9871 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 50318197363) (Tr.node (17179869184, 36565069206) (Tr.node
    (17179869184, 32828175679) (Tr.node (17179869184, 30925497339) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 31130116079) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 33632228599) (Tr.node (17179869184, 31076306525) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 31732965770) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 40633023417) (Tr.node (17179869184, 33400289430) (Tr.node (17179869184,
    31043920174) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 31477809958) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 35033795181) (Tr.node (17179869184, 31115283506)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 32646407725) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 46225086814)`. -/
def tailBranch9872 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 46225086814) tailBranch9519 tailBranch9871

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 74016607389)`. -/
def tailBranch9873 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 74016607389) tailBranch9872 tailBranch9696

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch9882 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 49729520818) (Tr.node (17179869184, 36382363349) (Tr.node
    (17179869184, 32822976804) (Tr.node (17179869184, 30924351384) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 31130109882) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 33620274894) (Tr.node (17179869184, 31076305129) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 31729921989) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 40617240155) (Tr.node (17179869184, 33396361476) (Tr.node (17179869184,
    31041257871) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 31462787564) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 34947079704) (Tr.node (17179869184, 31114927186)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 32643805683) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 45338791172)`. -/
def tailBranch9883 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 45338791172) tailBranch9530 tailBranch9882

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 73946059550)`. -/
def tailBranch9884 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 73946059550) tailBranch9883 tailBranch9707

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 41702404677)`. -/
def tailBranch9893 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 41702404677) (Tr.node (17179869184, 48682784597) (Tr.node (17179869184,
    36256965421) (Tr.node (17179869184, 32813946156) (Tr.node (17179869184, 30923670003) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 31130103693) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 33608355197) (Tr.node (17179869184, 31076190764) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 31728401067) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 40557026794) (Tr.node (17179869184, 33388058916) (Tr.node (17179869184,
    31038598438) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 31450993776) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 34887356024) (Tr.node (17179869184, 31114054355)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 32638902624) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch9894 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch9893 tailBranch9541

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch9895 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch9718 tailBranch9894

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 38177924936)`. -/
def tailBranch9904 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 38177924936) (Tr.node (17179869184, 47646895579) (Tr.node (17179869184,
    36132126061) (Tr.node (17179869184, 32804934303) (Tr.node (17179869184, 30922989309) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 31130097512) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 33596469314) (Tr.node (17179869184, 31076076530) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 31726882645) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 40497188596) (Tr.node (17179869184, 33379776290) (Tr.node (17179869184,
    31035941870) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 31439217526) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 34827839359) (Tr.node (17179869184, 31113182615)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 32634008570) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch9905 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch9904 tailBranch9552

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch9906 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch9729 tailBranch9905

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch9907 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch9818 tailBranch9906

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 37264160492)`. -/
def tailBranch9915 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 37264160492) (Tr.node (17179869184, 47068293000) (Tr.node (17179869184,
    36007840313) (Tr.node (17179869184, 32799754090) (Tr.node (17179869184, 30921847866) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 31130005929) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 33591210641) (Tr.node (17179869184, 31076075088) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 31726358774) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 40366305594) (Tr.node (17179869184, 33365563958) (Tr.node (17179869184,
    31034093219) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 31424272116) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 34768528279) (Tr.node (17179869184, 31112311962)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 32626114751) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch9916 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch9915 tailBranch9563

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch9917 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch9740 tailBranch9916

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch9918 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch9829 tailBranch9917

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 37256474546)`. -/
def tailBranch9926 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 37256474546) (Tr.node (17179869184, 46495564660) (Tr.node (17179869184,
    35829168689) (Tr.node (17179869184, 32797342132) (Tr.node (17179869184, 30921168136) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 31129914470) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 33589898982) (Tr.node (17179869184, 31076006797) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 31726311684) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 40236228031) (Tr.node (17179869184, 33357308624) (Tr.node (17179869184,
    31031443303) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 31412526345) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 34683304980) (Tr.node (17179869184, 31110703336)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 32614522438) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch9927 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch9926 tailBranch9574

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch9928 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch9751 tailBranch9927

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch9929 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch9840 tailBranch9928

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 36721125082)`. -/
def tailBranch9937 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 36721125082) (Tr.node (17179869184, 45928592482) (Tr.node (17179869184,
    35705756599) (Tr.node (17179869184, 32792190115) (Tr.node (17179869184, 30920029508) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 31129908475) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 33584684609) (Tr.node (17179869184, 31075938584) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 31725790721) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 40176788700) (Tr.node (17179869184, 33353385190) (Tr.node (17179869184,
    31028796232) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 31400797962) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 34624319530) (Tr.node (17179869184, 31108134659)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 32606651331) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch9938 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch9937 tailBranch9585

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch9939 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch9762 tailBranch9938

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(68719476736, 188312024189)`. -/
def tailBranch9940 : Tr (ℕ × ℕ) :=
  Tr.node (68719476736, 188312024189) tailBranch9851 tailBranch9939

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 36200444588)`. -/
def tailBranch9948 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 36200444588) (Tr.node (17179869184, 45367261911) (Tr.node (17179869184,
    35582884607) (Tr.node (17179869184, 32787048732) (Tr.node (17179869184, 30918892023) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 31129902488) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 33579484863) (Tr.node (17179869184, 31075870450) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 31725270609) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 40117710704) (Tr.node (17179869184, 33349471087) (Tr.node (17179869184,
    31026152000) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 31389086916) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 34565535739) (Tr.node (17179869184, 31105569175)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 32598794574) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch9949 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch9948 tailBranch9596

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch9950 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch9773 tailBranch9949

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(68719476736, 98112967458)`. -/
def tailBranch9951 : Tr (ℕ × ℕ) :=
  Tr.node (68719476736, 98112967458) tailBranch9862 tailBranch9950

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch9952 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch9951 tailBranch9907

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 36198758414)`. -/
def tailBranch9959 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 36198758414) (Tr.node (17179869184, 45108774239) (Tr.node (17179869184,
    35504360313) (Tr.node (17179869184, 32784642515) (Tr.node (17179869184, 30918213536) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 31129695072) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 33578169645) (Tr.node (17179869184, 31075558401) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 31725223034) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 40101156232) (Tr.node (17179869184, 33348275632) (Tr.node (17179869184,
    31022569011) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 31374244597) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 34481375321) (Tr.node (17179869184, 31103964435)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 32590952115) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch9960 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch9959 tailBranch9607

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch9961 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch9784 tailBranch9960

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(68719476736, 95165047638)`. -/
def tailBranch9962 : Tr (ℕ × ℕ) :=
  Tr.node (68719476736, 95165047638) tailBranch9873 tailBranch9961

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(274877906944, 444918075802)`. -/
def tailBranch9963 : Tr (ℕ × ℕ) :=
  Tr.node (274877906944, 444918075802) tailBranch9962 tailBranch9918

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 35732226025)`. -/
def tailBranch9970 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 35732226025) (Tr.node (17179869184, 45034626924) (Tr.node (17179869184,
    35460041032) (Tr.node (17179869184, 32782241245) (Tr.node (17179869184, 30917078845) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 31129002071) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 33573013236) (Tr.node (17179869184, 31074826490) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 31724705792) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 40043117265) (Tr.node (17179869184, 33344388300) (Tr.node (17179869184,
    31017907401) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 31355911345) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 34397500677) (Tr.node (17179869184, 31103094534)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 32583123902) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch9971 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch9970 tailBranch9618

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch9972 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch9795 tailBranch9971

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 110572313052)`. -/
def tailBranch9973 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 110572313052) tailBranch9884 tailBranch9972

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(137438953472, 152299416690)`. -/
def tailBranch9974 : Tr (ℕ × ℕ) :=
  Tr.node (137438953472, 152299416690) tailBranch9973 tailBranch9929

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(549755813888, 1483286220167)`. -/
def tailBranch9975 : Tr (ℕ × ℕ) :=
  Tr.node (549755813888, 1483286220167) tailBranch9974 tailBranch9952

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 67708721175)`. -/
def tailBranch9981 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 67708721175) (Tr.node (17179869184, 45032967219) (Tr.node (17179869184,
    35440040791) (Tr.node (17179869184, 32777144720) (Tr.node (17179869184, 30915945290) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 31127541622) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 33571698165) (Tr.node (17179869184, 31073499982) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 31724658016) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 40026588004) (Tr.node (17179869184, 33340510147) (Tr.node (17179869184,
    31014330992) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 31341107820) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 34339156900) (Tr.node (17179869184, 31101494812)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 32571665895) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch9982 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch9981 tailBranch9629

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 110219816452)`. -/
def tailBranch9983 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 110219816452) tailBranch9806 tailBranch9982

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch9984 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch9983 tailBranch9895

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch9985 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch9940 tailBranch9984

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch9986 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch9963 tailBranch9985

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch9987 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch9975 tailBranch9986

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50574141820)`. -/
def tailBranch14433 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50574141820) (Tr.node (17179869184, 36816497568) (Tr.node (17179869184,
    32837253338) (Tr.node (17179869184, 30926644452) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 31130330046) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30593695829) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 33644216506) (Tr.node (17179869184,
    31076421392) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30543123171) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 31738063066) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30733562585) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50318197363)`. -/
def tailBranch14445 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50318197363) (Tr.node (17179869184, 36565069206) (Tr.node (17179869184,
    32828175679) (Tr.node (17179869184, 30925497339) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 31130116079) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30593690012) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 33632228599) (Tr.node (17179869184,
    31076306525) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30541747255) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 31732965770) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30728503263) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 49729520818)`. -/
def tailBranch14457 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 49729520818) (Tr.node (17179869184, 36382363349) (Tr.node (17179869184,
    32822976804) (Tr.node (17179869184, 30924351384) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 31130109882) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30593627679) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 33620274894) (Tr.node (17179869184,
    31076305129) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30540701143) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 31729921989) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30722489317) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 48682784597)`. -/
def tailBranch14469 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 48682784597) (Tr.node (17179869184, 36256965421) (Tr.node (17179869184,
    32813946156) (Tr.node (17179869184, 30923670003) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 31130103693) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30593621851) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 33608355197) (Tr.node (17179869184,
    31076190764) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30539655792) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 31728401067) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30717438214) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 47646895579)`. -/
def tailBranch14481 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 47646895579) (Tr.node (17179869184, 36132126061) (Tr.node (17179869184,
    32804934303) (Tr.node (17179869184, 30922989309) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 31130097512) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30593616027) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 33596469314) (Tr.node (17179869184,
    31076076530) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30538611201) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 31726882645) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30712391619) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 47068293000)`. -/
def tailBranch14493 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 47068293000) (Tr.node (17179869184, 36007840313) (Tr.node (17179869184,
    32799754090) (Tr.node (17179869184, 30921847866) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 31130005929) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30593553982) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 33591210641) (Tr.node (17179869184,
    31076075088) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30537567368) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 31726358774) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30708220907) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 46495564660)`. -/
def tailBranch14505 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 46495564660) (Tr.node (17179869184, 35829168689) (Tr.node (17179869184,
    32797342132) (Tr.node (17179869184, 30921168136) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 31129914470) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30593491986) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 33589898982) (Tr.node (17179869184,
    31076006797) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30536806652) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 31726311684) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30704841319) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45928592482)`. -/
def tailBranch14517 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45928592482) (Tr.node (17179869184, 35705756599) (Tr.node (17179869184,
    32792190115) (Tr.node (17179869184, 30920029508) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 31129908475) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30593430040) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 33584684609) (Tr.node (17179869184,
    31075938584) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30535764553) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 31725790721) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30700678768) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45367261911)`. -/
def tailBranch14529 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45367261911) (Tr.node (17179869184, 35582884607) (Tr.node (17179869184,
    32787048732) (Tr.node (17179869184, 30918892023) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 31129902488) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30593368144) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 33579484863) (Tr.node (17179869184,
    31075870450) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30534723209) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 31725270609) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30696519919) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45108774239)`. -/
def tailBranch14541 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45108774239) (Tr.node (17179869184, 35504360313) (Tr.node (17179869184,
    32784642515) (Tr.node (17179869184, 30918213536) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 31129695072) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30593362259) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 33578169645) (Tr.node (17179869184,
    31075558401) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30533963769) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 31725223034) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30692364764) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45034626924)`. -/
def tailBranch14553 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45034626924) (Tr.node (17179869184, 35460041032) (Tr.node (17179869184,
    32782241245) (Tr.node (17179869184, 30917078845) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 31129002071) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30593353216) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 33573013236) (Tr.node (17179869184,
    31074826490) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30532924150) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 31724705792) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30688995197) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45032967219)`. -/
def tailBranch14565 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45032967219) (Tr.node (17179869184, 35440040791) (Tr.node (17179869184,
    32777144720) (Tr.node (17179869184, 30915945290) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 31127541622) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30593282128) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 33571698165) (Tr.node (17179869184,
    31073499982) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30531560952) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 31724658016) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30685628619) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45031323397)`. -/
def tailBranch14577 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45031323397) (Tr.node (17179869184, 35420126572) (Tr.node (17179869184,
    32772058629) (Tr.node (17179869184, 30914812869) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 31126083136) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30593211097) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 33570386742) (Tr.node (17179869184,
    31072174994) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30530198738) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 31724610319) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30682265024) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44997704789)`. -/
def tailBranch14589 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44997704789) (Tr.node (17179869184, 35414789905) (Tr.node (17179869184,
    32769663118) (Tr.node (17179869184, 30914135901) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 31125391244) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30593019629) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 33569078946) (Tr.node (17179869184,
    31070851523) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30528470277) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 31724532263) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30678126765) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44996256144)`. -/
def tailBranch14601 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44996256144) (Tr.node (17179869184, 35409475997) (Tr.node (17179869184,
    32767272492) (Tr.node (17179869184, 30913797305) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 31125182461) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30592948638) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 33564021128) (Tr.node (17179869184,
    31070121223) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30526743062) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 31723930770) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30673135217) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44964004112)`. -/
def tailBranch14613 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44964004112) (Tr.node (17179869184, 35389976171) (Tr.node (17179869184,
    32762230327) (Tr.node (17179869184, 30913122080) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 31124973956) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30592939502) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 33558977224) (Tr.node (17179869184,
    31069391757) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30524607275) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 31722317537) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30667212179) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44932049338)`. -/
def tailBranch14625 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44932049338) (Tr.node (17179869184, 35370558798) (Tr.node (17179869184,
    32757198399) (Tr.node (17179869184, 30912447528) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 31124765731) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30592930373) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 33553947157) (Tr.node (17179869184,
    31068663123) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30522473026) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 31720706904) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30661294371) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44780367088)`. -/
def tailBranch14637 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44780367088) (Tr.node (17179869184, 35328489401) (Tr.node (17179869184,
    32754813550) (Tr.node (17179869184, 30912109387) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 31124758684) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30592859695) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 33542837956) (Tr.node (17179869184,
    31068350151) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30519888217) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 31719098863) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30656314456) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44424736831)`. -/
def tailBranch14649 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44424736831) (Tr.node (17179869184, 35309157917) (Tr.node (17179869184,
    32749808279) (Tr.node (17179869184, 30911436565) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 31124751646) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30592669693) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 33537821986) (Tr.node (17179869184,
    31067623746) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30517756728) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 31718497546) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30651338930) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44274327414)`. -/
def tailBranch14661 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44274327414) (Tr.node (17179869184, 35303752979) (Tr.node (17179869184,
    32744813111) (Tr.node (17179869184, 30910316054) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 31124545152) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30592302869) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 33536494485) (Tr.node (17179869184,
    31066313905) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30515175975) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 31718416670) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30647217520) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44125254987)`. -/
def tailBranch14673 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44125254987) (Tr.node (17179869184, 35298370515) (Tr.node (17179869184,
    32739828003) (Tr.node (17179869184, 30909196653) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 31124338933) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30591936334) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 33535170587) (Tr.node (17179869184,
    31065005551) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30512597074) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 31718335924) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30643099737) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 43783261201)`. -/
def tailBranch14685 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 43783261201) (Tr.node (17179869184, 35298293179) (Tr.node (17179869184,
    32737449453) (Tr.node (17179869184, 30908525056) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 31124331758) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30591746549) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 33533850271) (Tr.node (17179869184,
    31064280489) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30509527437) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 31718255307) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30639753085) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 43174824277)`. -/
def tailBranch14697 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 43174824277) (Tr.node (17179869184, 35298216161) (Tr.node (17179869184,
    32732490496) (Tr.node (17179869184, 30908186943) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 31124126528) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30591675722) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 33533844459) (Tr.node (17179869184,
    31063556248) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30506951898) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 31718214012) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30637096546) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 42836764224)`. -/
def tailBranch14709 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 42836764224) (Tr.node (17179869184, 35298139460) (Tr.node (17179869184,
    32724029700) (Tr.node (17179869184, 30907517058) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 31124119289) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30591486353) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 33532537852) (Tr.node (17179869184,
    31063242811) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30504378204) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 31718134091) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30635049519) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 42501606009)`. -/
def tailBranch14721 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 42501606009) (Tr.node (17179869184, 35298063073) (Tr.node (17179869184,
    32715585808) (Tr.node (17179869184, 30906847835) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 31124112060) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30591297133) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 33531234753) (Tr.node (17179869184,
    31062929728) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30501806354) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 31718054298) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30633004288) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 42169300240)`. -/
def tailBranch14733 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 42169300240) (Tr.node (17179869184, 35297986997) (Tr.node (17179869184,
    32710644406) (Tr.node (17179869184, 30906510179) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 31123908520) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30591108062) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 33531228088) (Tr.node (17179869184,
    31062857087) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30498746603) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 31718013822) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30631487499) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 42020150900)`. -/
def tailBranch14745 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 42020150900) (Tr.node (17179869184, 35295096646) (Tr.node (17179869184,
    32708264387) (Tr.node (17179869184, 30906172856) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 31123901227) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30591037246) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 33530282143) (Tr.node (17179869184,
    31062545076) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30496178095) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 31717973411) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30630419601) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41980504147)`. -/
def tailBranch14757 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41980504147) (Tr.node (17179869184, 35295025506) (Tr.node (17179869184,
    32703348586) (Tr.node (17179869184, 30906054084) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 31123698656) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30590848587) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 33529338717) (Tr.node (17179869184,
    31062472424) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30494057263) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 31717894856) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30629352638) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41941186417)`. -/
def tailBranch14769 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41941186417) (Tr.node (17179869184, 35294954652) (Tr.node (17179869184,
    32698442530) (Tr.node (17179869184, 30905935429) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 31123496351) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30590660077) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 33528397797) (Tr.node (17179869184,
    31062399853) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30491937945) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 31717816426) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30628286606) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41902192292)`. -/
def tailBranch14781 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41902192292) (Tr.node (17179869184, 35290090666) (Tr.node (17179869184,
    32696068409) (Tr.node (17179869184, 30905816890) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 31122835720) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30590297733) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 33528392490) (Tr.node (17179869184,
    31062089617) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30489375601) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 31717776812) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30627589108) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41901868767)`. -/
def tailBranch14793 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41901868767) (Tr.node (17179869184, 35285246096) (Tr.node (17179869184,
    32691187588) (Tr.node (17179869184, 30905481696) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 31121455452) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30589935674) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 33528387197) (Tr.node (17179869184,
    31062017036) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30486328936) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 31717319015) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30626525290) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41876718170)`. -/
def tailBranch14805 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41876718170) (Tr.node (17179869184, 35285167704) (Tr.node (17179869184,
    32686316385) (Tr.node (17179869184, 30905363231) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 31120795780) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30589573898) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 33527464277) (Tr.node (17179869184,
    31061944535) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30482756833) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 31715990344) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30625828721) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41851769587)`. -/
def tailBranch14817 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41851769587) (Tr.node (17179869184, 35285089622) (Tr.node (17179869184,
    32681454761) (Tr.node (17179869184, 30905244883) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 31120136971) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30589212406) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 33526543783) (Tr.node (17179869184,
    31061872116) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30479187272) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 31714663761) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30625132759) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41827019801)`. -/
def tailBranch14829 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41827019801) (Tr.node (17179869184, 35280368197) (Tr.node (17179869184,
    32673236257) (Tr.node (17179869184, 30905232772) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 31119479023) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30589024178) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 33526539287) (Tr.node (17179869184,
    31061564339) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30475052154) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 31713339258) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30624725672) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41802465666)`. -/
def tailBranch14841 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41802465666) (Tr.node (17179869184, 35263953968) (Tr.node (17179869184,
    32668387953) (Tr.node (17179869184, 30905217529) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 31119275751) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30588836097) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 33525355174) (Tr.node (17179869184,
    31061491910) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30471487280) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 31712881308) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30624318938) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch14853 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 41802317817) (Tr.node (17179869184, 33525350338) (Tr.node
    (17179869184, 31061185174) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30468449644) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 31712424074) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30623625355) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    35259237548) (Tr.node (17179869184, 31119267377) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30588764942) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    32666017655) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30905090426) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch14865 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 41802171118) (Tr.node (17179869184, 33525345514) (Tr.node
    (17179869184, 31060878780) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30465414163) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 31711967553) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30622932374) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    35254539516) (Tr.node (17179869184, 31119259013) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30588693842) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    32663651982) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30904963446) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch14877 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 41778980782) (Tr.node (17179869184, 33524462047) (Tr.node
    (17179869184, 31060806251) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30462862419) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 31711925444) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30621877805) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    35254441362) (Tr.node (17179869184, 31119057372) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30588683808) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    32661290916) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30904836590) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch14889 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 41778865018) (Tr.node (17179869184, 33524457603) (Tr.node
    (17179869184, 31060500888) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30459831599) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 31711855860) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30621185744) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    35252110978) (Tr.node (17179869184, 31119048945) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30588612888) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    32660515291) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30904709858) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch14901 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 41749513580) (Tr.node (17179869184, 33524453171) (Tr.node
    (17179869184, 31059803242) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30456281281) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 31711321027) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30620779695) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    35252017954) (Tr.node (17179869184, 31118978974) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30588602844) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    32660463599) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30904694465) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch14913 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 41720383665) (Tr.node (17179869184, 33524448750) (Tr.node
    (17179869184, 31059106370) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30452733477) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 31710787025) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30620373998) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    35251925288) (Tr.node (17179869184, 31118909093) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30588592807) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    32660412007) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30904679087) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch14925 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 41720213760) (Tr.node (17179869184, 33523588741) (Tr.node
    (17179869184, 31057860139) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30449188182) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 31709357193) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30620177882) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    35251832976) (Tr.node (17179869184, 31118900866) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30588522190) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    32660234107) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30904663725) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch14937 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 41699975431) (Tr.node (17179869184, 33523584673) (Tr.node
    (17179869184, 31057164290) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30446164872) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 31706603859) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30619773097) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    35247420600) (Tr.node (17179869184, 31118892650) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30588336395) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    32660183280) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30904537963) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch14949 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 41679886464) (Tr.node (17179869184, 33522482480) (Tr.node
    (17179869184, 31056858892) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30442624968) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 31702103325) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30619577172) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    35247324813) (Tr.node (17179869184, 31118884445) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30588150745) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    32660007112) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30904195896) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch14961 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 41659944670) (Tr.node (17179869184, 33521383094) (Tr.node
    (17179869184, 31056553832) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30439087563) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 31697609731) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30619381415) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    35247229388) (Tr.node (17179869184, 31118876251) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30587965238) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    32659831283) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30903854160) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch14973 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 41659854772) (Tr.node (17179869184, 33517279116) (Tr.node
    (17179869184, 31055861322) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30434994455) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 31694864391) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30619185827) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    35242922819) (Tr.node (17179869184, 31118680348) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30587894636) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    32659781853) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30903191503) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch14985 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 41634890113) (Tr.node (17179869184, 33508290021) (Tr.node
    (17179869184, 31055556593) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30430305992) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 31692123272) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30618783069) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    35242823985) (Tr.node (17179869184, 31118672092) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30587709527) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    32659732517) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30902103550) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch14997 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 41542236021) (Tr.node (17179869184, 33492563925) (Tr.node
    (17179869184, 31055482342) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30426218245) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 31687656353) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30618099667) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    35238576729) (Tr.node (17179869184, 31118604500) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30587638966) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    32658993817) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30901016647) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15009 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 41450241394) (Tr.node (17179869184, 33476877491) (Tr.node
    (17179869184, 31055408174) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30422133375) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 31683196280) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30617416852) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    35234345292) (Tr.node (17179869184, 31118536994) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30587568460) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    32658256525) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30899930794) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15021 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 41425154676) (Tr.node (17179869184, 33467927060) (Tr.node
    (17179869184, 31055334086) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30418051379) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 31676605189) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30617014712) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    35234239300) (Tr.node (17179869184, 31118165998) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30587383999) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    32657520636) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30899269614) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15033 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 41424914378) (Tr.node (17179869184, 33452338459) (Tr.node
    (17179869184, 31055031708) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30413972253) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 31667476680) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30616333340) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    35234133699) (Tr.node (17179869184, 31118098433) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30587032118) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    32657470058) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30898186309) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15045 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 41409190848) (Tr.node (17179869184, 33443418484) (Tr.node
    (17179869184, 31054957617) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30410449608) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 31660902133) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30615931680) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    35232217635) (Tr.node (17179869184, 31118030954) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30586847832) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    32657305508) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30896578306) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15057 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 41393576131) (Tr.node (17179869184, 33434520781) (Tr.node
    (17179869184, 31054883608) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30406929435) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 31654337600) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30615530365) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    35230308601) (Tr.node (17179869184, 31117963561) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30586663690) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    32657141270) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30894971849) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15069 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 41324686109) (Tr.node (17179869184, 33430401233) (Tr.node
    (17179869184, 31054582889) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30403411732) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 31647783051) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30615334664) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    35220889824) (Tr.node (17179869184, 31117596070) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30586593120) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    32656977342) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30893890756) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15081 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 41166203321) (Tr.node (17179869184, 33429232313) (Tr.node
    (17179869184, 31053903738) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30400407609) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 31638722455) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30615139130) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    35218977712) (Tr.node (17179869184, 31117528619) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30586582628) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    32656928727) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30893230619) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15093 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 41008795001) (Tr.node (17179869184, 33425142671) (Tr.node
    (17179869184, 31053603345) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30397875926) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 31626760449) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30614739254) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    35217072541) (Tr.node (17179869184, 31117521239) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30586512233) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    32656880203) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30892887627) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15105 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 40852446677) (Tr.node (17179869184, 33421063140) (Tr.node
    (17179869184, 31053303281) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30395346015) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 31614816553) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30614339719) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    35215174261) (Tr.node (17179869184, 31117513869) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30586441893) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    32656831770) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30892544963) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15117 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 40783983280) (Tr.node (17179869184, 33416993669) (Tr.node
    (17179869184, 31052627338) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30393246985) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 31599589773) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30613664552) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    35206001234) (Tr.node (17179869184, 31117447127) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30586431373) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    32656671888) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30891887422) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15129 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 40715974792) (Tr.node (17179869184, 33415821275) (Tr.node
    (17179869184, 31051952131) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30390720925) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 31587677259) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30613265493) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    35204100250) (Tr.node (17179869184, 31117439850) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30586361207) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    32656624145) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30891545161) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15141 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 40699045548) (Tr.node (17179869184, 33411780977) (Tr.node
    (17179869184, 31051652392) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30388196630) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 31572501634) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30612866774) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    35202206068) (Tr.node (17179869184, 31117373501) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30586350678) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    32656465780) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30891415846) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15153 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 40682227316) (Tr.node (17179869184, 33407750569) (Tr.node
    (17179869184, 31051352979) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30385674096) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 31557348848) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30612468394) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    35200318638) (Tr.node (17179869184, 31117307235) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30586340158) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    32656307711) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30891286653) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15165 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 40665518650) (Tr.node (17179869184, 33406576970) (Tr.node
    (17179869184, 31050680944) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30383580070) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 31538561302) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30612273025) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    35191380678) (Tr.node (17179869184, 31116948674) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30586329645) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    32655287570) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30890945871) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15177 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 40665510789) (Tr.node (17179869184, 33406550215) (Tr.node
    (17179869184, 31049488970) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30381874177) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 31519801944) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30611875523) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    35170275862) (Tr.node (17179869184, 31116066353) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30586259890) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    32652662568) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30890605414) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15189 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 40649224561) (Tr.node (17179869184, 33405387139) (Tr.node
    (17179869184, 31047630696) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30380516212) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 31504706915) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30611478358) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    35131996631) (Tr.node (17179869184, 31115708181) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30586249368) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    32650042432) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30889954046) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15201 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 40633042400) (Tr.node (17179869184, 33404226882) (Tr.node
    (17179869184, 31045774432) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30379159191) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 31489634466) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30611081529) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    35093851950) (Tr.node (17179869184, 31115350458) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30586238854) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    32647427143) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30889303298) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15202 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch14433 tailBranch15201

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15213 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 40633023417) (Tr.node (17179869184, 33400289430) (Tr.node
    (17179869184, 31043920174) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30377457368) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 31477809958) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30610413030) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    35033795181) (Tr.node (17179869184, 31115283506) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30586235425) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    32646407725) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30888653167) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15214 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch14445 tailBranch15213

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15225 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 40617240155) (Tr.node (17179869184, 33396361476) (Tr.node
    (17179869184, 31041257871) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30375372311) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 31462787564) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30609403053) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    34947079704) (Tr.node (17179869184, 31114927186) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30586187279) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    32643805683) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30887594671) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15226 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch14457 tailBranch15225

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15237 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 40557026794) (Tr.node (17179869184, 33388058916) (Tr.node
    (17179869184, 31038598438) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30373672598) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 31450993776) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30608393929) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    34887356024) (Tr.node (17179869184, 31114054355) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30586042853) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    32638902624) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30886945432) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 41702404677)`. -/
def tailBranch15238 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 41702404677) tailBranch14469 tailBranch15237

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15249 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 40497188596) (Tr.node (17179869184, 33379776290) (Tr.node
    (17179869184, 31035941870) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30371974066) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 31439217526) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30607385658) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    34827839359) (Tr.node (17179869184, 31113182615) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30585898538) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    32634008570) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30886296807) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 38177924936)`. -/
def tailBranch15250 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 38177924936) tailBranch14481 tailBranch15249

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15261 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 40366305594) (Tr.node (17179869184, 33365563958) (Tr.node
    (17179869184, 31034093219) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30369893907) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 31424272116) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30605967904) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    34768528279) (Tr.node (17179869184, 31112311962) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30585850394) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    32626114751) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30885956881) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 37264160492)`. -/
def tailBranch15262 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 37264160492) tailBranch14493 tailBranch15261

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15273 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 40236228031) (Tr.node (17179869184, 33357308624) (Tr.node
    (17179869184, 31031443303) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30368197478) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 31412526345) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30604961016) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    34683304980) (Tr.node (17179869184, 31110703336) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30585802288) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    32614522438) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30885617277) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 37256474546)`. -/
def tailBranch15274 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 37256474546) tailBranch14505 tailBranch15273

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15285 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 40176788700) (Tr.node (17179869184, 33353385190) (Tr.node
    (17179869184, 31028796232) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30366845237) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 31400797962) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30603546024) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    34624319530) (Tr.node (17179869184, 31108134659) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30585798773) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    32606651331) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30885486848) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 36721125082)`. -/
def tailBranch15286 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 36721125082) tailBranch14517 tailBranch15285

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15297 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 40117710704) (Tr.node (17179869184, 33349471087) (Tr.node
    (17179869184, 31026152000) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30365493933) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 31389086916) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30602132222) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    34565535739) (Tr.node (17179869184, 31105569175) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30585795261) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    32598794574) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30885356543) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 36200444588)`. -/
def tailBranch15298 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 36200444588) tailBranch14529 tailBranch15297

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15309 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 40101156232) (Tr.node (17179869184, 33348275632) (Tr.node
    (17179869184, 31022569011) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30364143563) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 31374244597) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30601127245) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    34481375321) (Tr.node (17179869184, 31103964435) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30585785189) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    32590952115) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30885018383) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 36198758414)`. -/
def tailBranch15310 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 36198758414) tailBranch14541 tailBranch15309

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15321 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 40043117265) (Tr.node (17179869184, 33344388300) (Tr.node
    (17179869184, 31017907401) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30363097187) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 31355911345) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30600460980) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    34397500677) (Tr.node (17179869184, 31103094534) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30585717726) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    32583123902) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30884680542) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 35732226025)`. -/
def tailBranch15322 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 35732226025) tailBranch14553 tailBranch15321

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15333 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 40026588004) (Tr.node (17179869184, 33340510147) (Tr.node
    (17179869184, 31014330992) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30362315753) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 31341107820) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30600063667) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    34339156900) (Tr.node (17179869184, 31101494812) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30585707646) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    32571665895) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30884038858) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 67708721175)`. -/
def tailBranch15334 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 67708721175) tailBranch14565 tailBranch15333

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15345 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 40010156840) (Tr.node (17179869184, 33336641130) (Tr.node
    (17179869184, 31010758401) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30361534858) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 31326326049) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30599666687) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    34281009897) (Tr.node (17179869184, 31099897069) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30585697573) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    32560228626) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30883397777) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 64045733940)`. -/
def tailBranch15346 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 64045733940) tailBranch14577 tailBranch15345

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15357 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 39993822616) (Tr.node (17179869184, 33332781206) (Tr.node
    (17179869184, 31008123646) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30360754502) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 31314679295) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30599002604) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    34223058347) (Tr.node (17179869184, 31099028862) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30585694145) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    32544505313) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30882357859) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 63090765716)`. -/
def tailBranch15358 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 63090765716) tailBranch14589 tailBranch15357

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15369 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 39993471332) (Tr.node (17179869184, 33331581828) (Tr.node
    (17179869184, 31006282673) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30359974684) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 31299945668) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30598003698) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    34185628575) (Tr.node (17179869184, 31098161726) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30585684112) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    32523834505) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30880824122) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 63083626260)`. -/
def tailBranch15370 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 63083626260) tailBranch14601 tailBranch15369

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15381 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 39993122096) (Tr.node (17179869184, 33327747910) (Tr.node
    (17179869184, 31003654443) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30359420019) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 31281773356) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30597340474) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    34164160668) (Tr.node (17179869184, 31097801257) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30585674086) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    32508159466) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30879785734) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 62495028173)`. -/
def tailBranch15382 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 62495028173) tailBranch14613 tailBranch15381

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15393 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 39992774885) (Tr.node (17179869184, 33323922939) (Tr.node
    (17179869184, 31001029008) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30358865737) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 31263627592) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30596677804) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    34142764203) (Tr.node (17179869184, 31097441232) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30585664067) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    32492512595) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30878748318) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 61919658134)`. -/
def tailBranch15394 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 61919658134) tailBranch14625 tailBranch15393

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15405 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 39985154378) (Tr.node (17179869184, 33322723151) (Tr.node
    (17179869184, 30999192376) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30358497872) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 31248948902) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30596015688) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    34132789985) (Tr.node (17179869184, 31096578801) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30585654057) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    32481142545) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30877219895) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 61356934621)`. -/
def tailBranch15406 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 61356934621) tailBranch14637 tailBranch15405

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15417 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 39948286605) (Tr.node (17179869184, 33322666058) (Tr.node
    (17179869184, 30998002771) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30357944493) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 31234291593) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30595619531) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    34129898425) (Tr.node (17179869184, 31096219176) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30585587496) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    32469792853) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30875106814) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 61356199286)`. -/
def tailBranch15418 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 61356199286) tailBranch14649 tailBranch15417

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15429 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 39911628905) (Tr.node (17179869184, 33322289677) (Tr.node
    (17179869184, 30996170789) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30357577019) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 31222716910) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30595421131) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    34129834759) (Tr.node (17179869184, 31095359607) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30585577477) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    32454246221) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30872995704) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 60840684598)`. -/
def tailBranch15430 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 60840684598) tailBranch14661 tailBranch15429

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15441 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 39875178899) (Tr.node (17179869184, 33321914165) (Tr.node
    (17179869184, 30994340747) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30357209797) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 31211159038) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30595222896) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    34129771302) (Tr.node (17179869184, 31094501092) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30585567465) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    32438727327) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30870886563) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 60335799840)`. -/
def tailBranch15442 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 60335799840) tailBranch14673 tailBranch15441

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15453 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 39867422529) (Tr.node (17179869184, 33319787380) (Tr.node
    (17179869184, 30992512641) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30356657837) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 31202305316) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30594828113) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    34128379716) (Tr.node (17179869184, 31092932085) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30585501177) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    32427424472) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30869362333) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 59841115476)`. -/
def tailBranch15454 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 59841115476) tailBranch14685 tailBranch15453

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15465 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 39867236843) (Tr.node (17179869184, 33314497303) (Tr.node
    (17179869184, 30991326247) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30356106255) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 31195789645) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30594630072) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    34126992671) (Tr.node (17179869184, 31090442499) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30585329257) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    32411968779) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30867257704) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 59356227488)`. -/
def tailBranch15466 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 59356227488) tailBranch14697 tailBranch15465

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15477 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 39859665570) (Tr.node (17179869184, 33304651422) (Tr.node
    (17179869184, 30990642460) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30355739560) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 31186965145) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30594561417) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    34126934406) (Tr.node (17179869184, 31087955951) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30585157466) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    32400699222) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30865155031) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 59355307223)`. -/
def tailBranch15478 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 59355307223) tailBranch14709 tailBranch15477

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15489 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 39852136244) (Tr.node (17179869184, 33294828098) (Tr.node
    (17179869184, 30989959394) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30355373117) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 31178153388) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30594492818) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    34126876329) (Tr.node (17179869184, 31085472433) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30584985804) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    32389449628) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30863054312) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 59354404487)`. -/
def tailBranch15490 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 59354404487) tailBranch14721 tailBranch15489

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15501 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 39817736109) (Tr.node (17179869184, 33289556689) (Tr.node
    (17179869184, 30988777947) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30354822945) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 31169354337) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30594486506) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    34125524077) (Tr.node (17179869184, 31083908093) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30584659877) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    32374091743) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30861534255) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 58929135870)`. -/
def tailBranch15502 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 58929135870) tailBranch14733 tailBranch15501

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15513 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 39737595750) (Tr.node (17179869184, 33279790070) (Tr.node
    (17179869184, 30987597742) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30354456890) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 31162866971) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30594480199) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    34125468526) (Tr.node (17179869184, 31083049979) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30584488376) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    32354005313) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30860015607) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 58511670788)`. -/
def tailBranch15514 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 58511670788) tailBranch14745 tailBranch15513

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15525 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 39703372985) (Tr.node (17179869184, 33264182941) (Tr.node
    (17179869184, 30985786349) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30354237396) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 31158334557) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30594469689) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    34122827026) (Tr.node (17179869184, 31082686683) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30584422023) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    32333954277) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30858982221) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 58509024506)`. -/
def tailBranch15526 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 58509024506) tailBranch14757 tailBranch15525

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15537 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 39669335710) (Tr.node (17179869184, 33248611244) (Tr.node
    (17179869184, 30983976858) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30354018052) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 31153808650) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30594459188) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    34120193979) (Tr.node (17179869184, 31082323828) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30584355719) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    32313938511) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30857949792) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 58506425063)`. -/
def tailBranch15538 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 58506425063) tailBranch14769 tailBranch15537

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15549 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 39661549026) (Tr.node (17179869184, 33233074816) (Tr.node
    (17179869184, 30982799184) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30353652971) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 31150879658) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30594452944) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    34111213540) (Tr.node (17179869184, 31081961413) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30584184795) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    32298665227) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30857308183) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 58248709796)`. -/
def tailBranch15550 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 58248709796) tailBranch14781 tailBranch15549

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15561 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 39628064923) (Tr.node (17179869184, 33210438793) (Tr.node
    (17179869184, 30981622743) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30353105501) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 31149198404) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30594446705) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    34108583058) (Tr.node (17179869184, 31081882810) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30584118531) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    32278728426) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30856964410) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 57152162210)`. -/
def tailBranch15562 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 57152162210) tailBranch14793 tailBranch15561

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15573 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 39620272119) (Tr.node (17179869184, 33179412200) (Tr.node
    (17179869184, 30979820390) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30352558404) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 31148418680) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30594436291) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    34105960913) (Tr.node (17179869184, 31081881169) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30583947958) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    32263500940) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30856620954) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 56893903635)`. -/
def tailBranch15574 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 56893903635) tailBranch14805 tailBranch15573

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15585 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 39612520656) (Tr.node (17179869184, 33148455408) (Tr.node
    (17179869184, 30978019920) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30352011679) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 31147640070) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30594425886) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    34103347053) (Tr.node (17179869184, 31081879530) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30583777513) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    32248300052) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30856277815) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 56639913992)`. -/
def tailBranch15586 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 56639913992) tailBranch14817 tailBranch15585

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 46233147546)`. -/
def tailBranch15587 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 46233147546) tailBranch15586 tailBranch15202

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15597 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 39604810097) (Tr.node (17179869184, 33125937026) (Tr.node
    (17179869184, 30976845997) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30351246686) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 31145969047) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30594419709) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    34094556443) (Tr.node (17179869184, 31081749929) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30583607195) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    32228484883) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30855639516) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 56639893876)`. -/
def tailBranch15598 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 56639893876) tailBranch14829 tailBranch15597

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 46225086814)`. -/
def tailBranch15599 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 46225086814) tailBranch15598 tailBranch15214

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15609 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 39572561351) (Tr.node (17179869184, 33110488313) (Tr.node
    (17179869184, 30975050005) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30350482212) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 31144300402) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30594409351) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    34076027069) (Tr.node (17179869184, 31081289229) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30583540949) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    32213329380) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30854615982) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 56401969326)`. -/
def tailBranch15610 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 56401969326) tailBranch14841 tailBranch15609

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 45338791172)`. -/
def tailBranch15611 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 45338791172) tailBranch15610 tailBranch15226

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 56167791775)`. -/
def tailBranch15621 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 56167791775) (Tr.node (17179869184, 39499450992) (Tr.node (17179869184,
    33100758570) (Tr.node (17179869184, 30972501897) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30349936330) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31143523055) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30594399001) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 34067266596) (Tr.node (17179869184, 31081159664) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30583370980) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 32198200211) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30853117635) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15622 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch15621 tailBranch14853

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15623 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch15238 tailBranch15622

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 55937245030)`. -/
def tailBranch15633 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 55937245030) (Tr.node (17179869184, 39426720428) (Tr.node (17179869184,
    33091050522) (Tr.node (17179869184, 30969956441) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30349390819) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31142746812) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30594388660) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 34058533458) (Tr.node (17179869184, 31081030254) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30583201137) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 32183097286) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30851620665) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15634 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch15633 tailBranch14865

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15635 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch15250 tailBranch15634

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 55062831137)`. -/
def tailBranch15645 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 55062831137) (Tr.node (17179869184, 39297944429) (Tr.node (17179869184,
    33075732997) (Tr.node (17179869184, 30967413633) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30348628223) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31141088249) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30594382574) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 34055892693) (Tr.node (17179869184, 31080901000) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30582880091) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 32171990666) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30850125069) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15646 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch15645 tailBranch14877

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15647 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch15262 tailBranch15646

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54832648480)`. -/
def tailBranch15657 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54832648480) (Tr.node (17179869184, 39225713605) (Tr.node (17179869184,
    33060449472) (Tr.node (17179869184, 30965622966) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30348083317) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31140313188) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30594372280) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 34047237914) (Tr.node (17179869184, 31080444055) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30582360442) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 32160903245) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30848067728) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15658 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch15657 tailBranch14889

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15659 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch15274 tailBranch15658

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54831211280)`. -/
def tailBranch15669 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54831211280) (Tr.node (17179869184, 39098580488) (Tr.node (17179869184,
    33050783892) (Tr.node (17179869184, 30963834157) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30347538780) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31140088464) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30594293519) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 34044600244) (Tr.node (17179869184, 31080314837) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30581594997) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 32145893210) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30845360541) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15670 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch15669 tailBranch14901

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15671 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch15286 tailBranch15670

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54829795061)`. -/
def tailBranch15681 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54829795061) (Tr.node (17179869184, 38972094362) (Tr.node (17179869184,
    33041139671) (Tr.node (17179869184, 30962047202) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30346994612) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31139864057) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30594214823) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 34041970703) (Tr.node (17179869184, 31080185775) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30580830120) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 32130909033) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30842655831) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15682 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch15681 tailBranch14913

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15683 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch15298 tailBranch15682

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54621143406)`. -/
def tailBranch15693 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54621143406) (Tr.node (17179869184, 38776825810) (Tr.node (17179869184,
    33035797925) (Tr.node (17179869184, 30959517453) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30346234557) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31139094279) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30594204495) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 34039349240) (Tr.node (17179869184, 31080056866) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30579772920) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 32111441859) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30839215049) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15694 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch15693 tailBranch14925

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15695 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch15310 tailBranch15694

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54619290608)`. -/
def tailBranch15705 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54619290608) (Tr.node (17179869184, 38582540984) (Tr.node (17179869184,
    33033486242) (Tr.node (17179869184, 30956118072) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30345222996) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31137456171) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30594198569) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 34039245923) (Tr.node (17179869184, 31080054893) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30578716502) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 32096501904) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30836514648) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15706 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch15705 tailBranch14937

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15707 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch15322 tailBranch15706

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54490319955)`. -/
def tailBranch15717 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54490319955) (Tr.node (17179869184, 38306383649) (Tr.node (17179869184,
    33028175929) (Tr.node (17179869184, 30953592718) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30344463811) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31135820364) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30594133397) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 34038308297) (Tr.node (17179869184, 31079926560) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30577321613) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 32077109655) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30833080861) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15718 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch15717 tailBranch14949

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15719 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch15334 tailBranch15718

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54363128265)`. -/
def tailBranch15729 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54363128265) (Tr.node (17179869184, 38031603663) (Tr.node (17179869184,
    33022877248) (Tr.node (17179869184, 30951069972) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30343705138) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31134186854) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30594068277) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 34037373526) (Tr.node (17179869184, 31079798379) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30575927756) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 32057750584) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30829650206) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15730 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch15729 tailBranch14961

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15731 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch15346 tailBranch15730

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53815961573)`. -/
def tailBranch15741 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53815961573) (Tr.node (17179869184, 37839467127) (Tr.node (17179869184,
    33013391592) (Tr.node (17179869184, 30949288737) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30343162139) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31133418427) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30594003211) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 34032342995) (Tr.node (17179869184, 31079670351) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30574873213) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 32038424577) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30825401281) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15742 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch15741 tailBranch14973

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15743 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch15358 tailBranch15742

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53688516837)`. -/
def tailBranch15753 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53688516837) (Tr.node (17179869184, 37714633271) (Tr.node (17179869184,
    33008108202) (Tr.node (17179869184, 30948119170) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30342404646) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31133191629) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30593997237) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 34020014428) (Tr.node (17179869184, 31079668288) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30573481681) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 32014119823) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30821156224) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15754 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch15753 tailBranch14985

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15755 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch15370 tailBranch15754

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53562760162)`. -/
def tailBranch15765 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53562760162) (Tr.node (17179869184, 37642198939) (Tr.node (17179869184,
    33002836309) (Tr.node (17179869184, 30947432225) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30341862246) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31132426328) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30593987194) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 34014997076) (Tr.node (17179869184, 31079597417) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30571707111) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 31994851574) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30817733517) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15766 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch15765 tailBranch14997

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15767 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch15382 tailBranch15766

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53438647411)`. -/
def tailBranch15777 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53438647411) (Tr.node (17179869184, 37570118810) (Tr.node (17179869184,
    32997575865) (Tr.node (17179869184, 30946745985) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30341320212) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31131662095) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30593977158) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 34009994814) (Tr.node (17179869184, 31079526630) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30569933848) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 31975616067) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30814313920) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15778 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch15777 tailBranch15009

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15779 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch15394 tailBranch15778

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 86922939503)`. -/
def tailBranch15780 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 86922939503) tailBranch15587 tailBranch15779

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53438612564)`. -/
def tailBranch15789 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53438612564) (Tr.node (17179869184, 37535624757) (Tr.node (17179869184,
    32988203348) (Tr.node (17179869184, 30945581141) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30340778542) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31131435188) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30593971244) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 34005007551) (Tr.node (17179869184, 31079455926) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30567732354) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 31951452875) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30811625680) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15790 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch15789 tailBranch15021

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15791 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch15406 tailBranch15790

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 74016607389)`. -/
def tailBranch15792 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 74016607389) tailBranch15599 tailBranch15791

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53320795053)`. -/
def tailBranch15801 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53320795053) (Tr.node (17179869184, 37524855622) (Tr.node (17179869184,
    32982958025) (Tr.node (17179869184, 30943813175) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30340023557) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31131428852) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30593961253) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 33992905298) (Tr.node (17179869184, 31079385306) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30565961404) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 31932274605) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30808212986) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15802 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch15801 tailBranch15033

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15803 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch15418 tailBranch15802

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 73946059550)`. -/
def tailBranch15804 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 73946059550) tailBranch15611 tailBranch15803

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 52853490187)`. -/
def tailBranch15813 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 52853490187) (Tr.node (17179869184, 37514138387) (Tr.node (17179869184,
    32973636069) (Tr.node (17179869184, 30942047022) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30339482484) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31131203099) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30593955371) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 33970655140) (Tr.node (17179869184, 31079314770) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30564191756) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 31908201944) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30803991057) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15814 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch15813 tailBranch15045

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 67016459577)`. -/
def tailBranch15815 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 67016459577) tailBranch15430 tailBranch15814

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15816 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch15815 tailBranch15623

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 52391990500)`. -/
def tailBranch15825 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 52391990500) (Tr.node (17179869184, 37503472554) (Tr.node (17179869184,
    32964334182) (Tr.node (17179869184, 30940282677) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30338941774) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31130977659) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30593949493) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 33948471104) (Tr.node (17179869184, 31079244316) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30562423409) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 31884169911) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30799772950) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15826 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch15825 tailBranch15057

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 60507100976)`. -/
def tailBranch15827 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 60507100976) tailBranch15442 tailBranch15826

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15828 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch15827 tailBranch15635

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 51936153529)`. -/
def tailBranch15837 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 51936153529) (Tr.node (17179869184, 37502930838) (Tr.node (17179869184,
    32949840297) (Tr.node (17179869184, 30939120941) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30338578984) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31130971174) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30593943620) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 33936425413) (Tr.node (17179869184, 31078915306) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30561037183) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 31865072966) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30794662946) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15838 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch15837 tailBranch15069

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 60500995781)`. -/
def tailBranch15839 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 60500995781) tailBranch15454 tailBranch15838

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15840 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch15839 tailBranch15647

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 51815659838)`. -/
def tailBranch15849 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 51815659838) (Tr.node (17179869184, 37499798650) (Tr.node (17179869184,
    32940568365) (Tr.node (17179869184, 30938435519) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30338358564) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31130964698) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30593933748) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 33924415307) (Tr.node (17179869184, 31078586684) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30559986162) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 31846008144) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30788577417) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15850 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch15849 tailBranch15081

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 60495220763)`. -/
def tailBranch15851 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 60495220763) tailBranch15466 tailBranch15850

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15852 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch15851 tailBranch15659

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 51375901540)`. -/
def tailBranch15861 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 51375901540) (Tr.node (17179869184, 37499279262) (Tr.node (17179869184,
    32926148803) (Tr.node (17179869184, 30937276704) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30338245105) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31130867420) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30593927906) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 33902495230) (Tr.node (17179869184, 31077812014) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30558602232) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 31831283967) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30782497383) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15862 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch15861 tailBranch15093

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 56655513447)`. -/
def tailBranch15863 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 56655513447) tailBranch15478 tailBranch15862

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15864 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch15863 tailBranch15671

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50941347603)`. -/
def tailBranch15873 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50941347603) (Tr.node (17179869184, 37498762318) (Tr.node (17179869184,
    32911760019) (Tr.node (17179869184, 30936119070) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30338131722) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31130770276) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30593922069) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 33880639530) (Tr.node (17179869184, 31077038254) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30557219315) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 31816584474) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30776422834) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15874 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch15873 tailBranch15105

end TernaryGoldbach.MinorArcs.G2TailNum
