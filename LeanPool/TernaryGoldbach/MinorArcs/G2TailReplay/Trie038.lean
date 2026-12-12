/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Trie034
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Trie035
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Trie037
public import LeanPool.TernaryGoldbach.MinorArcs.T2Kernel

/-! # Shared branches of the rounded tail weights -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.G2TailNum

open TernaryGoldbach.MinorArcs.T2K (Tr)

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33742998224)`. -/
def tailBranch127029 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33742998224) tailBranch119348 tailBranch127028

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch127043 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30548005703) (Tr.node (17179869184, 29652402709) (Tr.node
    (17179869184, 29451418336) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29518558822) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29404763457) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30031600908) (Tr.node (17179869184, 29489376320) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554030093) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29426032952) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33721329082)`. -/
def tailBranch127044 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33721329082) tailBranch119363 tailBranch127043

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch127058 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30546627289) (Tr.node (17179869184, 29651965131) (Tr.node
    (17179869184, 29451390739) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29518505936) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29404735126) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30031361768) (Tr.node (17179869184, 29489336379) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554008823) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29425940165) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33687306763)`. -/
def tailBranch127059 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33687306763) tailBranch119378 tailBranch127058

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch127073 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30544874592) (Tr.node (17179869184, 29651475747) (Tr.node
    (17179869184, 29451363145) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29518461383) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29404709479) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30031182135) (Tr.node (17179869184, 29489290400) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29553994406) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29425853186) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33665730679)`. -/
def tailBranch127074 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33665730679) tailBranch119393 tailBranch127073

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch127088 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30543123171) (Tr.node (17179869184, 29650986506) (Tr.node
    (17179869184, 29451335555) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29518416839) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29404683834) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30031002576) (Tr.node (17179869184, 29489244428) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29553979993) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29425766216) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33644216506)`. -/
def tailBranch127089 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33644216506) tailBranch119408 tailBranch127088

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch127103 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30541747255) (Tr.node (17179869184, 29650442626) (Tr.node
    (17179869184, 29451311720) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29518363986) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29404660737) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30030763788) (Tr.node (17179869184, 29489204503) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29553958741) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29425679257) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33632228599)`. -/
def tailBranch127104 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33632228599) tailBranch119423 tailBranch127103

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch127118 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30540701143) (Tr.node (17179869184, 29649953655) (Tr.node
    (17179869184, 29451284137) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29518319456) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29404640054) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30030457403) (Tr.node (17179869184, 29489158547) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29553937492) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29425586515) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33620274894)`. -/
def tailBranch127119 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33620274894) tailBranch119438 tailBranch127118

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch127133 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30539655792) (Tr.node (17179869184, 29649516642) (Tr.node
    (17179869184, 29451252535) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29518282535) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29404619373) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30030075072) (Tr.node (17179869184, 29489106136) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29553908088) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29425499576) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33608355197)`. -/
def tailBranch127134 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33608355197) tailBranch119453 tailBranch127133

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch127148 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30538611201) (Tr.node (17179869184, 29649079758) (Tr.node
    (17179869184, 29451220938) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29518245621) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29404598695) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30029692901) (Tr.node (17179869184, 29489053734) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29553878691) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29425412646) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33596469314)`. -/
def tailBranch127149 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33596469314) tailBranch119468 tailBranch127148

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch127163 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30537567368) (Tr.node (17179869184, 29648643000) (Tr.node
    (17179869184, 29451193365) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29518201119) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29404580296) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30029310889) (Tr.node (17179869184, 29489007796) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29553857454) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29425319938) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33591210641)`. -/
def tailBranch127164 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33591210641) tailBranch119483 tailBranch127163

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch127178 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30536806652) (Tr.node (17179869184, 29648255200) (Tr.node
    (17179869184, 29451161776) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29518148323) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29404559623) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30029004924) (Tr.node (17179869184, 29488961866) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29553836221) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29425221268) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33589898982)`. -/
def tailBranch127179 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33589898982) tailBranch119498 tailBranch127178

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch127193 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30535764553) (Tr.node (17179869184, 29647818712) (Tr.node
    (17179869184, 29451134211) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29518095537) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29404541228) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30028699086) (Tr.node (17179869184, 29488921972) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29553806848) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29425116451) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33584684609)`. -/
def tailBranch127194 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33584684609) tailBranch119513 tailBranch127193

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch127208 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30534723209) (Tr.node (17179869184, 29647382351) (Tr.node
    (17179869184, 29451106649) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29518042760) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29404522834) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30028393375) (Tr.node (17179869184, 29488882084) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29553777481) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29425011646) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33579484863)`. -/
def tailBranch127209 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33579484863) tailBranch119528 tailBranch127208

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch127223 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30533963769) (Tr.node (17179869184, 29646946118) (Tr.node
    (17179869184, 29451079091) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29517998286) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29404506586) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30028012098) (Tr.node (17179869184, 29488836177) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29553756259) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29424900511) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33578169645)`. -/
def tailBranch127224 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33578169645) tailBranch119543 tailBranch127223

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch127238 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30532924150) (Tr.node (17179869184, 29646510012) (Tr.node
    (17179869184, 29451055279) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29517945531) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29404492349) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30027546990) (Tr.node (17179869184, 29488796300) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29553726907) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29424789389) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33573013236)`. -/
def tailBranch127239 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33573013236) tailBranch119558 tailBranch127238

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch127253 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30531560952) (Tr.node (17179869184, 29646022463) (Tr.node
    (17179869184, 29451034939) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29517901072) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29404478114) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30027165996) (Tr.node (17179869184, 29488762028) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29553697562) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29424671755) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33571698165)`. -/
def tailBranch127254 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33571698165) tailBranch119573 tailBranch127253

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch127268 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30530198738) (Tr.node (17179869184, 29645535056) (Tr.node
    (17179869184, 29451014602) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29517856620) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29404463880) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30026785161) (Tr.node (17179869184, 29488727760) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29553668223) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29424554135) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33570386742)`. -/
def tailBranch127269 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33570386742) tailBranch119588 tailBranch127268

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch127283 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30528470277) (Tr.node (17179869184, 29645099302) (Tr.node
    (17179869184, 29450997462) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29517812177) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29404451523) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30026320705) (Tr.node (17179869184, 29488698670) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29553629451) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29424429820) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33569078946)`. -/
def tailBranch127284 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33569078946) tailBranch119603 tailBranch127283

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch127298 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30526743062) (Tr.node (17179869184, 29644712281) (Tr.node
    (17179869184, 29450977130) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29517759465) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29404440911) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30025764416) (Tr.node (17179869184, 29488674332) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29553579939) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29424298627) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33564021128)`. -/
def tailBranch127299 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33564021128) tailBranch119618 tailBranch127298

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch127313 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30524607275) (Tr.node (17179869184, 29644371078) (Tr.node
    (17179869184, 29450953337) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29517715037) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29404428558) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30025108102) (Tr.node (17179869184, 29488649997) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29553530437) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29424174341) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33558977224)`. -/
def tailBranch127314 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33558977224) tailBranch119633 tailBranch127313

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch127328 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30522473026) (Tr.node (17179869184, 29644029974) (Tr.node
    (17179869184, 29450929546) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29517670617) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29404416205) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30024452060) (Tr.node (17179869184, 29488625666) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29553480947) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29424050069) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33553947157)`. -/
def tailBranch127329 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33553947157) tailBranch119648 tailBranch127328

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch127343 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30519888217) (Tr.node (17179869184, 29643643318) (Tr.node
    (17179869184, 29450905759) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29517617936) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29404401980) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30023896383) (Tr.node (17179869184, 29488605660) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29553442203) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29423918923) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33542837956)`. -/
def tailBranch127344 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33542837956) tailBranch119663 tailBranch127343

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch127358 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30517756728) (Tr.node (17179869184, 29643256774) (Tr.node
    (17179869184, 29450878241) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29517573531) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29404385750) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30023240928) (Tr.node (17179869184, 29488581337) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29553392738) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29423794679) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33537821986)`. -/
def tailBranch127359 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33537821986) tailBranch119678 tailBranch127358

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch127373 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30515175975) (Tr.node (17179869184, 29642821882) (Tr.node
    (17179869184, 29450854459) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29517536691) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29404369521) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30022685672) (Tr.node (17179869184, 29488561336) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29553331248) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29423670450) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33536494485)`. -/
def tailBranch127374 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33536494485) tailBranch119693 tailBranch127373

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch127388 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30512597074) (Tr.node (17179869184, 29642387116) (Tr.node
    (17179869184, 29450830681) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29517499858) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29404353294) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30022130645) (Tr.node (17179869184, 29488541339) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29553269772) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29423546236) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33535170587)`. -/
def tailBranch127389 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33535170587) tailBranch119708 tailBranch127388

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch127403 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30509527437) (Tr.node (17179869184, 29642000882) (Tr.node
    (17179869184, 29450810365) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29517455480) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29404337069) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30021476089) (Tr.node (17179869184, 29488517029) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29553194978) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29423415154) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33533850271)`. -/
def tailBranch127404 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33533850271) tailBranch119723 tailBranch127403

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch127418 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30506951898) (Tr.node (17179869184, 29641566383) (Tr.node
    (17179869184, 29450786594) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29517411110) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29404322850) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30020921482) (Tr.node (17179869184, 29488497036) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29553133527) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29423290967) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33533844459)`. -/
def tailBranch127419 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33533844459) tailBranch119738 tailBranch127418

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch127433 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30504378204) (Tr.node (17179869184, 29641080809) (Tr.node
    (17179869184, 29450766283) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29517366748) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29404306629) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30020458475) (Tr.node (17179869184, 29488480939) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29553084104) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29423173488) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33532537852)`. -/
def tailBranch127434 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33532537852) tailBranch119753 tailBranch127433

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch127448 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30501806354) (Tr.node (17179869184, 29640595376) (Tr.node
    (17179869184, 29450745976) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29517322394) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29404290409) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30019995659) (Tr.node (17179869184, 29488464844) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29553034692) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29423056023) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33531234753)`. -/
def tailBranch127449 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33531234753) tailBranch119768 tailBranch127448

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch127463 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30498746603) (Tr.node (17179869184, 29640161227) (Tr.node
    (17179869184, 29450728855) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29517269804) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29404276194) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30019533035) (Tr.node (17179869184, 29488448752) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552995991) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29422945075) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33531228088)`. -/
def tailBranch127464 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33531228088) tailBranch119783 tailBranch127463

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch127478 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30496178095) (Tr.node (17179869184, 29639676091) (Tr.node
    (17179869184, 29450711737) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29517225465) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29404263852) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30018979462) (Tr.node (17179869184, 29488436130) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552966689) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29422827638) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33530282143)`. -/
def tailBranch127479 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33530282143) tailBranch119798 tailBranch127478

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch127493 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30494057263) (Tr.node (17179869184, 29639191095) (Tr.node
    (17179869184, 29450691438) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29517188669) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29404249640) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30018326868) (Tr.node (17179869184, 29488420043) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552945478) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29422703528) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33529338717)`. -/
def tailBranch127494 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33529338717) tailBranch119813 tailBranch127493

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch127508 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30491937945) (Tr.node (17179869184, 29638706241) (Tr.node
    (17179869184, 29450671141) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29517151881) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29404235430) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30017674544) (Tr.node (17179869184, 29488403958) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552924272) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29422579432) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33528397797)`. -/
def tailBranch127509 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33528397797) tailBranch119828 tailBranch127508

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch127523 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30489375601) (Tr.node (17179869184, 29638272552) (Tr.node
    (17179869184, 29450654029) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29517107569) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29404223091) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30017022489) (Tr.node (17179869184, 29488383992) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552903070) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29422462034) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33528392490)`. -/
def tailBranch127524 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33528392490) tailBranch119843 tailBranch127523

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch127538 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30486328936) (Tr.node (17179869184, 29637838988) (Tr.node
    (17179869184, 29450636919) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29517055036) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29404210753) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30016469710) (Tr.node (17179869184, 29488359726) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552888647) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29422351147) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33528387197)`. -/
def tailBranch127539 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33528387197) tailBranch119858 tailBranch127538

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch127553 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30482756833) (Tr.node (17179869184, 29637453683) (Tr.node
    (17179869184, 29450622720) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29517002513) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29404196548) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30016007943) (Tr.node (17179869184, 29488339765) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552874227) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29422233778) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33527464277)`. -/
def tailBranch127554 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33527464277) tailBranch119873 tailBranch127553

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch127568 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30479187272) (Tr.node (17179869184, 29637068490) (Tr.node
    (17179869184, 29450608522) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29516950000) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29404182344) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30015546366) (Tr.node (17179869184, 29488319807) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552859810) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29422116422) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33526543783)`. -/
def tailBranch127569 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33526543783) tailBranch119888 tailBranch127568

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch127583 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30475052154) (Tr.node (17179869184, 29636635332) (Tr.node
    (17179869184, 29450596963) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29516905716) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29404166142) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30015167488) (Tr.node (17179869184, 29488299852) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552845396) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29422005572) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33526539287)`. -/
def tailBranch127584 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33526539287) tailBranch119903 tailBranch127583

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch127598 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30471487280) (Tr.node (17179869184, 29636250348) (Tr.node
    (17179869184, 29450585406) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29516853223) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29404151941) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30014788766) (Tr.node (17179869184, 29488275603) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552836449) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29421901041) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33525355174)`. -/
def tailBranch127599 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33525355174) tailBranch119918 tailBranch127598

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch127613 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30468449644) (Tr.node (17179869184, 29635817455) (Tr.node
    (17179869184, 29450573850) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29516808954) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29404139609) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30014327829) (Tr.node (17179869184, 29488255654) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552831671) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29421796522) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33525350338)`. -/
def tailBranch127614 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33525350338) tailBranch119933 tailBranch127613

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch127628 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30465414163) (Tr.node (17179869184, 29635384687) (Tr.node
    (17179869184, 29450562295) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29516764692) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29404127278) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30013867082) (Tr.node (17179869184, 29488235708) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552826894) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29421692016) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33525345514)`. -/
def tailBranch127629 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33525345514) tailBranch119948 tailBranch127628

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch127643 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30462862419) (Tr.node (17179869184, 29635000010) (Tr.node
    (17179869184, 29450553105) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29516727948) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29404113082) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30013488763) (Tr.node (17179869184, 29488211471) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552817956) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29421587522) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33524462047)`. -/
def tailBranch127644 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33524462047) tailBranch119963 tailBranch127643

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch127658 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30459831599) (Tr.node (17179869184, 29634567507) (Tr.node
    (17179869184, 29450546010) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29516683704) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29404100754) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30013184696) (Tr.node (17179869184, 29488182528) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552809019) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29421476739) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33524457603)`. -/
def tailBranch127659 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33524457603) tailBranch119978 tailBranch127658

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch127673 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30456281281) (Tr.node (17179869184, 29634084405) (Tr.node
    (17179869184, 29450536823) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29516646972) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29404088426) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30012946727) (Tr.node (17179869184, 29488148462) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552794634) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29421359487) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33524453171)`. -/
def tailBranch127674 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33524453171) tailBranch119993 tailBranch127673

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch127688 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30452733477) (Tr.node (17179869184, 29633601444) (Tr.node
    (17179869184, 29450527637) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29516610247) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29404076101) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30012708856) (Tr.node (17179869184, 29488114402) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552780253) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29421242248) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33524448750)`. -/
def tailBranch127689 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33524448750) tailBranch120008 tailBranch127688

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch127703 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30449188182) (Tr.node (17179869184, 29633169287) (Tr.node
    (17179869184, 29450520544) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29516566029) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29404061911) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30012405220) (Tr.node (17179869184, 29488085470) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552771320) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29421131503) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33523588741)`. -/
def tailBranch127704 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33523588741) tailBranch120023 tailBranch127703

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch127718 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30446164872) (Tr.node (17179869184, 29632785085) (Tr.node
    (17179869184, 29450511361) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29516513628) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29404045727) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30012027869) (Tr.node (17179869184, 29488056543) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552766544) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29421027065) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33523584673)`. -/
def tailBranch127719 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33523584673) tailBranch120038 tailBranch127718

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch127733 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30442624968) (Tr.node (17179869184, 29632445993) (Tr.node
    (17179869184, 29450504269) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29516469426) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29404031540) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30011650671) (Tr.node (17179869184, 29488032324) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552764633) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29420916347) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33522482480)`. -/
def tailBranch127734 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33522482480) tailBranch120053 tailBranch127733

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch127748 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30439087563) (Tr.node (17179869184, 29632107000) (Tr.node
    (17179869184, 29450497178) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29516425231) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29404017354) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30011273629) (Tr.node (17179869184, 29488008108) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552762722) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29420805641) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33521383094)`. -/
def tailBranch127749 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33521383094) tailBranch120068 tailBranch127748

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch127763 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30434994455) (Tr.node (17179869184, 29631768104) (Tr.node
    (17179869184, 29450491908) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29516372862) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29404005034) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30010815074) (Tr.node (17179869184, 29487988180) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552760811) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29420701238) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33517279116)`. -/
def tailBranch127764 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33517279116) tailBranch120083 tailBranch127763

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch127778 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30430305992) (Tr.node (17179869184, 29631384386) (Tr.node
    (17179869184, 29450488188) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29516328682) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29403992715) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30010438308) (Tr.node (17179869184, 29487963972) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552756041) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29420596848) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33508290021)`. -/
def tailBranch127779 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33508290021) tailBranch120098 tailBranch127778

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch127793 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30426218245) (Tr.node (17179869184, 29631045673) (Tr.node
    (17179869184, 29450482919) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29516276333) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29403982129) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30010135247) (Tr.node (17179869184, 29487944050) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552751273) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29420486182) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33492563925)`. -/
def tailBranch127794 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33492563925) tailBranch120113 tailBranch127793

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch127808 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30422133375) (Tr.node (17179869184, 29630707058) (Tr.node
    (17179869184, 29450477651) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29516223994) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29403971544) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30009832310) (Tr.node (17179869184, 29487924130) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552746505) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29420375530) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33476877491)`. -/
def tailBranch127809 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33476877491) tailBranch120128 tailBranch127808

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch127823 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30418051379) (Tr.node (17179869184, 29630410595) (Tr.node
    (17179869184, 29450473932) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29516171664) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29403959229) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30009456070) (Tr.node (17179869184, 29487908076) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552737599) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29420271174) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33467927060)`. -/
def tailBranch127824 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33467927060) tailBranch120143 tailBranch127823

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch127838 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30413972253) (Tr.node (17179869184, 29630153461) (Tr.node
    (17179869184, 29450468666) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29516127512) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29403948646) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30009153353) (Tr.node (17179869184, 29487895470) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552732833) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29420172930) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33452338459)`. -/
def tailBranch127839 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33452338459) tailBranch120158 tailBranch127838

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch127853 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30410449608) (Tr.node (17179869184, 29629932838) (Tr.node
    (17179869184, 29450464948) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29516090841) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29403936334) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30008777451) (Tr.node (17179869184, 29487882866) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552723932) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29420074697) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33443418484)`. -/
def tailBranch127854 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33443418484) tailBranch120173 tailBranch127853

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch127868 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30406929435) (Tr.node (17179869184, 29629712279) (Tr.node
    (17179869184, 29450461230) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29516054176) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29403924023) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30008401704) (Tr.node (17179869184, 29487870264) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552715034) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29419976475) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33434520781)`. -/
def tailBranch127869 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33434520781) tailBranch120188 tailBranch127868

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch127883 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30403411732) (Tr.node (17179869184, 29629455388) (Tr.node
    (17179869184, 29450457513) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29516024293) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29403913443) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30008099300) (Tr.node (17179869184, 29487860690) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552710269) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29419872171) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33430401233)`. -/
def tailBranch127884 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33430401233) tailBranch120203 tailBranch127883

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch127898 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30400407609) (Tr.node (17179869184, 29629198572) (Tr.node
    (17179869184, 29450455075) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29516000497) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29403904463) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30007797020) (Tr.node (17179869184, 29487848092) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552701375) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29419761601) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33429232313)`. -/
def tailBranch127899 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33429232313) tailBranch120218 tailBranch127898

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch127913 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30397875926) (Tr.node (17179869184, 29628941829) (Tr.node
    (17179869184, 29450451359) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29515982094) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29403893885) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30007421796) (Tr.node (17179869184, 29487832056) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552696612) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29419651045) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33425142671)`. -/
def tailBranch127914 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33425142671) tailBranch120233 tailBranch127913

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch127928 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30395346015) (Tr.node (17179869184, 29628685161) (Tr.node
    (17179869184, 29450447644) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29515963695) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29403883309) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30007046724) (Tr.node (17179869184, 29487816023) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552691850) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29419540501) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33421063140)`. -/
def tailBranch127929 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33421063140) tailBranch120248 tailBranch127928

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch127943 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30393246985) (Tr.node (17179869184, 29628464878) (Tr.node
    (17179869184, 29450445206) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29515945298) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29403872733) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30006744757) (Tr.node (17179869184, 29487796139) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552689937) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29419436243) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33416993669)`. -/
def tailBranch127944 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33416993669) tailBranch120263 tailBranch127943

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch127958 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30390720925) (Tr.node (17179869184, 29628278184) (Tr.node
    (17179869184, 29450443777) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29515926905) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29403860431) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30006370022) (Tr.node (17179869184, 29487776259) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552689596) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29419338084) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33415821275)`. -/
def tailBranch127959 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33415821275) tailBranch120278 tailBranch127958

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch127973 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30388196630) (Tr.node (17179869184, 29628091543) (Tr.node
    (17179869184, 29450442349) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29515913206) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29403846272) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30006068273) (Tr.node (17179869184, 29487752117) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552687684) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29419245840) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33411780977)`. -/
def tailBranch127974 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33411780977) tailBranch120293 tailBranch127973

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch127988 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30385674096) (Tr.node (17179869184, 29627904955) (Tr.node
    (17179869184, 29450440921) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29515899510) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29403832115) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30005766647) (Tr.node (17179869184, 29487727979) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552685773) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29419153607) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33407750569)`. -/
def tailBranch127989 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33407750569) tailBranch120308 tailBranch127988

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch128003 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30383580070) (Tr.node (17179869184, 29627718421) (Tr.node
    (17179869184, 29450440233) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29515889815) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29403817959) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30005465144) (Tr.node (17179869184, 29487699170) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552681020) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29419067102) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33406576970)`. -/
def tailBranch128004 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33406576970) tailBranch120323 tailBranch128003

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch128018 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30381874177) (Tr.node (17179869184, 29627498495) (Tr.node
    (17179869184, 29450439546) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29515876124) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29403805662) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30005228577) (Tr.node (17179869184, 29487665277) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552672155) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29418974891) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33406550215)`. -/
def tailBranch128019 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33406550215) tailBranch120338 tailBranch128018

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch128033 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30380516212) (Tr.node (17179869184, 29627278632) (Tr.node
    (17179869184, 29450439331) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29515866432) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29403795092) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30004927347) (Tr.node (17179869184, 29487636475) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552657908) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29418876793) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33405387139)`. -/
def tailBranch128034 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33405387139) tailBranch120353 tailBranch128033

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch128048 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30379159191) (Tr.node (17179869184, 29627058832) (Tr.node
    (17179869184, 29450439116) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29515856741) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29403784523) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30004626239) (Tr.node (17179869184, 29487607678) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552643664) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29418778707) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33404226882)`. -/
def tailBranch128049 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33404226882) tailBranch120368 tailBranch128048

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch128063 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30377457368) (Tr.node (17179869184, 29626872485) (Tr.node
    (17179869184, 29450438901) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29515843060) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29403772229) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30004389911) (Tr.node (17179869184, 29487583555) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552629424) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29418674554) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33400289430)`. -/
def tailBranch128064 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33400289430) tailBranch120383 tailBranch128063

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch128078 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30375372311) (Tr.node (17179869184, 29626652821) (Tr.node
    (17179869184, 29450438892) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29515824703) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29403759937) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30004210483) (Tr.node (17179869184, 29487554768) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552620563) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29418576489) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33396361476)`. -/
def tailBranch128079 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33396361476) tailBranch120398 tailBranch128078

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch128093 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30373672598) (Tr.node (17179869184, 29626397124) (Tr.node
    (17179869184, 29450438820) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29515806348) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29403745792) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30004080093) (Tr.node (17179869184, 29487530651) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552615811) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29418484328) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33388058916)`. -/
def tailBranch128094 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33388058916) tailBranch120413 tailBranch128093

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch128108 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30371974066) (Tr.node (17179869184, 29626141500) (Tr.node
    (17179869184, 29450438749) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29515787998) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29403731648) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30003949757) (Tr.node (17179869184, 29487506539) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552611059) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29418392178) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33379776290)`. -/
def tailBranch128109 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33379776290) tailBranch120428 tailBranch128108

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch128123 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30369893907) (Tr.node (17179869184, 29625847152) (Tr.node
    (17179869184, 29450438349) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29515769650) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29403717505) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30003770590) (Tr.node (17179869184, 29487482430) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552602206) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29418305746) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33365563958)`. -/
def tailBranch128124 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33365563958) tailBranch120443 tailBranch128123

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch128138 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30368197478) (Tr.node (17179869184, 29625591664) (Tr.node
    (17179869184, 29450438277) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29515745949) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29403705217) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30003591495) (Tr.node (17179869184, 29487453662) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552587990) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29418224847) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33357308624)`. -/
def tailBranch128139 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33357308624) tailBranch120458 tailBranch128138

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch128153 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30366845237) (Tr.node (17179869184, 29625372265) (Tr.node
    (17179869184, 29450438206) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29515716212) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29403691078) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30003355914) (Tr.node (17179869184, 29487419825) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552579140) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29418138435) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33353385190)`. -/
def tailBranch128154 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33353385190) tailBranch120473 tailBranch128153

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch128168 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30365493933) (Tr.node (17179869184, 29625152929) (Tr.node
    (17179869184, 29450438134) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29515686480) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29403676940) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30003120427) (Tr.node (17179869184, 29487385994) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552570292) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29418052034) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33349471087)`. -/
def tailBranch128169 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33349471087) tailBranch120488 tailBranch128168

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch128183 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30364143563) (Tr.node (17179869184, 29624897681) (Tr.node
    (17179869184, 29450437735) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29515650034) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29403664656) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30002941508) (Tr.node (17179869184, 29487346687) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552556087) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29417965642) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33348275632)`. -/
def tailBranch128184 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33348275632) tailBranch120503 tailBranch128183

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch128198 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30363097187) (Tr.node (17179869184, 29624603824) (Tr.node
    (17179869184, 29450436740) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29515620312) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29403650521) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30002811361) (Tr.node (17179869184, 29487307385) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552541886) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29417884779) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33344388300)`. -/
def tailBranch128199 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33344388300) tailBranch120518 tailBranch128198

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch128213 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30362315753) (Tr.node (17179869184, 29624348712) (Tr.node
    (17179869184, 29450434886) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29515583880) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29403636387) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30002722211) (Tr.node (17179869184, 29487262200) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552521072) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29417798408) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33340510147)`. -/
def tailBranch128214 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33340510147) tailBranch120533 tailBranch128213

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch128228 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30361534858) (Tr.node (17179869184, 29624093673) (Tr.node
    (17179869184, 29450433032) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29515547454) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29403622255) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30002633097) (Tr.node (17179869184, 29487217022) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552500263) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29417712047) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33336641130)`. -/
def tailBranch128229 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33336641130) tailBranch120548 tailBranch128228

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch128243 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30360754502) (Tr.node (17179869184, 29623800090) (Tr.node
    (17179869184, 29450432038) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29515503642) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29403609976) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30002503144) (Tr.node (17179869184, 29487165555) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552471589) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29417620000) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33332781206)`. -/
def tailBranch128244 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33332781206) tailBranch120563 tailBranch128243

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch128258 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30359974684) (Tr.node (17179869184, 29623465278) (Tr.node
    (17179869184, 29450431638) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29515467228) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29403595847) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30002414087) (Tr.node (17179869184, 29487114096) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552450788) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29417533659) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33331581828)`. -/
def tailBranch128259 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33331581828) tailBranch120578 tailBranch128258

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch128273 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30359420019) (Tr.node (17179869184, 29623171852) (Tr.node
    (17179869184, 29450431238) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29515430821) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29403579740) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30002325067) (Tr.node (17179869184, 29487055941) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552422128) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29417447327) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33327747910)`. -/
def tailBranch128274 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33327747910) tailBranch120593 tailBranch128273

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch128288 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30358865737) (Tr.node (17179869184, 29622878510) (Tr.node
    (17179869184, 29450430838) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29515394420) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29403563634) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30002236082) (Tr.node (17179869184, 29486997796) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552393475) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29417361006) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33323922939)`. -/
def tailBranch128289 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33323922939) tailBranch120608 tailBranch128288

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch128303 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30358497872) (Tr.node (17179869184, 29622585251) (Tr.node
    (17179869184, 29450430767) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29515350644) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29403545420) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30002106393) (Tr.node (17179869184, 29486932551) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552364829) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29417269003) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33322723151)`. -/
def tailBranch128304 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33322723151) tailBranch120623 tailBranch128303

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch128318 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30357944493) (Tr.node (17179869184, 29622330585) (Tr.node
    (17179869184, 29450430367) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29515306875) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29403529318) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30002017465) (Tr.node (17179869184, 29486859799) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552327080) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29417177012) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33322666058)`. -/
def tailBranch128319 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33322666058) tailBranch120638 tailBranch128318

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch128333 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30357577019) (Tr.node (17179869184, 29622037505) (Tr.node
    (17179869184, 29450429374) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29515270492) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29403515195) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30001961608) (Tr.node (17179869184, 29486787058) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552289340) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29417090719) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33322289677)`. -/
def tailBranch128334 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33322289677) tailBranch120653 tailBranch128333

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch128348 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30357209797) (Tr.node (17179869184, 29621744509) (Tr.node
    (17179869184, 29450428382) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29515234115) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29403501074) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30001905773) (Tr.node (17179869184, 29486714329) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552251608) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29417004436) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33321914165)`. -/
def tailBranch128349 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33321914165) tailBranch120668 tailBranch128348

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch128363 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30356657837) (Tr.node (17179869184, 29621410451) (Tr.node
    (17179869184, 29450427982) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29515197745) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29403484977) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30001875317) (Tr.node (17179869184, 29486633692) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552222981) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29416918164) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33319787380)`. -/
def tailBranch128364 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33319787380) tailBranch120683 tailBranch128363

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch128378 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30356106255) (Tr.node (17179869184, 29621032663) (Tr.node
    (17179869184, 29450427911) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29515154012) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29403468881) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30001819539) (Tr.node (17179869184, 29486560983) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552202200) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29416837404) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33314497303)`. -/
def tailBranch128379 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33314497303) tailBranch120698 tailBranch128378

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch128393 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30355739560) (Tr.node (17179869184, 29620698782) (Tr.node
    (17179869184, 29450427511) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29515117653) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29403454764) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30001789100) (Tr.node (17179869184, 29486488285) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552188009) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29416761974) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33304651422)`. -/
def tailBranch128394 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33304651422) tailBranch120713 tailBranch128393

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch128408 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30355373117) (Tr.node (17179869184, 29620364997) (Tr.node
    (17179869184, 29450427112) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29515081301) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29403440648) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30001758672) (Tr.node (17179869184, 29486415599) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552173821) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29416686553) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33294828098)`. -/
def tailBranch128409 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33294828098) tailBranch120728 tailBranch128408

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch128423 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30354822945) (Tr.node (17179869184, 29620031307) (Tr.node
    (17179869184, 29450426713) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29515051639) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29403426534) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30001702985) (Tr.node (17179869184, 29486335014) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552164966) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29416616278) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33289556689)`. -/
def tailBranch128424 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33289556689) tailBranch120743 tailBranch128423

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch128438 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30354456890) (Tr.node (17179869184, 29619697712) (Tr.node
    (17179869184, 29450426641) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29515027984) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29403410446) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30001614491) (Tr.node (17179869184, 29486246127) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552160191) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29416550965) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33279790070)`. -/
def tailBranch128439 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33279790070) tailBranch120758 tailBranch128438

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch128453 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30354237396) (Tr.node (17179869184, 29619405221) (Tr.node
    (17179869184, 29450426242) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29515009656) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29403396334) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30001558837) (Tr.node (17179869184, 29486165566) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552158245) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29416485660) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33264182941)`. -/
def tailBranch128454 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33264182941) tailBranch120773 tailBranch128453

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch128468 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30354018052) (Tr.node (17179869184, 29619112813) (Tr.node
    (17179869184, 29450425843) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29514991331) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29403382224) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30001503205) (Tr.node (17179869184, 29486085017) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552156299) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29416420362) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33248611244)`. -/
def tailBranch128469 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33248611244) tailBranch120788 tailBranch128468

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch128483 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30353652971) (Tr.node (17179869184, 29618779527) (Tr.node
    (17179869184, 29450425771) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29514967692) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29403368116) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30001472796) (Tr.node (17179869184, 29485996173) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552155933) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29416350121) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33233074816)`. -/
def tailBranch128484 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33233074816) tailBranch120803 tailBranch128483

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch128498 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30353105501) (Tr.node (17179869184, 29618487274) (Tr.node
    (17179869184, 29450425372) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29514944056) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29403352035) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30001460038) (Tr.node (17179869184, 29485898631) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552155899) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29416284838) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33210438793)`. -/
def tailBranch128499 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33210438793) tailBranch120818 tailBranch128498

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch128513 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30352558404) (Tr.node (17179869184, 29618233339) (Tr.node
    (17179869184, 29450424382) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29514925739) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29403337929) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30001457379) (Tr.node (17179869184, 29485809812) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552155533) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29416224331) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33179412200)`. -/
def tailBranch128514 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33179412200) tailBranch120833 tailBranch128513

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch128528 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30352011679) (Tr.node (17179869184, 29617979476) (Tr.node
    (17179869184, 29450423392) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29514907426) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29403323825) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30001454721) (Tr.node (17179869184, 29485721007) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552155167) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29416163830) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33148455408)`. -/
def tailBranch128529 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33148455408) tailBranch120848 tailBranch128528

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch128543 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30351246686) (Tr.node (17179869184, 29617761200) (Tr.node
    (17179869184, 29450422993) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29514883805) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29403307749) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30001452064) (Tr.node (17179869184, 29485640513) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552155133) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29416098571) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33125937026)`. -/
def tailBranch128544 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33125937026) tailBranch120863 tailBranch128543

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch128558 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30350482212) (Tr.node (17179869184, 29617507492) (Tr.node
    (17179869184, 29450422595) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29514860189) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29403293647) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30001439343) (Tr.node (17179869184, 29485551737) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552154768) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29416038084) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33110488313)`. -/
def tailBranch128559 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33110488313) tailBranch120878 tailBranch128558

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch128573 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30349936330) (Tr.node (17179869184, 29617253857) (Tr.node
    (17179869184, 29450422523) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29514830594) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29403281390) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30001436685) (Tr.node (17179869184, 29485462974) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552152829) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29415972840) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33100758570)`. -/
def tailBranch128574 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33100758570) tailBranch120893 tailBranch128573

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch128588 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30349390819) (Tr.node (17179869184, 29617000293) (Tr.node
    (17179869184, 29450422451) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29514801005) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29403269134) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30001434029) (Tr.node (17179869184, 29485374224) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552150890) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29415907604) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33091050522)`. -/
def tailBranch128589 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33091050522) tailBranch120908 tailBranch128588

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch128603 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30348628223) (Tr.node (17179869184, 29616708699) (Tr.node
    (17179869184, 29450422442) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29514777399) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29403258593) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30001433937) (Tr.node (17179869184, 29485293775) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552148952) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29415847137) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33075732997)`. -/
def tailBranch128604 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33075732997) tailBranch120923 tailBranch128603

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch128618 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30348083317) (Tr.node (17179869184, 29616455269) (Tr.node
    (17179869184, 29450422370) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29514759099) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29403248052) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30001428937) (Tr.node (17179869184, 29485221218) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552148586) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29415791257) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33060449472)`. -/
def tailBranch128619 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33060449472) tailBranch120938 tailBranch128618

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch128633 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30347538780) (Tr.node (17179869184, 29616163853) (Tr.node
    (17179869184, 29450422361) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29514740803) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29403239097) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30001423939) (Tr.node (17179869184, 29485156141) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552146650) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29415739782) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33050783892)`. -/
def tailBranch128634 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33050783892) tailBranch120953 tailBranch128633

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch128648 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30346994612) (Tr.node (17179869184, 29615872519) (Tr.node
    (17179869184, 29450422352) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29514722510) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29403230142) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30001418944) (Tr.node (17179869184, 29485091075) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552144714) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29415688312) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33041139671)`. -/
def tailBranch128649 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33041139671) tailBranch120968 tailBranch128648

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch128663 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30346234557) (Tr.node (17179869184, 29615581267) (Tr.node
    (17179869184, 29450422280) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29514708844) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29403219605) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30001401610) (Tr.node (17179869184, 29485026018) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552139971) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29415632452) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33035797925)`. -/
def tailBranch128664 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33035797925) tailBranch120983 tailBranch128663

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch128678 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30345222996) (Tr.node (17179869184, 29615328093) (Tr.node
    (17179869184, 29450421882) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29514699130) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29403207358) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30001384283) (Tr.node (17179869184, 29484968030) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552135230) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29415572024) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33033486242)`. -/
def tailBranch128679 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33033486242) tailBranch120998 tailBranch128678

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch128693 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30344463811) (Tr.node (17179869184, 29615110311) (Tr.node
    (17179869184, 29450421484) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29514689417) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29403196824) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30001379286) (Tr.node (17179869184, 29484902994) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552126451) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29415516176) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33028175929)`. -/
def tailBranch128694 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33028175929) tailBranch121013 tailBranch128693

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch128708 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30343705138) (Tr.node (17179869184, 29614892590) (Tr.node
    (17179869184, 29450421087) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29514679707) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29403186290) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30001374291) (Tr.node (17179869184, 29484837968) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552117674) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29415460335) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33022877248)`. -/
def tailBranch128709 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33022877248) tailBranch121028 tailBranch128708

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch128723 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30343162139) (Tr.node (17179869184, 29614707561) (Tr.node
    (17179869184, 29450420689) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29514669998) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29403177339) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30001374195) (Tr.node (17179869184, 29484765495) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552112935) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29415404501) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33013391592)`. -/
def tailBranch128724 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33013391592) tailBranch121043 tailBranch128723

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch128738 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30342404646) (Tr.node (17179869184, 29614552550) (Tr.node
    (17179869184, 29450420617) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29514656347) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29403166808) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30001371594) (Tr.node (17179869184, 29484700488) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552108196) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29415348673) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33008108202)`. -/
def tailBranch128739 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33008108202) tailBranch121058 tailBranch128738

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch128753 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30341862246) (Tr.node (17179869184, 29614424888) (Tr.node
    (17179869184, 29450420608) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29514638086) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29403156278) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30001371498) (Tr.node (17179869184, 29484628038) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552106259) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29415288281) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33002836309)`. -/
def tailBranch128754 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33002836309) tailBranch121073 tailBranch128753

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch128768 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30341320212) (Tr.node (17179869184, 29614297261) (Tr.node
    (17179869184, 29450420599) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29514619828) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29403145748) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30001371403) (Tr.node (17179869184, 29484555600) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552104322) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29415227896) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32997575865)`. -/
def tailBranch128769 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32997575865) tailBranch121088 tailBranch128768

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch128783 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30340778542) (Tr.node (17179869184, 29614194303) (Tr.node
    (17179869184, 29450420392) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29514606183) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29403133512) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30001366435) (Tr.node (17179869184, 29484490620) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552102386) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29415162770) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32988203348)`. -/
def tailBranch128784 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32988203348) tailBranch121103 tailBranch128783

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch128798 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30340023557) (Tr.node (17179869184, 29614066756) (Tr.node
    (17179869184, 29450419723) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29514587932) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29403119439) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30001366339) (Tr.node (17179869184, 29484425649) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552097654) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29415092726) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32982958025)`. -/
def tailBranch128799 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32982958025) tailBranch121118 tailBranch128798

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch128813 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30339482484) (Tr.node (17179869184, 29613963850) (Tr.node
    (17179869184, 29450418331) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29514564410) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29403103403) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30001366243) (Tr.node (17179869184, 29484353246) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552095718) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29415027614) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32973636069)`. -/
def tailBranch128814 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32973636069) tailBranch121133 tailBranch128813

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch128828 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30338941774) (Tr.node (17179869184, 29613860974) (Tr.node
    (17179869184, 29450416939) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29514540891) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29403087368) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30001366147) (Tr.node (17179869184, 29484280853) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552093783) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29414962511) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32964334182)`. -/
def tailBranch128829 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32964334182) tailBranch121148 tailBranch128828

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch128843 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30338578984) (Tr.node (17179869184, 29613758126) (Tr.node
    (17179869184, 29450414563) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29514511437) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29403069243) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30001361198) (Tr.node (17179869184, 29484215911) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552089055) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29414892492) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32949840297)`. -/
def tailBranch128844 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32949840297) tailBranch121163 tailBranch128843

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch128858 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30338358564) (Tr.node (17179869184, 29613677241) (Tr.node
    (17179869184, 29450413172) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29514481989) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29403048900) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30001361101) (Tr.node (17179869184, 29484143541) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552087120) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29414822481) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32940568365)`. -/
def tailBranch128859 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32940568365) tailBranch121178 tailBranch128858

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch128873 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30338245105) (Tr.node (17179869184, 29613615675) (Tr.node
    (17179869184, 29450412503) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29514445942) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29403030778) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30001356159) (Tr.node (17179869184, 29484078617) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552085186) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29414747378) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32926148803)`. -/
def tailBranch128874 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32926148803) tailBranch121193 tailBranch128873

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch128888 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30338131722) (Tr.node (17179869184, 29613554125) (Tr.node
    (17179869184, 29450411834) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29514409902) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29403012658) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30001351219) (Tr.node (17179869184, 29484013702) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552083251) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29414672284) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32911760019)`. -/
def tailBranch128889 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32911760019) tailBranch121208 tailBranch128888

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch128903 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30338089950) (Tr.node (17179869184, 29613509245) (Tr.node
    (17179869184, 29450410443) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29514373868) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29402992321) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30001334141) (Tr.node (17179869184, 29483955825) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552078530) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29414591921) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32902527804)`. -/
def tailBranch128904 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32902527804) tailBranch121223 tailBranch128903

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch128918 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30338048207) (Tr.node (17179869184, 29613447735) (Tr.node
    (17179869184, 29450408070) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29514330578) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29402969640) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30001297647) (Tr.node (17179869184, 29483904579) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552069802) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29414516844) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32888212262)`. -/
def tailBranch128919 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32888212262) tailBranch121238 tailBranch128918

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch128933 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30338042982) (Tr.node (17179869184, 29613366994) (Tr.node
    (17179869184, 29450406680) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29514294556) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29402949307) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30001234477) (Tr.node (17179869184, 29483853340) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552055845) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29414446870) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32879009580)`. -/
def tailBranch128934 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32879009580) tailBranch121253 tailBranch128933

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch128948 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30338037761) (Tr.node (17179869184, 29613286275) (Tr.node
    (17179869184, 29450405290) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29514258541) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29402928976) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30001171332) (Tr.node (17179869184, 29483802110) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552041892) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29414376905) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32869826376)`. -/
def tailBranch128949 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32869826376) tailBranch121268 tailBranch128948

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch128963 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30337996173) (Tr.node (17179869184, 29613183738) (Tr.node
    (17179869184, 29450403900) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29514229121) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29402906302) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30001134863) (Tr.node (17179869184, 29483757102) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552033167) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29414301855) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32864600940)`. -/
def tailBranch128964 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32864600940) tailBranch121283 tailBranch128963

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch128978 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30337990946) (Tr.node (17179869184, 29613081230) (Tr.node
    (17179869184, 29450401528) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29514193119) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29402881158) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30001117781) (Tr.node (17179869184, 29483705888) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552019221) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29414231905) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32855465888)`. -/
def tailBranch128979 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32855465888) tailBranch121298 tailBranch128978

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch128993 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30337987445) (Tr.node (17179869184, 29613000568) (Tr.node
    (17179869184, 29450400138) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29514163709) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29402858489) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30001100706) (Tr.node (17179869184, 29483648069) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552010498) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29414161963) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32846350048)`. -/
def tailBranch128994 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32846350048) tailBranch121313 tailBranch128993

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch129008 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30337983948) (Tr.node (17179869184, 29612919929) (Tr.node
    (17179869184, 29450398748) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29514134304) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29402835822) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30001083638) (Tr.node (17179869184, 29483590259) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552001778) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29414092030) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32837253338)`. -/
def tailBranch129009 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32837253338) tailBranch121328 tailBranch129008

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch129023 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30337978756) (Tr.node (17179869184, 29612839312) (Tr.node
    (17179869184, 29450398080) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29514098324) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29402813157) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30001066576) (Tr.node (17179869184, 29483539066) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551997058) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29414027013) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32828175679)`. -/
def tailBranch129024 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32828175679) tailBranch121343 tailBranch129023

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch129038 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30337937520) (Tr.node (17179869184, 29612758718) (Tr.node
    (17179869184, 29450396691) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29514062351) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29402788024) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30001061605) (Tr.node (17179869184, 29483494086) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551995119) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29413962005) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32822976804)`. -/
def tailBranch129039 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32822976804) tailBranch121358 tailBranch129038

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch129053 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30337896311) (Tr.node (17179869184, 29612656380) (Tr.node
    (17179869184, 29450394321) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29514019146) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29402760296) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30001056636) (Tr.node (17179869184, 29483454917) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551993180) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29413901732) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32813946156)`. -/
def tailBranch129054 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32813946156) tailBranch121373 tailBranch129053

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch129068 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30337855129) (Tr.node (17179869184, 29612554071) (Tr.node
    (17179869184, 29450391952) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29513975948) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29402732571) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30001051669) (Tr.node (17179869184, 29483415753) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551991242) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29413841467) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32804934303)`. -/
def tailBranch129069 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32804934303) tailBranch121388 tailBranch129068

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch129083 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30337849914) (Tr.node (17179869184, 29612473534) (Tr.node
    (17179869184, 29450390563) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29513924862) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29402702124) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30001046704) (Tr.node (17179869184, 29483376595) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551990866) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29413781208) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32799754090)`. -/
def tailBranch129084 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32799754090) tailBranch121403 tailBranch129083

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch129098 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30337846512) (Tr.node (17179869184, 29612371289) (Tr.node
    (17179869184, 29450389175) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29513865230) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29402668829) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30001029700) (Tr.node (17179869184, 29483342841) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551990839) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29413716232) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32797342132)`. -/
def tailBranch129099 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32797342132) tailBranch121418 tailBranch129098

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch129113 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30337841316) (Tr.node (17179869184, 29612269073) (Tr.node
    (17179869184, 29450386807) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29513796394) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29402632559) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30001024736) (Tr.node (17179869184, 29483309091) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551989947) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29413651262) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32792190115)`. -/
def tailBranch129114 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32792190115) tailBranch121433 tailBranch129113

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch129128 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30337836124) (Tr.node (17179869184, 29612166885) (Tr.node
    (17179869184, 29450384439) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29513727571) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29402596293) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30001019773) (Tr.node (17179869184, 29483275347) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551989055) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29413586300) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32787048732)`. -/
def tailBranch129129 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32787048732) tailBranch121448 tailBranch129128

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch129143 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30337795254) (Tr.node (17179869184, 29612086421) (Tr.node
    (17179869184, 29450380833) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29513667967) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29402563008) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30001002803) (Tr.node (17179869184, 29483246601) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551988163) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29413526068) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32784642515)`. -/
def tailBranch129144 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32784642515) tailBranch121463 tailBranch129143

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch129158 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30337790056) (Tr.node (17179869184, 29612025078) (Tr.node
    (17179869184, 29450378466) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29513599170) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29402529726) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30000997841) (Tr.node (17179869184, 29483212868) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551988135) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29413461121) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32782241245)`. -/
def tailBranch129159 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32782241245) tailBranch121478 tailBranch129158

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch129173 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30337786715) (Tr.node (17179869184, 29611980257) (Tr.node
    (17179869184, 29450374861) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29513530385) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29402499296) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30000992881) (Tr.node (17179869184, 29483184130) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551987762) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29413400902) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32777144720)`. -/
def tailBranch129174 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32777144720) tailBranch121493 tailBranch129173

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch129188 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30337783376) (Tr.node (17179869184, 29611935448) (Tr.node
    (17179869184, 29450371257) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29513461612) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29402468870) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30000987923) (Tr.node (17179869184, 29483155396) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551987388) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29413340690) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32772058629)`. -/
def tailBranch129189 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32772058629) tailBranch121508 tailBranch129188

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch129203 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30337778214) (Tr.node (17179869184, 29611874166) (Tr.node
    (17179869184, 29450368890) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29513382998) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29402435599) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30000970997) (Tr.node (17179869184, 29483126666) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551985461) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29413285025) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32769663118)`. -/
def tailBranch129204 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32769663118) tailBranch121523 tailBranch129203

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch129218 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30337737686) (Tr.node (17179869184, 29611829379) (Tr.node
    (17179869184, 29450367502) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29513314248) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29402399357) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30000954078) (Tr.node (17179869184, 29483092956) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551985088) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29413233727) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32767272492)`. -/
def tailBranch129219 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32767272492) tailBranch121538 tailBranch129218

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch129233 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30337732518) (Tr.node (17179869184, 29611768136) (Tr.node
    (17179869184, 29450366114) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29513235663) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29402366093) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30000949119) (Tr.node (17179869184, 29483064234) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551983162) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29413178075) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32762230327)`. -/
def tailBranch129234 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32762230327) tailBranch121553 tailBranch129233

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch129248 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30337727353) (Tr.node (17179869184, 29611706911) (Tr.node
    (17179869184, 29450364726) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29513157092) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29402332832) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30000944162) (Tr.node (17179869184, 29483035517) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551981237) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29413122430) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32757198399)`. -/
def tailBranch129249 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32757198399) tailBranch121568 tailBranch129248

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch129263 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30337686974) (Tr.node (17179869184, 29611662153) (Tr.node
    (17179869184, 29450362361) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29513068037) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29402296602) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30000939207) (Tr.node (17179869184, 29483001823) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551980864) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29413066791) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32754813550)`. -/
def tailBranch129264 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32754813550) tailBranch121583 tailBranch129263

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch129278 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30337578168) (Tr.node (17179869184, 29611600967) (Tr.node
    (17179869184, 29450360973) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29512989492) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29402257277) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30000939090) (Tr.node (17179869184, 29482973114) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551980490) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29413015515) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32749808279)`. -/
def tailBranch129279 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32749808279) tailBranch121598 tailBranch129278

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch129293 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30337469435) (Tr.node (17179869184, 29611556229) (Tr.node
    (17179869184, 29450358609) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29512900470) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29402217956) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30000936724) (Tr.node (17179869184, 29482948989) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551978567) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29412968423) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32744813111)`. -/
def tailBranch129294 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32744813111) tailBranch121613 tailBranch129293

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch129308 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30337360772) (Tr.node (17179869184, 29611511504) (Tr.node
    (17179869184, 29450356245) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29512811464) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29402178639) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30000934360) (Tr.node (17179869184, 29482924867) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551976645) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29412921337) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32739828003)`. -/
def tailBranch129309 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32739828003) tailBranch121628 tailBranch129308

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch129323 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30337252182) (Tr.node (17179869184, 29611450379) (Tr.node
    (17179869184, 29450352647) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29512711333) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29402142424) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30000934243) (Tr.node (17179869184, 29482904929) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551976271) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29412878255) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32737449453)`. -/
def tailBranch129324 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32737449453) tailBranch121643 tailBranch129323

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch129338 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30337042517) (Tr.node (17179869184, 29611405675) (Tr.node
    (17179869184, 29450347557) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29512611221) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29402103115) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30000931883) (Tr.node (17179869184, 29482884994) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551976244) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29412831180) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32732490496)`. -/
def tailBranch129339 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32732490496) tailBranch121658 tailBranch129338

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch129353 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30336934013) (Tr.node (17179869184, 29611374821) (Tr.node
    (17179869184, 29450343960) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29512499336) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29402060588) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30000929524) (Tr.node (17179869184, 29482860885) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551975364) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29412779937) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32724029700)`. -/
def tailBranch129354 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32724029700) tailBranch121673 tailBranch129353

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch129368 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30336825581) (Tr.node (17179869184, 29611343975) (Tr.node
    (17179869184, 29450340363) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29512387472) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29402018066) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30000927165) (Tr.node (17179869184, 29482836779) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551974485) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29412728699) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32715585808)`. -/
def tailBranch129369 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32715585808) tailBranch121688 tailBranch129368

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch129383 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30336717219) (Tr.node (17179869184, 29611313137) (Tr.node
    (17179869184, 29450338000) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29512287409) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29401972200) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30000915537) (Tr.node (17179869184, 29482808106) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551974458) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29412681639) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32710644406)`. -/
def tailBranch129384 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32710644406) tailBranch121703 tailBranch129383

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch129398 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30336676774) (Tr.node (17179869184, 29611268496) (Tr.node
    (17179869184, 29450334404) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29512198484) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29401922864) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30000903914) (Tr.node (17179869184, 29482784007) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551974431) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29412634585) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32708264387)`. -/
def tailBranch129399 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32708264387) tailBranch121718 tailBranch129398

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch129413 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30336568609) (Tr.node (17179869184, 29611223867) (Tr.node
    (17179869184, 29450329318) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29512120038) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29401869932) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30000876026) (Tr.node (17179869184, 29482759912) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551974404) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29412591530) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32703348586)`. -/
def tailBranch129414 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32703348586) tailBranch121733 tailBranch129413

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch129428 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30336460515) (Tr.node (17179869184, 29611179250) (Tr.node
    (17179869184, 29450324233) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29512041606) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29401817007) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30000848148) (Tr.node (17179869184, 29482735820) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551974378) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29412548479) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32698442530)`. -/
def tailBranch129429 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32698442530) tailBranch121748 tailBranch129428

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch129443 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30336252346) (Tr.node (17179869184, 29611134646) (Tr.node
    (17179869184, 29450320638) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29511963188) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29401760361) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30000797040) (Tr.node (17179869184, 29482715902) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551973500) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29412509249) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32696068409)`. -/
def tailBranch129444 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32696068409) tailBranch121763 tailBranch129443

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch129458 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30336044312) (Tr.node (17179869184, 29611073729) (Tr.node
    (17179869184, 29450318276) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29511894581) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29401707445) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30000769177) (Tr.node (17179869184, 29482695987) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551970578) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29412466209) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32691187588)`. -/
def tailBranch129459 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32691187588) tailBranch121778 tailBranch129458

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch129473 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30335936321) (Tr.node (17179869184, 29610993975) (Tr.node
    (17179869184, 29450315914) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29511816193) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29401650812) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30000718119) (Tr.node (17179869184, 29482676074) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551969701) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29412426987) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32686316385)`. -/
def tailBranch129474 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32686316385) tailBranch121793 tailBranch129473

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch129488 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30335828400) (Tr.node (17179869184, 29610914243) (Tr.node
    (17179869184, 29450313552) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29511737818) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29401594183) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30000667081) (Tr.node (17179869184, 29482656165) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551968824) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29412387769) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32681454761)`. -/
def tailBranch129489 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32681454761) tailBranch121808 tailBranch129488

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch129503 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30335787871) (Tr.node (17179869184, 29610853367) (Tr.node
    (17179869184, 29450311191) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29511649018) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29401537561) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30000585930) (Tr.node (17179869184, 29482632094) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551968797) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29412352191) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32673236257)`. -/
def tailBranch129504 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32673236257) tailBranch121823 tailBranch129503

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch129518 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30335782352) (Tr.node (17179869184, 29610792509) (Tr.node
    (17179869184, 29450309804) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29511570669) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29401477096) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30000534921) (Tr.node (17179869184, 29482603468) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551968770) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29412320073) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32668387953)`. -/
def tailBranch129519 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32668387953) tailBranch121838 tailBranch129518

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32666017655)`. -/
def tailBranch129533 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32666017655) (Tr.node (17179869184, 30335741910) (Tr.node (17179869184,
    29610747950) (Tr.node (17179869184, 29450307443) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29511481902) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29401420485) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30000507074) (Tr.node (17179869184,
    29482574847) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551967894) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29412287959) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch129534 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch129533 tailBranch121853

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32663651982)`. -/
def tailBranch129548 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32663651982) (Tr.node (17179869184, 30335701493) (Tr.node (17179869184,
    29610703404) (Tr.node (17179869184, 29450305083) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29511393151) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29401363880) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30000479238) (Tr.node (17179869184,
    29482546229) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551967018) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29412255849) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch129549 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch129548 tailBranch121868

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32661290916)`. -/
def tailBranch129563 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32661290916) (Tr.node (17179869184, 30335594194) (Tr.node (17179869184,
    29610672607) (Tr.node (17179869184, 29450303695) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29511293339) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29401307281) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30000467585) (Tr.node (17179869184,
    29482512667) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551964105) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29412220288) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch129564 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch129563 tailBranch121883

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32660515291)`. -/
def tailBranch129578 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32660515291) (Tr.node (17179869184, 30335388143) (Tr.node (17179869184,
    29610653024) (Tr.node (17179869184, 29450303024) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29511193545) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29401254406) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30000465174) (Tr.node (17179869184,
    29482484057) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551963229) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29412188185) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch129579 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch129578 tailBranch121898

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32660463599)`. -/
def tailBranch129593 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32660463599) (Tr.node (17179869184, 30335182226) (Tr.node (17179869184,
    29610622247) (Tr.node (17179869184, 29450302811) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29511093768) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29401205128) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30000465080) (Tr.node (17179869184,
    29482450506) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551963202) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29412159362) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch129594 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch129593 tailBranch121913

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32660412007)`. -/
def tailBranch129608 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32660412007) (Tr.node (17179869184, 30334976442) (Tr.node (17179869184,
    29610591480) (Tr.node (17179869184, 29450302599) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29510994010) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29401155856) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30000464986) (Tr.node (17179869184,
    29482416960) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551963175) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29412130542) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch129609 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch129608 tailBranch121928

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32660234107)`. -/
def tailBranch129623 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32660234107) (Tr.node (17179869184, 30334640521) (Tr.node (17179869184,
    29610547016) (Tr.node (17179869184, 29450302588) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29510882558) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29401102998) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30000464892) (Tr.node (17179869184,
    29482378081) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551962300) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29412098451) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch129624 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch129623 tailBranch121943

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32660183280)`. -/
def tailBranch129638 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32660183280) (Tr.node (17179869184, 30334434930) (Tr.node (17179869184,
    29610516262) (Tr.node (17179869184, 29450302577) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29510758769) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29401046430) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30000460215) (Tr.node (17179869184,
    29482344544) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551962273) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29412062913) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch129639 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch129638 tailBranch121958

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32660007112)`. -/
def tailBranch129653 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32660007112) (Tr.node (17179869184, 30334327727) (Tr.node (17179869184,
    29610485517) (Tr.node (17179869184, 29450302512) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29510647355) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29400993583) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30000444079) (Tr.node (17179869184,
    29482315952) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551961908) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29412023753) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch129654 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch129653 tailBranch121973

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32659831283)`. -/
def tailBranch129668 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32659831283) (Tr.node (17179869184, 30334220593) (Tr.node (17179869184,
    29610454780) (Tr.node (17179869184, 29450302447) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29510535960) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29400940741) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30000427949) (Tr.node (17179869184,
    29482287365) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551961543) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29411984597) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch129669 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch129668 tailBranch121988

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32659781853)`. -/
def tailBranch129683 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32659781853) (Tr.node (17179869184, 30334179952) (Tr.node (17179869184,
    29610435216) (Tr.node (17179869184, 29450302072) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29510436280) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29400884191) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30000393514) (Tr.node (17179869184,
    29482253844) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551961178) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29411949071) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch129684 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch129683 tailBranch122003

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32659732517)`. -/
def tailBranch129698 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32659732517) (Tr.node (17179869184, 30334073010) (Tr.node (17179869184,
    29610424307) (Tr.node (17179869184, 29450301130) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29510324926) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29400827647) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30000377391) (Tr.node (17179869184,
    29482225265) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551961151) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29411909925) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch129699 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch129698 tailBranch122018

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32658993817)`. -/
def tailBranch129713 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32658993817) (Tr.node (17179869184, 30334032388) (Tr.node (17179869184,
    29610404756) (Tr.node (17179869184, 29450299366) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29510213593) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29400767271) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30000342992) (Tr.node (17179869184,
    29482201232) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551960280) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29411866985) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch129714 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch129713 tailBranch122033

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32658256525)`. -/
def tailBranch129728 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32658256525) (Tr.node (17179869184, 30333991793) (Tr.node (17179869184,
    29610385211) (Tr.node (17179869184, 29450297603) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29510102279) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29400706901) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30000308606) (Tr.node (17179869184,
    29482177202) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551959410) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29411824050) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch129729 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch129728 tailBranch122048

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32657520636)`. -/
def tailBranch129743 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32657520636) (Tr.node (17179869184, 30333985973) (Tr.node (17179869184,
    29610374307) (Tr.node (17179869184, 29450295839) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29509978660) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29400642575) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30000249144) (Tr.node (17179869184,
    29482153175) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551959382) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29411777147) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch129744 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch129743 tailBranch122063

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32657470058)`. -/
def tailBranch129758 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32657470058) (Tr.node (17179869184, 30333980156) (Tr.node (17179869184,
    29610369538) (Tr.node (17179869184, 29450294898) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29509867384) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29400582217) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30000189704) (Tr.node (17179869184,
    29482133298) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551958512) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29411734222) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch129759 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch129758 tailBranch122078

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32657305508)`. -/
def tailBranch129773 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32657305508) (Tr.node (17179869184, 30333977790) (Tr.node (17179869184,
    29610358642) (Tr.node (17179869184, 29450293956) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29509767797) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29400517905) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30000130288) (Tr.node (17179869184,
    29482117175) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551958485) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29411695096) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch129774 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch129773 tailBranch122093

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32657141270)`. -/
def tailBranch129788 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32657141270) (Tr.node (17179869184, 30333975426) (Tr.node (17179869184,
    29610347749) (Tr.node (17179869184, 29450293015) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29509668228) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29400453599) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30000070895) (Tr.node (17179869184,
    29482101055) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551958458) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29411655975) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch129789 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch129788 tailBranch122108

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch129790 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch125949 tailBranch129789

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32656977342)`. -/
def tailBranch129803 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32656977342) (Tr.node (17179869184, 30333945411) (Tr.node (17179869184,
    29610328244) (Tr.node (17179869184, 29450292639) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29509579693) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29400393259) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29999979706) (Tr.node (17179869184,
    29482081188) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551958431) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29411616858) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch129804 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch129803 tailBranch122123

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch129805 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch125964 tailBranch129804

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32656928727)`. -/
def tailBranch129818 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32656928727) (Tr.node (17179869184, 30333943042) (Tr.node (17179869184,
    29610297644) (Tr.node (17179869184, 29450291698) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29509491173) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29400328967) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29999849965) (Tr.node (17179869184,
    29482057183) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551958403) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29411577746) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch129819 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch129818 tailBranch122138

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch129820 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch125979 tailBranch129819

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32656880203)`. -/
def tailBranch129833 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32656880203) (Tr.node (17179869184, 30333937305) (Tr.node (17179869184,
    29610253469) (Tr.node (17179869184, 29450289937) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29509413032) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29400264681) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29999758833) (Tr.node (17179869184,
    29482033183) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551957535) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29411542254) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch129834 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch129833 tailBranch122153

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch129835 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch125994 tailBranch129834

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32656831770)`. -/
def tailBranch129848 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32656831770) (Tr.node (17179869184, 30333931571) (Tr.node (17179869184,
    29610209306) (Tr.node (17179869184, 29450288176) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29509334904) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29400200402) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29999667737) (Tr.node (17179869184,
    29482009185) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551956668) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29411506767) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch129849 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch129848 tailBranch122168

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch129850 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch126009 tailBranch129849

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32656671888)`. -/
def tailBranch129863 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32656671888) (Tr.node (17179869184, 30333925841) (Tr.node (17179869184,
    29610178725) (Tr.node (17179869184, 29450285340) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29509266502) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29400132048) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29999538179) (Tr.node (17179869184,
    29481989328) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551953787) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29411471283) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch129864 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch129863 tailBranch122183

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch129865 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch126024 tailBranch129864

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32656624145)`. -/
def tailBranch129878 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32656624145) (Tr.node (17179869184, 30333923502) (Tr.node (17179869184,
    29610159231) (Tr.node (17179869184, 29450283580) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29509207175) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29400063701) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29999363441) (Tr.node (17179869184,
    29481969474) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551952919) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29411432190) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch129879 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch129878 tailBranch122198

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch129880 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch126039 tailBranch129879

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32656465780)`. -/
def tailBranch129893 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32656465780) (Tr.node (17179869184, 30333893822) (Tr.node (17179869184,
    29610148335) (Tr.node (17179869184, 29450280745) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29509138799) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29399995361) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29999188770) (Tr.node (17179869184,
    29481945489) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551950040) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29411389314) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch129894 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch129893 tailBranch122213

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch129895 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch126054 tailBranch129894

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32656307711)`. -/
def tailBranch129908 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32656307711) (Tr.node (17179869184, 30333864161) (Tr.node (17179869184,
    29610137442) (Tr.node (17179869184, 29450277911) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29509070435) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29399927028) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29999014166) (Tr.node (17179869184,
    29481921507) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551947161) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29411346442) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch129909 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch129908 tailBranch122228

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch129910 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch126069 tailBranch129909

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32655287570)`. -/
def tailBranch129923 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32655287570) (Tr.node (17179869184, 30333861811) (Tr.node (17179869184,
    29610126552) (Tr.node (17179869184, 29450273748) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29509011136) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29399862781) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29998884760) (Tr.node (17179869184,
    29481893008) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551941102) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29411307362) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch129924 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch129923 tailBranch122243

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch129925 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch126084 tailBranch129924

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32652662568)`. -/
def tailBranch129938 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32652662568) (Tr.node (17179869184, 30333832216) (Tr.node (17179869184,
    29610115665) (Tr.node (17179869184, 29450270915) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29508942798) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29399802491) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29998793767) (Tr.node (17179869184,
    29481859601) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551938224) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29411268286) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch129939 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch129938 tailBranch122258

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch129940 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch126099 tailBranch129939

end TernaryGoldbach.MinorArcs.G2TailNum
