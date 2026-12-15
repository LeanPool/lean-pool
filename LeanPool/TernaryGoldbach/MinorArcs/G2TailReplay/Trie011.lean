/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Trie009
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Trie010
public import LeanPool.TernaryGoldbach.MinorArcs.T2Kernel

/-! # Shared branches of the rounded tail weights -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.G2TailNum

open TernaryGoldbach.MinorArcs.T2K (Tr)

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33880639530)`. -/
def tailBranch61091 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33880639530) (Tr.node (17179869184, 31077038254) (Tr.node (17179869184,
    30145590180) (Tr.node (17179869184, 29601402097) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29825158102) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29527153195) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30557219315) (Tr.node (17179869184,
    29654494379) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30032619457) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554152885) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61092 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61091 tailBranch57507

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50941347603)`. -/
def tailBranch61093 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50941347603) tailBranch59300 tailBranch61092

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61094 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61093 tailBranch60197

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33846078427)`. -/
def tailBranch61105 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33846078427) (Tr.node (17179869184, 31076709962) (Tr.node (17179869184,
    30145571251) (Tr.node (17179869184, 29601297927) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29824583013) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29527061759) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30555458918) (Tr.node (17179869184,
    29654056131) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30032439442) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554131594) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61106 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61105 tailBranch57521

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50819982877)`. -/
def tailBranch61107 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50819982877) tailBranch59314 tailBranch61106

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61108 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61107 tailBranch60211

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33811618233)`. -/
def tailBranch61119 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33811618233) (Tr.node (17179869184, 31076638665) (Tr.node (17179869184,
    30145517762) (Tr.node (17179869184, 29601172806) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29824079742) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29526970341) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30553276197) (Tr.node (17179869184,
    29653667176) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30032199848) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554102113) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61120 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61119 tailBranch57535

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50817983282)`. -/
def tailBranch61121 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50817983282) tailBranch59328 tailBranch61120

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61122 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61121 tailBranch60225

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33777258359)`. -/
def tailBranch61133 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33777258359) (Tr.node (17179869184, 31076567450) (Tr.node (17179869184,
    30145412220) (Tr.node (17179869184, 29601068684) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29823505075) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29526891704) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30551518082) (Tr.node (17179869184,
    29653229199) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30032019961) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554080829) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61134 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61133 tailBranch57549

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50754478517)`. -/
def tailBranch61135 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50754478517) tailBranch59342 tailBranch61134

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61136 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61135 tailBranch60239

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33742998224)`. -/
def tailBranch61147 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33742998224) (Tr.node (17179869184, 31076496319) (Tr.node (17179869184,
    30145306734) (Tr.node (17179869184, 29600964589) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29822930606) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29526813082) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30549761251) (Tr.node (17179869184,
    29652791350) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30031840148) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554059551) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61148 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61147 tailBranch57563

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50691691336)`. -/
def tailBranch61149 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50691691336) tailBranch59356 tailBranch61148

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61150 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61149 tailBranch60253

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33721329082)`. -/
def tailBranch61161 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33721329082) (Tr.node (17179869184, 31076494916) (Tr.node (17179869184,
    30145201303) (Tr.node (17179869184, 29600839575) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29822280116) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29526746270) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30548005703) (Tr.node (17179869184,
    29652402709) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30031600908) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554030093) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61162 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61161 tailBranch57577

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50690294537)`. -/
def tailBranch61163 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50690294537) tailBranch59370 tailBranch61162

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61164 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61163 tailBranch60267

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33687306763)`. -/
def tailBranch61175 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33687306763) (Tr.node (17179869184, 31076424139) (Tr.node (17179869184,
    30145147859) (Tr.node (17179869184, 29600735527) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29821706017) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29526667683) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30546627289) (Tr.node (17179869184,
    29651965131) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30031361768) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554008823) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61176 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61175 tailBranch57591

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50688913173)`. -/
def tailBranch61177 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50688913173) tailBranch59384 tailBranch61176

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61178 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61177 tailBranch60281

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33665730679)`. -/
def tailBranch61189 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33665730679) (Tr.node (17179869184, 31076422765) (Tr.node (17179869184,
    30145128881) (Tr.node (17179869184, 29600610582) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29821132116) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29526576371) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30544874592) (Tr.node (17179869184,
    29651475747) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30031182135) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29553994406) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61190 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61189 tailBranch57605

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50631215612)`. -/
def tailBranch61191 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50631215612) tailBranch59398 tailBranch61190

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61192 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61191 tailBranch60295

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33644216506)`. -/
def tailBranch61203 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33644216506) (Tr.node (17179869184, 31076421392) (Tr.node (17179869184,
    30145109913) (Tr.node (17179869184, 29600485668) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29820558412) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29526485077) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30543123171) (Tr.node (17179869184,
    29650986506) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30031002576) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29553979993) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61204 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61203 tailBranch57619

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50574141820)`. -/
def tailBranch61205 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50574141820) tailBranch59412 tailBranch61204

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61206 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61205 tailBranch60309

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33632228599)`. -/
def tailBranch61217 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33632228599) (Tr.node (17179869184, 31076306525) (Tr.node (17179869184,
    30145056600) (Tr.node (17179869184, 29600360786) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29819908897) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29526406532) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30541747255) (Tr.node (17179869184,
    29650442626) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30030763788) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29553958741) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61218 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61217 tailBranch57633

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50318197363)`. -/
def tailBranch61219 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50318197363) tailBranch59426 tailBranch61218

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61220 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61219 tailBranch60323

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33620274894)`. -/
def tailBranch61231 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33620274894) (Tr.node (17179869184, 31076305129) (Tr.node (17179869184,
    30144951642) (Tr.node (17179869184, 29600213131) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29819335562) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29526339774) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30540701143) (Tr.node (17179869184,
    29649953655) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30030457403) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29553937492) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61232 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61231 tailBranch57647

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 49729520818)`. -/
def tailBranch61233 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 49729520818) tailBranch59440 tailBranch61232

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61234 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61233 tailBranch60337

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33608355197)`. -/
def tailBranch61245 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33608355197) (Tr.node (17179869184, 31076190764) (Tr.node (17179869184,
    30144777795) (Tr.node (17179869184, 29600088307) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29818833608) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29526273029) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30539655792) (Tr.node (17179869184,
    29649516642) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30030075072) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29553908088) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61246 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61245 tailBranch57661

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 48682784597)`. -/
def tailBranch61247 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 48682784597) tailBranch59454 tailBranch61246

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 41702404677)`. -/
def tailBranch61248 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 41702404677) tailBranch61247 tailBranch60351

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33596469314)`. -/
def tailBranch61259 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33596469314) (Tr.node (17179869184, 31076076530) (Tr.node (17179869184,
    30144604040) (Tr.node (17179869184, 29599963515) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29818331828) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29526206297) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30538611201) (Tr.node (17179869184,
    29649079758) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30029692901) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29553878691) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61260 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61259 tailBranch57675

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 47646895579)`. -/
def tailBranch61261 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 47646895579) tailBranch59468 tailBranch61260

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 38177924936)`. -/
def tailBranch61262 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 38177924936) tailBranch61261 tailBranch60365

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33591210641)`. -/
def tailBranch61273 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33591210641) (Tr.node (17179869184, 31076075088) (Tr.node (17179869184,
    30144344304) (Tr.node (17179869184, 29599859617) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29817896596) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29526139578) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30537567368) (Tr.node (17179869184,
    29648643000) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30029310889) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29553857454) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61274 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61273 tailBranch57689

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 47068293000)`. -/
def tailBranch61275 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 47068293000) tailBranch59482 tailBranch61274

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 37264160492)`. -/
def tailBranch61276 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 37264160492) tailBranch61275 tailBranch60379

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33589898982)`. -/
def tailBranch61287 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33589898982) (Tr.node (17179869184, 31076006797) (Tr.node (17179869184,
    30144084705) (Tr.node (17179869184, 29599734894) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29817395183) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29526083671) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30536806652) (Tr.node (17179869184,
    29648255200) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30029004924) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29553836221) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61288 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61287 tailBranch57703

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 46495564660)`. -/
def tailBranch61289 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 46495564660) tailBranch59496 tailBranch61288

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 37256474546)`. -/
def tailBranch61290 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 37256474546) tailBranch61289 tailBranch60393

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33584684609)`. -/
def tailBranch61301 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33584684609) (Tr.node (17179869184, 31075938584) (Tr.node (17179869184,
    30143911144) (Tr.node (17179869184, 29599587456) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29816822957) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29526016982) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30535764553) (Tr.node (17179869184,
    29647818712) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30028699086) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29553806848) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61302 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61301 tailBranch57717

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45928592482)`. -/
def tailBranch61303 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45928592482) tailBranch59510 tailBranch61302

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 36721125082)`. -/
def tailBranch61304 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 36721125082) tailBranch61303 tailBranch60407

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33579484863)`. -/
def tailBranch61315 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33579484863) (Tr.node (17179869184, 31075870450) (Tr.node (17179869184,
    30143737674) (Tr.node (17179869184, 29599440056) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29816250927) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29525950307) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30534723209) (Tr.node (17179869184,
    29647382351) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30028393375) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29553777481) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61316 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61315 tailBranch57731

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45367261911)`. -/
def tailBranch61317 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45367261911) tailBranch59524 tailBranch61316

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 36200444588)`. -/
def tailBranch61318 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 36200444588) tailBranch61317 tailBranch60421

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33578169645)`. -/
def tailBranch61329 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33578169645) (Tr.node (17179869184, 31075558401) (Tr.node (17179869184,
    30143632850) (Tr.node (17179869184, 29599315417) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29815603515) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29525894429) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30533963769) (Tr.node (17179869184,
    29646946118) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30028012098) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29553756259) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61330 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61329 tailBranch57745

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45108774239)`. -/
def tailBranch61331 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45108774239) tailBranch59538 tailBranch61330

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 36198758414)`. -/
def tailBranch61332 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 36198758414) tailBranch61331 tailBranch60435

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33573013236)`. -/
def tailBranch61343 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33573013236) (Tr.node (17179869184, 31074826490) (Tr.node (17179869184,
    30143579427) (Tr.node (17179869184, 29599190809) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29815031852) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29525848393) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30532924150) (Tr.node (17179869184,
    29646510012) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30027546990) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29553726907) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61344 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61343 tailBranch57759

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45034626924)`. -/
def tailBranch61345 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45034626924) tailBranch59552 tailBranch61344

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 35732226025)`. -/
def tailBranch61346 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 35732226025) tailBranch61345 tailBranch60449

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33571698165)`. -/
def tailBranch61357 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33571698165) (Tr.node (17179869184, 31073499982) (Tr.node (17179869184,
    30143560218) (Tr.node (17179869184, 29599043533) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29814384910) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29525811243) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30531560952) (Tr.node (17179869184,
    29646022463) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30027165996) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29553697562) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61358 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61357 tailBranch57773

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45032967219)`. -/
def tailBranch61359 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45032967219) tailBranch59566 tailBranch61358

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 67708721175)`. -/
def tailBranch61360 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 67708721175) tailBranch61359 tailBranch60463

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33570386742)`. -/
def tailBranch61371 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33570386742) (Tr.node (17179869184, 31072174994) (Tr.node (17179869184,
    30143541018) (Tr.node (17179869184, 29598896294) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29813738189) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29525774100) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30530198738) (Tr.node (17179869184,
    29645535056) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30026785161) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29553668223) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61372 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61371 tailBranch57787

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45031323397)`. -/
def tailBranch61373 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45031323397) tailBranch59580 tailBranch61372

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 64045733940)`. -/
def tailBranch61374 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 64045733940) tailBranch61373 tailBranch60477

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61375 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61374 tailBranch60926

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33569078946)`. -/
def tailBranch61385 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33569078946) (Tr.node (17179869184, 31070851523) (Tr.node (17179869184,
    30143538884) (Tr.node (17179869184, 29598724519) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29813167063) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29525744884) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30528470277) (Tr.node (17179869184,
    29645099302) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30026320705) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29553629451) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61386 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61385 tailBranch57801

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44997704789)`. -/
def tailBranch61387 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44997704789) tailBranch59594 tailBranch61386

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 63090765716)`. -/
def tailBranch61388 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 63090765716) tailBranch61387 tailBranch60491

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61389 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61388 tailBranch60940

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33564021128)`. -/
def tailBranch61399 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33564021128) (Tr.node (17179869184, 31070121223) (Tr.node (17179869184,
    30143519718) (Tr.node (17179869184, 29598577349) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29812520811) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29525707758) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30526743062) (Tr.node (17179869184,
    29644712281) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30025764416) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29553579939) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61400 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61399 tailBranch57815

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44996256144)`. -/
def tailBranch61401 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44996256144) tailBranch59608 tailBranch61400

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 63083626260)`. -/
def tailBranch61402 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 63083626260) tailBranch61401 tailBranch60505

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61403 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61402 tailBranch60954

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33558977224)`. -/
def tailBranch61413 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33558977224) (Tr.node (17179869184, 31069391757) (Tr.node (17179869184,
    30143500563) (Tr.node (17179869184, 29598405668) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29811950051) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29525661777) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30524607275) (Tr.node (17179869184,
    29644371078) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30025108102) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29553530437) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61414 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61413 tailBranch57829

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44964004112)`. -/
def tailBranch61415 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44964004112) tailBranch59622 tailBranch61414

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 62495028173)`. -/
def tailBranch61416 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 62495028173) tailBranch61415 tailBranch60519

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61417 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61416 tailBranch60968

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33553947157)`. -/
def tailBranch61427 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33553947157) (Tr.node (17179869184, 31068663123) (Tr.node (17179869184,
    30143481417) (Tr.node (17179869184, 29598234030) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29811379486) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29525615806) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30522473026) (Tr.node (17179869184,
    29644029974) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30024452060) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29553480947) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61428 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61427 tailBranch57843

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44932049338)`. -/
def tailBranch61429 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44932049338) tailBranch59636 tailBranch61428

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 61919658134)`. -/
def tailBranch61430 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 61919658134) tailBranch61429 tailBranch60533

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61431 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61430 tailBranch60982

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33542837956)`. -/
def tailBranch61441 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33542837956) (Tr.node (17179869184, 31068350151) (Tr.node (17179869184,
    30143428348) (Tr.node (17179869184, 29598086960) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29810809116) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29525578699) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30519888217) (Tr.node (17179869184,
    29643643318) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30023896383) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29553442203) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61442 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61441 tailBranch57857

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44780367088)`. -/
def tailBranch61443 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44780367088) tailBranch59650 tailBranch61442

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 61356934621)`. -/
def tailBranch61444 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 61356934621) tailBranch61443 tailBranch60547

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61445 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61444 tailBranch60996

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33537821986)`. -/
def tailBranch61455 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33537821986) (Tr.node (17179869184, 31067623746) (Tr.node (17179869184,
    30143324489) (Tr.node (17179869184, 29597939926) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29810309409) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29525549504) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30517756728) (Tr.node (17179869184,
    29643256774) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30023240928) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29553392738) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61456 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61455 tailBranch57871

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44424736831)`. -/
def tailBranch61457 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44424736831) tailBranch59664 tailBranch61456

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 61356199286)`. -/
def tailBranch61458 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 61356199286) tailBranch61457 tailBranch60561

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61459 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61458 tailBranch61010

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33536494485)`. -/
def tailBranch61469 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33536494485) (Tr.node (17179869184, 31066313905) (Tr.node (17179869184,
    30143271454) (Tr.node (17179869184, 29597792931) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29809739453) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29525520314) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30515175975) (Tr.node (17179869184,
    29642821882) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30022685672) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29553331248) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61470 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61469 tailBranch57885

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44274327414)`. -/
def tailBranch61471 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44274327414) tailBranch59678 tailBranch61470

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 60840684598)`. -/
def tailBranch61472 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 60840684598) tailBranch61471 tailBranch60575

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 67016459577)`. -/
def tailBranch61473 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 67016459577) tailBranch61472 tailBranch61024

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33535170587)`. -/
def tailBranch61483 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33535170587) (Tr.node (17179869184, 31065005551) (Tr.node (17179869184,
    30143218446) (Tr.node (17179869184, 29597645972) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29809169693) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29525491131) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30512597074) (Tr.node (17179869184,
    29642387116) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30022130645) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29553269772) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61484 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61483 tailBranch57899

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44125254987)`. -/
def tailBranch61485 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44125254987) tailBranch59692 tailBranch61484

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 60335799840)`. -/
def tailBranch61486 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 60335799840) tailBranch61485 tailBranch60589

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 60507100976)`. -/
def tailBranch61487 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 60507100976) tailBranch61486 tailBranch61038

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33533850271)`. -/
def tailBranch61497 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33533850271) (Tr.node (17179869184, 31064280489) (Tr.node (17179869184,
    30143114813) (Tr.node (17179869184, 29597521639) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29808670450) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29525461953) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30509527437) (Tr.node (17179869184,
    29642000882) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30021476089) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29553194978) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61498 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61497 tailBranch57913

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 43783261201)`. -/
def tailBranch61499 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 43783261201) tailBranch59706 tailBranch61498

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 59841115476)`. -/
def tailBranch61500 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 59841115476) tailBranch61499 tailBranch60603

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 60500995781)`. -/
def tailBranch61501 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 60500995781) tailBranch61500 tailBranch61052

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33533844459)`. -/
def tailBranch61511 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33533844459) (Tr.node (17179869184, 31063556248) (Tr.node (17179869184,
    30143061838) (Tr.node (17179869184, 29597374761) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29808101103) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29525439729) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30506951898) (Tr.node (17179869184,
    29641566383) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30020921482) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29553133527) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61512 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61511 tailBranch57927

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 43174824277)`. -/
def tailBranch61513 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 43174824277) tailBranch59720 tailBranch61512

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 59356227488)`. -/
def tailBranch61514 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 59356227488) tailBranch61513 tailBranch60617

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 60495220763)`. -/
def tailBranch61515 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 60495220763) tailBranch61514 tailBranch61066

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33532537852)`. -/
def tailBranch61525 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33532537852) (Tr.node (17179869184, 31063242811) (Tr.node (17179869184,
    30142958345) (Tr.node (17179869184, 29597203472) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29807602178) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29525410565) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30504378204) (Tr.node (17179869184,
    29641080809) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30020458475) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29553084104) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61526 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61525 tailBranch57941

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 42836764224)`. -/
def tailBranch61527 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 42836764224) tailBranch59734 tailBranch61526

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 59355307223)`. -/
def tailBranch61528 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 59355307223) tailBranch61527 tailBranch60631

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 56655513447)`. -/
def tailBranch61529 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 56655513447) tailBranch61528 tailBranch61080

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33531234753)`. -/
def tailBranch61539 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33531234753) (Tr.node (17179869184, 31062929728) (Tr.node (17179869184,
    30142854906) (Tr.node (17179869184, 29597032226) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29807103424) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29525381407) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30501806354) (Tr.node (17179869184,
    29640595376) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30019995659) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29553034692) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61540 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61539 tailBranch57955

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 42501606009)`. -/
def tailBranch61541 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 42501606009) tailBranch59748 tailBranch61540

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 59354404487)`. -/
def tailBranch61542 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 59354404487) tailBranch61541 tailBranch60645

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 53003185156)`. -/
def tailBranch61543 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 53003185156) tailBranch61542 tailBranch61094

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33531228088)`. -/
def tailBranch61553 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33531228088) (Tr.node (17179869184, 31062857087) (Tr.node (17179869184,
    30142801971) (Tr.node (17179869184, 29596885447) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29806670357) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29525344372) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30498746603) (Tr.node (17179869184,
    29640161227) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30019533035) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552995991) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61554 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61553 tailBranch57969

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 42169300240)`. -/
def tailBranch61555 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 42169300240) tailBranch59762 tailBranch61554

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 58929135870)`. -/
def tailBranch61556 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 58929135870) tailBranch61555 tailBranch60659

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 52990200922)`. -/
def tailBranch61557 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 52990200922) tailBranch61556 tailBranch61108

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33530282143)`. -/
def tailBranch61567 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33530282143) (Tr.node (17179869184, 31062545076) (Tr.node (17179869184,
    30142698671) (Tr.node (17179869184, 29596761239) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29806237437) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29525315224) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30496178095) (Tr.node (17179869184,
    29639676091) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30018979462) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552966689) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61568 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61567 tailBranch57983

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 42020150900)`. -/
def tailBranch61569 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 42020150900) tailBranch59776 tailBranch61568

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 58511670788)`. -/
def tailBranch61570 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 58511670788) tailBranch61569 tailBranch60673

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 50669042356)`. -/
def tailBranch61571 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 50669042356) tailBranch61570 tailBranch61122

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33529338717)`. -/
def tailBranch61581 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33529338717) (Tr.node (17179869184, 31062472424) (Tr.node (17179869184,
    30142595424) (Tr.node (17179869184, 29596657708) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29805865488) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29525293016) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30494057263) (Tr.node (17179869184,
    29639191095) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30018326868) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552945478) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61582 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61581 tailBranch57997

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41980504147)`. -/
def tailBranch61583 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41980504147) tailBranch59790 tailBranch61582

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 58509024506)`. -/
def tailBranch61584 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 58509024506) tailBranch61583 tailBranch60687

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 50667487166)`. -/
def tailBranch61585 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 50667487166) tailBranch61584 tailBranch61136

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33528397797)`. -/
def tailBranch61595 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33528397797) (Tr.node (17179869184, 31062399853) (Tr.node (17179869184,
    30142492232) (Tr.node (17179869184, 29596554204) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29805493666) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29525270813) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30491937945) (Tr.node (17179869184,
    29638706241) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30017674544) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552924272) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61596 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61595 tailBranch58011

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41941186417)`. -/
def tailBranch61597 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41941186417) tailBranch59804 tailBranch61596

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 58506425063)`. -/
def tailBranch61598 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 58506425063) tailBranch61597 tailBranch60701

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 50665995471)`. -/
def tailBranch61599 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 50665995471) tailBranch61598 tailBranch61150

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 109908892417)`. -/
def tailBranch61600 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 109908892417) tailBranch61599 tailBranch61375

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33528392490)`. -/
def tailBranch61609 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33528392490) (Tr.node (17179869184, 31062089617) (Tr.node (17179869184,
    30142322222) (Tr.node (17179869184, 29596469478) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29805061231) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29525241685) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30489375601) (Tr.node (17179869184,
    29638272552) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30017022489) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552903070) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61610 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61609 tailBranch58025

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41902192292)`. -/
def tailBranch61611 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41902192292) tailBranch59818 tailBranch61610

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 58248709796)`. -/
def tailBranch61612 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 58248709796) tailBranch61611 tailBranch60715

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 50664562289)`. -/
def tailBranch61613 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 50664562289) tailBranch61612 tailBranch61164

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 109630761389)`. -/
def tailBranch61614 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 109630761389) tailBranch61613 tailBranch61389

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33528387197)`. -/
def tailBranch61623 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33528387197) (Tr.node (17179869184, 31062017036) (Tr.node (17179869184,
    30142219107) (Tr.node (17179869184, 29596366030) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29804563656) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29525212563) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30486328936) (Tr.node (17179869184,
    29637838988) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30016469710) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552888647) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61624 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61623 tailBranch58039

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41901868767)`. -/
def tailBranch61625 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41901868767) tailBranch59832 tailBranch61624

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 57152162210)`. -/
def tailBranch61626 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 57152162210) tailBranch61625 tailBranch60729

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 49133022635)`. -/
def tailBranch61627 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 49133022635) tailBranch61626 tailBranch61178

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 86923850639)`. -/
def tailBranch61628 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 86923850639) tailBranch61627 tailBranch61403

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33527464277)`. -/
def tailBranch61637 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33527464277) (Tr.node (17179869184, 31061944535) (Tr.node (17179869184,
    30142166206) (Tr.node (17179869184, 29596281342) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29803996421) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29525190370) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30482756833) (Tr.node (17179869184,
    29637453683) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30016007943) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552874227) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61638 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61637 tailBranch58053

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41876718170)`. -/
def tailBranch61639 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41876718170) tailBranch59846 tailBranch61638

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 56893903635)`. -/
def tailBranch61640 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 56893903635) tailBranch61639 tailBranch60743

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 47657187841)`. -/
def tailBranch61641 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 47657187841) tailBranch61640 tailBranch61192

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 86923376067)`. -/
def tailBranch61642 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 86923376067) tailBranch61641 tailBranch61417

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33526543783)`. -/
def tailBranch61651 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33526543783) (Tr.node (17179869184, 31061872116) (Tr.node (17179869184,
    30142113333) (Tr.node (17179869184, 29596196675) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29803429379) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29525168182) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30479187272) (Tr.node (17179869184,
    29637068490) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30015546366) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552859810) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61652 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61651 tailBranch58067

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41851769587)`. -/
def tailBranch61653 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41851769587) tailBranch59860 tailBranch61652

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 56639913992)`. -/
def tailBranch61654 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 56639913992) tailBranch61653 tailBranch60757

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 46233147546)`. -/
def tailBranch61655 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 46233147546) tailBranch61654 tailBranch61206

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 86922939503)`. -/
def tailBranch61656 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 86922939503) tailBranch61655 tailBranch61431

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33526539287)`. -/
def tailBranch61665 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33526539287) (Tr.node (17179869184, 31061564339) (Tr.node (17179869184,
    30142060487) (Tr.node (17179869184, 29596093316) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29802932266) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29525139080) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30475052154) (Tr.node (17179869184,
    29636635332) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30015167488) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552845396) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61666 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61665 tailBranch58081

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41827019801)`. -/
def tailBranch61667 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41827019801) tailBranch59874 tailBranch61666

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 56639893876)`. -/
def tailBranch61668 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 56639893876) tailBranch61667 tailBranch60771

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 46225086814)`. -/
def tailBranch61669 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 46225086814) tailBranch61668 tailBranch61220

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 74016607389)`. -/
def tailBranch61670 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 74016607389) tailBranch61669 tailBranch61445

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33525355174)`. -/
def tailBranch61679 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33525355174) (Tr.node (17179869184, 31061491910) (Tr.node (17179869184,
    30141957679) (Tr.node (17179869184, 29595969413) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29802500438) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29525116900) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30471487280) (Tr.node (17179869184,
    29636250348) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30014788766) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552836449) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61680 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61679 tailBranch58095

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41802465666)`. -/
def tailBranch61681 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41802465666) tailBranch59888 tailBranch61680

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 56401969326)`. -/
def tailBranch61682 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 56401969326) tailBranch61681 tailBranch60785

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 45338791172)`. -/
def tailBranch61683 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 45338791172) tailBranch61682 tailBranch61234

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 73946059550)`. -/
def tailBranch61684 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 73946059550) tailBranch61683 tailBranch61459

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33525350338)`. -/
def tailBranch61693 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33525350338) (Tr.node (17179869184, 31061185174) (Tr.node (17179869184,
    30141904866) (Tr.node (17179869184, 29595823116) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29802068757) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29525100700) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30468449644) (Tr.node (17179869184,
    29635817455) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30014327829) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552831671) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41802317817)`. -/
def tailBranch61694 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41802317817) tailBranch61693 tailBranch58109

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61695 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61694 tailBranch59902

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61696 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch60799 tailBranch61695

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61697 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61248 tailBranch61696

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61698 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61473 tailBranch61697

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33525345514)`. -/
def tailBranch61707 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33525345514) (Tr.node (17179869184, 31060878780) (Tr.node (17179869184,
    30141852081) (Tr.node (17179869184, 29595676856) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29801637222) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29525084503) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30465414163) (Tr.node (17179869184,
    29635384687) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30013867082) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552826894) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41802171118)`. -/
def tailBranch61708 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41802171118) tailBranch61707 tailBranch58123

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61709 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61708 tailBranch59916

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61710 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch60813 tailBranch61709

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61711 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61262 tailBranch61710

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61712 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61487 tailBranch61711

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61713 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61600 tailBranch61712

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33524462047)`. -/
def tailBranch61721 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33524462047) (Tr.node (17179869184, 31060806251) (Tr.node (17179869184,
    30141832736) (Tr.node (17179869184, 29595530633) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29801140852) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29525073345) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30462862419) (Tr.node (17179869184,
    29635000010) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30013488763) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552817956) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41778980782)`. -/
def tailBranch61722 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41778980782) tailBranch61721 tailBranch58137

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61723 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61722 tailBranch59930

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61724 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch60827 tailBranch61723

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61725 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61276 tailBranch61724

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61726 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61501 tailBranch61725

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61727 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61614 tailBranch61726

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33524457603)`. -/
def tailBranch61735 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33524457603) (Tr.node (17179869184, 31060500888) (Tr.node (17179869184,
    30141813401) (Tr.node (17179869184, 29595360195) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29800575160) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29525066288) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30459831599) (Tr.node (17179869184,
    29634567507) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30013184696) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552809019) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41778865018)`. -/
def tailBranch61736 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41778865018) tailBranch61735 tailBranch58151

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61737 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61736 tailBranch59944

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61738 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch60841 tailBranch61737

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61739 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61290 tailBranch61738

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61740 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61515 tailBranch61739

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61741 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61628 tailBranch61740

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33524453171)`. -/
def tailBranch61749 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33524453171) (Tr.node (17179869184, 31059803242) (Tr.node (17179869184,
    30141811044) (Tr.node (17179869184, 29595189799) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29800079104) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29525059233) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30456281281) (Tr.node (17179869184,
    29634084405) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30012946727) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552794634) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41749513580)`. -/
def tailBranch61750 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41749513580) tailBranch61749 tailBranch58165

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61751 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61750 tailBranch59958

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61752 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch60855 tailBranch61751

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61753 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61304 tailBranch61752

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61754 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61529 tailBranch61753

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(68719476736, 188312024189)`. -/
def tailBranch61755 : Tr (ℕ × ℕ) :=
  Tr.node (68719476736, 188312024189) tailBranch61642 tailBranch61754

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33524448750)`. -/
def tailBranch61763 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33524448750) (Tr.node (17179869184, 31059106370) (Tr.node (17179869184,
    30141808687) (Tr.node (17179869184, 29595019447) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29799583217) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29525052179) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30452733477) (Tr.node (17179869184,
    29633601444) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30012708856) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552780253) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41720383665)`. -/
def tailBranch61764 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41720383665) tailBranch61763 tailBranch58179

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61765 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61764 tailBranch59972

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61766 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch60869 tailBranch61765

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61767 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61318 tailBranch61766

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61768 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61543 tailBranch61767

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(68719476736, 98112967458)`. -/
def tailBranch61769 : Tr (ℕ × ℕ) :=
  Tr.node (68719476736, 98112967458) tailBranch61656 tailBranch61768

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61770 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61769 tailBranch61713

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33523588741)`. -/
def tailBranch61777 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33523588741) (Tr.node (17179869184, 31057860139) (Tr.node (17179869184,
    30141806333) (Tr.node (17179869184, 29594873354) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29799152308) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29525041033) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30449188182) (Tr.node (17179869184,
    29633169287) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30012405220) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552771320) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41720213760)`. -/
def tailBranch61778 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41720213760) tailBranch61777 tailBranch58193

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61779 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61778 tailBranch59986

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61780 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch60883 tailBranch61779

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61781 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61332 tailBranch61780

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61782 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61557 tailBranch61781

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(68719476736, 95165047638)`. -/
def tailBranch61783 : Tr (ℕ × ℕ) :=
  Tr.node (68719476736, 95165047638) tailBranch61670 tailBranch61782

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(274877906944, 444918075802)`. -/
def tailBranch61784 : Tr (ℕ × ℕ) :=
  Tr.node (274877906944, 444918075802) tailBranch61783 tailBranch61727

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33523584673)`. -/
def tailBranch61791 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33523584673) (Tr.node (17179869184, 31057164290) (Tr.node (17179869184,
    30141803979) (Tr.node (17179869184, 29594749646) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29798721544) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29525029889) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30446164872) (Tr.node (17179869184,
    29632785085) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30012027869) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552766544) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41699975431)`. -/
def tailBranch61792 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41699975431) tailBranch61791 tailBranch58207

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61793 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61792 tailBranch60000

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61794 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch60897 tailBranch61793

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61795 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61346 tailBranch61794

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61796 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61571 tailBranch61795

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 110572313052)`. -/
def tailBranch61797 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 110572313052) tailBranch61684 tailBranch61796

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(137438953472, 152299416690)`. -/
def tailBranch61798 : Tr (ℕ × ℕ) :=
  Tr.node (137438953472, 152299416690) tailBranch61797 tailBranch61741

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(549755813888, 1483286220167)`. -/
def tailBranch61799 : Tr (ℕ × ℕ) :=
  Tr.node (549755813888, 1483286220167) tailBranch61798 tailBranch61770

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33522482480)`. -/
def tailBranch61805 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33522482480) (Tr.node (17179869184, 31056858892) (Tr.node (17179869184,
    30141802242) (Tr.node (17179869184, 29594625969) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29798351119) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29525022838) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30442624968) (Tr.node (17179869184,
    29632445993) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30011650671) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552764633) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41679886464)`. -/
def tailBranch61806 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41679886464) tailBranch61805 tailBranch58221

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61807 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61806 tailBranch60014

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61808 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch60911 tailBranch61807

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61809 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61360 tailBranch61808

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 110219816452)`. -/
def tailBranch61810 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 110219816452) tailBranch61585 tailBranch61809

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61811 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61810 tailBranch61698

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61812 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61755 tailBranch61811

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61813 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61784 tailBranch61812

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61814 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61799 tailBranch61813

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33521383094)`. -/
def tailBranch61819 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33521383094) (Tr.node (17179869184, 31056553832) (Tr.node (17179869184,
    30141800506) (Tr.node (17179869184, 29594502323) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29797980818) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29525015788) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30439087563) (Tr.node (17179869184,
    29632107000) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30011273629) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552762722) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33517279116)`. -/
def tailBranch61833 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33517279116) (Tr.node (17179869184, 31055861322) (Tr.node (17179869184,
    30141783162) (Tr.node (17179869184, 29594399172) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29797550535) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29525004653) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30434994455) (Tr.node (17179869184,
    29631768104) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30010815074) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552760811) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33508290021)`. -/
def tailBranch61847 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33508290021) (Tr.node (17179869184, 31055556593) (Tr.node (17179869184,
    30141781424) (Tr.node (17179869184, 29594296048) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29797055813) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524997605) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30430305992) (Tr.node (17179869184,
    29631384386) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30010438308) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552756041) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33492563925)`. -/
def tailBranch61861 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33492563925) (Tr.node (17179869184, 31055482342) (Tr.node (17179869184,
    30141779099) (Tr.node (17179869184, 29594211544) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29796492207) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524993714) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30426218245) (Tr.node (17179869184,
    29631045673) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30010135247) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552751273) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33476877491)`. -/
def tailBranch61875 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33476877491) (Tr.node (17179869184, 31055408174) (Tr.node (17179869184,
    30141776775) (Tr.node (17179869184, 29594127061) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29795928791) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524989823) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30422133375) (Tr.node (17179869184,
    29630707058) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30009832310) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552746505) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33467927060)`. -/
def tailBranch61889 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33467927060) (Tr.node (17179869184, 31055334086) (Tr.node (17179869184,
    30141757743) (Tr.node (17179869184, 29594059331) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29795292103) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524982781) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30418051379) (Tr.node (17179869184,
    29630410595) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30009456070) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552737599) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33452338459)`. -/
def tailBranch61903 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33452338459) (Tr.node (17179869184, 31055031708) (Tr.node (17179869184,
    30141755418) (Tr.node (17179869184, 29593974896) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29794729044) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524971662) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30413972253) (Tr.node (17179869184,
    29630153461) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30009153353) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552732833) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33443418484)`. -/
def tailBranch61917 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33443418484) (Tr.node (17179869184, 31054957617) (Tr.node (17179869184,
    30141753093) (Tr.node (17179869184, 29593907196) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29794235046) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524955541) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30410449608) (Tr.node (17179869184,
    29629932838) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30008777451) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552723932) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33434520781)`. -/
def tailBranch61931 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33434520781) (Tr.node (17179869184, 31054883608) (Tr.node (17179869184,
    30141750769) (Tr.node (17179869184, 29593839513) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29793741214) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524939423) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30406929435) (Tr.node (17179869184,
    29629712279) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30008401704) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552715034) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33430401233)`. -/
def tailBranch61945 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33430401233) (Tr.node (17179869184, 31054582889) (Tr.node (17179869184,
    30141749064) (Tr.node (17179869184, 29593786704) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29793247549) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524928309) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30403411732) (Tr.node (17179869184,
    29629455388) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30008099300) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552710269) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33429232313)`. -/
def tailBranch61959 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33429232313) (Tr.node (17179869184, 31053903738) (Tr.node (17179869184,
    30141731983) (Tr.node (17179869184, 29593746921) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29792818300) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524912199) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30400407609) (Tr.node (17179869184,
    29629198572) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30007797020) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552701375) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33425142671)`. -/
def tailBranch61973 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33425142671) (Tr.node (17179869184, 31053603345) (Tr.node (17179869184,
    30141683581) (Tr.node (17179869184, 29593707148) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29792324990) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524901088) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30397875926) (Tr.node (17179869184,
    29628941829) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30007421796) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552696612) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33421063140)`. -/
def tailBranch61987 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33421063140) (Tr.node (17179869184, 31053303281) (Tr.node (17179869184,
    30141635204) (Tr.node (17179869184, 29593667385) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29791831847) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524889980) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30395346015) (Tr.node (17179869184,
    29628685161) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30007046724) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552691850) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33416993669)`. -/
def tailBranch62001 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33416993669) (Tr.node (17179869184, 31052627338) (Tr.node (17179869184,
    30141539662) (Tr.node (17179869184, 29593614640) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29791402990) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524878874) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30393246985) (Tr.node (17179869184,
    29628464878) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30006744757) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552689937) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33415821275)`. -/
def tailBranch62015 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33415821275) (Tr.node (17179869184, 31051952131) (Tr.node (17179869184,
    30141381134) (Tr.node (17179869184, 29593547091) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29791033894) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524871837) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30390720925) (Tr.node (17179869184,
    29628278184) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30006370022) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552689596) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33411780977)`. -/
def tailBranch62029 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33411780977) (Tr.node (17179869184, 31051652392) (Tr.node (17179869184,
    30141143846) (Tr.node (17179869184, 29593494369) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29790605347) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524867943) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30388196630) (Tr.node (17179869184,
    29628091543) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30006068273) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552687684) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33407750569)`. -/
def tailBranch62043 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33407750569) (Tr.node (17179869184, 31051352979) (Tr.node (17179869184,
    30140906680) (Tr.node (17179869184, 29593441660) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29790176944) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524864050) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30385674096) (Tr.node (17179869184,
    29627904955) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30005766647) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552685773) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33406576970)`. -/
def tailBranch62057 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33406576970) (Tr.node (17179869184, 31050680944) (Tr.node (17179869184,
    30140575131) (Tr.node (17179869184, 29593388964) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29789684743) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524857019) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30383580070) (Tr.node (17179869184,
    29627718421) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30005465144) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552681020) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33406550215)`. -/
def tailBranch62071 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33406550215) (Tr.node (17179869184, 31049488970) (Tr.node (17179869184,
    30140338164) (Tr.node (17179869184, 29593349243) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29789192708) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524853127) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30381874177) (Tr.node (17179869184,
    29627498495) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30005228577) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552672155) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33405387139)`. -/
def tailBranch62085 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33405387139) (Tr.node (17179869184, 31047630696) (Tr.node (17179869184,
    30140179861) (Tr.node (17179869184, 29593296577) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29788632541) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524851453) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30380516212) (Tr.node (17179869184,
    29627278632) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30004927347) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552657908) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33404226882)`. -/
def tailBranch62099 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33404226882) (Tr.node (17179869184, 31045774432) (Tr.node (17179869184,
    30140021639) (Tr.node (17179869184, 29593243925) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29788072563) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524849779) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30379159191) (Tr.node (17179869184,
    29627058832) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30004626239) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552643664) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33400289430)`. -/
def tailBranch62113 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33400289430) (Tr.node (17179869184, 31043920174) (Tr.node (17179869184,
    30139926151) (Tr.node (17179869184, 29593204227) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29787580979) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524849399) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30377457368) (Tr.node (17179869184,
    29626872485) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30004389911) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552629424) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33396361476)`. -/
def tailBranch62127 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33396361476) (Tr.node (17179869184, 31041257871) (Tr.node (17179869184,
    30139830712) (Tr.node (17179869184, 29593175653) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29787153296) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524849020) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30375372311) (Tr.node (17179869184,
    29626652821) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30004210483) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552620563) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33388058916)`. -/
def tailBranch62141 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33388058916) (Tr.node (17179869184, 31038598438) (Tr.node (17179869184,
    30139782166) (Tr.node (17179869184, 29593135978) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29786725756) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524849017) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30373672598) (Tr.node (17179869184,
    29626397124) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30004080093) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552615811) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33379776290)`. -/
def tailBranch62155 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33379776290) (Tr.node (17179869184, 31035941870) (Tr.node (17179869184,
    30139733645) (Tr.node (17179869184, 29593096313) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29786298360) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524849013) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30371974066) (Tr.node (17179869184,
    29626141500) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30003949757) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552611059) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33365563958)`. -/
def tailBranch62169 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33365563958) (Tr.node (17179869184, 31034093219) (Tr.node (17179869184,
    30139685149) (Tr.node (17179869184, 29593043743) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29785930301) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524849009) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30369893907) (Tr.node (17179869184,
    29625847152) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30003770590) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552602206) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33357308624)`. -/
def tailBranch62183 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33357308624) (Tr.node (17179869184, 31031443303) (Tr.node (17179869184,
    30139589989) (Tr.node (17179869184, 29593004095) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29785617109) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524848463) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30368197478) (Tr.node (17179869184,
    29625591664) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30003591495) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552587990) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33353385190)`. -/
def tailBranch62197 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33353385190) (Tr.node (17179869184, 31028796232) (Tr.node (17179869184,
    30139541523) (Tr.node (17179869184, 29592951555) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29785304023) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524848459) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30366845237) (Tr.node (17179869184,
    29625372265) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30003355914) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552579140) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33349471087)`. -/
def tailBranch62211 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33349471087) (Tr.node (17179869184, 31026152000) (Tr.node (17179869184,
    30139493081) (Tr.node (17179869184, 29592899029) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29784991042) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524848455) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30365493933) (Tr.node (17179869184,
    29625152929) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30003120427) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552570292) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33348275632)`. -/
def tailBranch62225 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33348275632) (Tr.node (17179869184, 31022569011) (Tr.node (17179869184,
    30139398123) (Tr.node (17179869184, 29592846515) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29784728405) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524848078) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30364143563) (Tr.node (17179869184,
    29624897681) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30002941508) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552556087) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33344388300)`. -/
def tailBranch62239 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33344388300) (Tr.node (17179869184, 31017907401) (Tr.node (17179869184,
    30139349711) (Tr.node (17179869184, 29592806898) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29784511670) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524848074) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30363097187) (Tr.node (17179869184,
    29624603824) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30002811361) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552541886) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33340510147)`. -/
def tailBranch62253 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33340510147) (Tr.node (17179869184, 31014330992) (Tr.node (17179869184,
    30139254877) (Tr.node (17179869184, 29592754414) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29784336407) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524848070) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30362315753) (Tr.node (17179869184,
    29624348712) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30002722211) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552521072) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33336641130)`. -/
def tailBranch62267 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33336641130) (Tr.node (17179869184, 31010758401) (Tr.node (17179869184,
    30139160091) (Tr.node (17179869184, 29592701943) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29784161202) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524848066) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30361534858) (Tr.node (17179869184,
    29624093673) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30002633097) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552500263) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33332781206)`. -/
def tailBranch62281 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33332781206) (Tr.node (17179869184, 31008123646) (Tr.node (17179869184,
    30139003561) (Tr.node (17179869184, 29592662349) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29783944715) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524847689) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30360754502) (Tr.node (17179869184,
    29623800090) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30002503144) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552471589) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33331581828)`. -/
def tailBranch62295 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33331581828) (Tr.node (17179869184, 31006282673) (Tr.node (17179869184,
    30138847110) (Tr.node (17179869184, 29592609908) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29783769614) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524847686) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30359974684) (Tr.node (17179869184,
    29623465278) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30002414087) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552450788) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33327747910)`. -/
def tailBranch62309 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33327747910) (Tr.node (17179869184, 31003654443) (Tr.node (17179869184,
    30138613678) (Tr.node (17179869184, 29592542825) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29783631490) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524847142) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30359420019) (Tr.node (17179869184,
    29623171852) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30002325067) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552422128) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33323922939)`. -/
def tailBranch62323 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33323922939) (Tr.node (17179869184, 31001029008) (Tr.node (17179869184,
    30138380364) (Tr.node (17179869184, 29592475759) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29783493413) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524846599) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30358865737) (Tr.node (17179869184,
    29622878510) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30002236082) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552393475) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33322723151)`. -/
def tailBranch62337 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33322723151) (Tr.node (17179869184, 30999192376) (Tr.node (17179869184,
    30138224082) (Tr.node (17179869184, 29592392268) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29783355382) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524844606) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30358497872) (Tr.node (17179869184,
    29622585251) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30002106393) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552364829) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33322666058)`. -/
def tailBranch62351 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33322666058) (Tr.node (17179869184, 30998002771) (Tr.node (17179869184,
    30137991048) (Tr.node (17179869184, 29592308797) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29783249885) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524840253) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30357944493) (Tr.node (17179869184,
    29622330585) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30002017465) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552327080) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33322289677)`. -/
def tailBranch62365 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33322289677) (Tr.node (17179869184, 30996170789) (Tr.node (17179869184,
    30137666084) (Tr.node (17179869184, 29592207123) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29783172539) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524832632) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30357577019) (Tr.node (17179869184,
    29622037505) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001961608) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552289340) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33321914165)`. -/
def tailBranch62379 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33321914165) (Tr.node (17179869184, 30994340747) (Tr.node (17179869184,
    30137341284) (Tr.node (17179869184, 29592105474) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29783095219) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524825013) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30357209797) (Tr.node (17179869184,
    29621744509) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001905773) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552251608) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33319787380)`. -/
def tailBranch62393 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33319787380) (Tr.node (17179869184, 30992512641) (Tr.node (17179869184,
    30136909534) (Tr.node (17179869184, 29591983848) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29783041659) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524817395) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30356657837) (Tr.node (17179869184,
    29621410451) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001875317) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552222981) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33314497303)`. -/
def tailBranch62407 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33314497303) (Tr.node (17179869184, 30991326247) (Tr.node (17179869184,
    30136585013) (Tr.node (17179869184, 29591862252) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29782964399) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524813044) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30356106255) (Tr.node (17179869184,
    29621032663) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001819539) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552202200) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33304651422)`. -/
def tailBranch62421 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33304651422) (Tr.node (17179869184, 30990642460) (Tr.node (17179869184,
    30136260658) (Tr.node (17179869184, 29591718910) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29782910869) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524808694) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30355739560) (Tr.node (17179869184,
    29620698782) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001789100) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552188009) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33294828098)`. -/
def tailBranch62435 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33294828098) (Tr.node (17179869184, 30989959394) (Tr.node (17179869184,
    30135936467) (Tr.node (17179869184, 29591575604) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29782857356) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524804345) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30355373117) (Tr.node (17179869184,
    29620364997) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001758672) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552173821) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33289556689)`. -/
def tailBranch62449 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33289556689) (Tr.node (17179869184, 30988777947) (Tr.node (17179869184,
    30135703961) (Tr.node (17179869184, 29591408789) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29782803861) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524802351) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30354822945) (Tr.node (17179869184,
    29620031307) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001702985) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552164966) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33279790070)`. -/
def tailBranch62463 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33279790070) (Tr.node (17179869184, 30987597742) (Tr.node (17179869184,
    30135380149) (Tr.node (17179869184, 29591265548) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29782769718) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524800357) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30354456890) (Tr.node (17179869184,
    29619697712) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001614491) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552160191) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33264182941)`. -/
def tailBranch62477 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33264182941) (Tr.node (17179869184, 30985786349) (Tr.node (17179869184,
    30135056500) (Tr.node (17179869184, 29591122343) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29782716266) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524798364) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30354237396) (Tr.node (17179869184,
    29619405221) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001558837) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552158245) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33248611244)`. -/
def tailBranch62491 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33248611244) (Tr.node (17179869184, 30983976858) (Tr.node (17179869184,
    30134733015) (Tr.node (17179869184, 29590979174) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29782662831) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524796372) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30354018052) (Tr.node (17179869184,
    29619112813) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001503205) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552156299) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33233074816)`. -/
def tailBranch62505 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33233074816) (Tr.node (17179869184, 30982799184) (Tr.node (17179869184,
    30134303473) (Tr.node (17179869184, 29590836041) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29782585812) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524794379) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30353652971) (Tr.node (17179869184,
    29618779527) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001472796) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552155933) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33210438793)`. -/
def tailBranch62519 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33210438793) (Tr.node (17179869184, 30981622743) (Tr.node (17179869184,
    30133980265) (Tr.node (17179869184, 29590714645) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29782480927) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524792388) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30353105501) (Tr.node (17179869184,
    29618487274) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001460038) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552155899) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33179412200)`. -/
def tailBranch62533 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33179412200) (Tr.node (17179869184, 30979820390) (Tr.node (17179869184,
    30133748211) (Tr.node (17179869184, 29590571588) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29782403950) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524788048) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30352558404) (Tr.node (17179869184,
    29618233339) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001457379) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552155533) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33148455408)`. -/
def tailBranch62547 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33148455408) (Tr.node (17179869184, 30978019920) (Tr.node (17179869184,
    30133516274) (Tr.node (17179869184, 29590428567) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29782326999) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524783709) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30352011679) (Tr.node (17179869184,
    29617979476) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001454721) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552155167) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33125937026)`. -/
def tailBranch62561 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33125937026) (Tr.node (17179869184, 30976845997) (Tr.node (17179869184,
    30133193654) (Tr.node (17179869184, 29590262130) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29782273618) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524781717) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30351246686) (Tr.node (17179869184,
    29617761200) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001452064) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552155133) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33110488313)`. -/
def tailBranch62575 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33110488313) (Tr.node (17179869184, 30975050005) (Tr.node (17179869184,
    30132765539) (Tr.node (17179869184, 29590119174) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29782220255) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524779726) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30350482212) (Tr.node (17179869184,
    29617507492) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001439343) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552154768) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33100758570)`. -/
def tailBranch62589 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33100758570) (Tr.node (17179869184, 30972501897) (Tr.node (17179869184,
    30132217157) (Tr.node (17179869184, 29589997904) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29782186140) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524775391) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30349936330) (Tr.node (17179869184,
    29617253857) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001436685) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552152829) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33091050522)`. -/
def tailBranch62603 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33091050522) (Tr.node (17179869184, 30969956441) (Tr.node (17179869184,
    30131669052) (Tr.node (17179869184, 29589876663) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29782152037) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524771056) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30349390819) (Tr.node (17179869184,
    29617000293) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001434029) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552150890) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33075732997)`. -/
def tailBranch62617 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33075732997) (Tr.node (17179869184, 30967413633) (Tr.node (17179869184,
    30130986095) (Tr.node (17179869184, 29589775305) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29782098741) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524769066) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30348628223) (Tr.node (17179869184,
    29616708699) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001433937) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552148952) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33060449472)`. -/
def tailBranch62631 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33060449472) (Tr.node (17179869184, 30965622966) (Tr.node (17179869184,
    30130438478) (Tr.node (17179869184, 29589692043) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29782064654) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524767075) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30348083317) (Tr.node (17179869184,
    29616455269) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001428937) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552148586) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33050783892)`. -/
def tailBranch62645 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33050783892) (Tr.node (17179869184, 30963834157) (Tr.node (17179869184,
    30130011155) (Tr.node (17179869184, 29589590741) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29782011401) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524762745) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30347538780) (Tr.node (17179869184,
    29616163853) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001423939) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552146650) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33041139671)`. -/
def tailBranch62659 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33041139671) (Tr.node (17179869184, 30962047202) (Tr.node (17179869184,
    30129584048) (Tr.node (17179869184, 29589489463) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29781958165) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524758415) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30346994612) (Tr.node (17179869184,
    29615872519) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001418944) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552144714) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33035797925)`. -/
def tailBranch62673 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33035797925) (Tr.node (17179869184, 30959517453) (Tr.node (17179869184,
    30129157155) (Tr.node (17179869184, 29589406255) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29781924101) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524750848) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30346234557) (Tr.node (17179869184,
    29615581267) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001401610) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552139971) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33033486242)`. -/
def tailBranch62687 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33033486242) (Tr.node (17179869184, 30956118072) (Tr.node (17179869184,
    30128835356) (Tr.node (17179869184, 29589305032) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29781870908) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524746519) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30345222996) (Tr.node (17179869184,
    29615328093) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001384283) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552135230) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33028175929)`. -/
def tailBranch62701 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33028175929) (Tr.node (17179869184, 30953592718) (Tr.node (17179869184,
    30128408948) (Tr.node (17179869184, 29589221860) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29781817732) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524744529) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30344463811) (Tr.node (17179869184,
    29615110311) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001379286) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552126451) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33022877248)`. -/
def tailBranch62715 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33022877248) (Tr.node (17179869184, 30951069972) (Tr.node (17179869184,
    30127982754) (Tr.node (17179869184, 29589138709) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29781764574) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524742539) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30343705138) (Tr.node (17179869184,
    29614892590) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001374291) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552117674) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33013391592)`. -/
def tailBranch62729 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33013391592) (Tr.node (17179869184, 30949288737) (Tr.node (17179869184,
    30127661341) (Tr.node (17179869184, 29589055579) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29781730539) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524741990) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30343162139) (Tr.node (17179869184,
    29614707561) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001374195) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552112935) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33008108202)`. -/
def tailBranch62743 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33008108202) (Tr.node (17179869184, 30948119170) (Tr.node (17179869184,
    30127235631) (Tr.node (17179869184, 29588954470) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29781677423) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524740002) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30342404646) (Tr.node (17179869184,
    29614552550) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001371594) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552108196) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33002836309)`. -/
def tailBranch62757 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33002836309) (Tr.node (17179869184, 30947432225) (Tr.node (17179869184,
    30126691119) (Tr.node (17179869184, 29588871377) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29781601014) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524738013) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30341862246) (Tr.node (17179869184,
    29614424888) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001371498) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552106259) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32997575865)`. -/
def tailBranch62771 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32997575865) (Tr.node (17179869184, 30946745985) (Tr.node (17179869184,
    30126146880) (Tr.node (17179869184, 29588788303) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29781524632) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524736026) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30341320212) (Tr.node (17179869184,
    29614297261) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001371403) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552104322) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32988203348)`. -/
def tailBranch62785 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32988203348) (Tr.node (17179869184, 30945581141) (Tr.node (17179869184,
    30125721697) (Tr.node (17179869184, 29588721463) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29781420772) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524735476) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30340778542) (Tr.node (17179869184,
    29614194303) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001366435) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552102386) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32982958025)`. -/
def tailBranch62799 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32982958025) (Tr.node (17179869184, 30943813175) (Tr.node (17179869184,
    30125296727) (Tr.node (17179869184, 29588654640) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29781344431) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524734927) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30340023557) (Tr.node (17179869184,
    29614066756) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001366339) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552097654) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32973636069)`. -/
def tailBranch62813 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32973636069) (Tr.node (17179869184, 30942047022) (Tr.node (17179869184,
    30124975939) (Tr.node (17179869184, 29588571637) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29781240650) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524734921) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30339482484) (Tr.node (17179869184,
    29613963850) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001366243) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552095718) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32964334182)`. -/
def tailBranch62827 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32964334182) (Tr.node (17179869184, 30940282677) (Tr.node (17179869184,
    30124655312) (Tr.node (17179869184, 29588488654) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29781136903) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524734916) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30338941774) (Tr.node (17179869184,
    29613860974) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001366147) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552093783) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32949840297)`. -/
def tailBranch62841 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32949840297) (Tr.node (17179869184, 30939120941) (Tr.node (17179869184,
    30124424072) (Tr.node (17179869184, 29588387758) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29781033190) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524734367) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30338578984) (Tr.node (17179869184,
    29613758126) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001361198) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552089055) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32940568365)`. -/
def tailBranch62855 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32940568365) (Tr.node (17179869184, 30938435519) (Tr.node (17179869184,
    30124103813) (Tr.node (17179869184, 29588286886) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29780897898) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524732385) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30338358564) (Tr.node (17179869184,
    29613677241) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001361101) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552087120) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32926148803)`. -/
def tailBranch62869 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32926148803) (Tr.node (17179869184, 30937276704) (Tr.node (17179869184,
    30123872763) (Tr.node (17179869184, 29588166372) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29780794244) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524730402) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30338245105) (Tr.node (17179869184,
    29613615675) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001356159) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552085186) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32911760019)`. -/
def tailBranch62883 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32911760019) (Tr.node (17179869184, 30936119070) (Tr.node (17179869184,
    30123641829) (Tr.node (17179869184, 29588045887) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29780690624) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524728420) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30338131722) (Tr.node (17179869184,
    29613554125) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001351219) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552083251) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32902527804)`. -/
def tailBranch62897 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32902527804) (Tr.node (17179869184, 30934962616) (Tr.node (17179869184,
    30123322145) (Tr.node (17179869184, 29587904035) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29780614401) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524724116) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30338089950) (Tr.node (17179869184,
    29613509245) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001334141) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552078530) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32888212262)`. -/
def tailBranch62911 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32888212262) (Tr.node (17179869184, 30933213076) (Tr.node (17179869184,
    30123091400) (Tr.node (17179869184, 29587783605) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29780561363) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524722134) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30338048207) (Tr.node (17179869184,
    29613447735) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001297647) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552069802) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32879009580)`. -/
def tailBranch62925 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32879009580) (Tr.node (17179869184, 30932058432) (Tr.node (17179869184,
    30122860770) (Tr.node (17179869184, 29587682835) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29780527306) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524721585) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30338042982) (Tr.node (17179869184,
    29613366994) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001234477) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552055845) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32869826376)`. -/
def tailBranch62939 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32869826376) (Tr.node (17179869184, 30930904961) (Tr.node (17179869184,
    30122630255) (Tr.node (17179869184, 29587582090) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29780493261) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524721036) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30338037761) (Tr.node (17179869184,
    29613286275) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001171332) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552041892) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32864600940)`. -/
def tailBranch62953 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32864600940) (Tr.node (17179869184, 30929162073) (Tr.node (17179869184,
    30122399855) (Tr.node (17179869184, 29587461759) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29780459226) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524719056) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30337996173) (Tr.node (17179869184,
    29613183738) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001134863) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552033167) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32855465888)`. -/
def tailBranch62967 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32855465888) (Tr.node (17179869184, 30928010403) (Tr.node (17179869184,
    30122081156) (Tr.node (17179869184, 29587361058) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29780406279) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524717077) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30337990946) (Tr.node (17179869184,
    29613081230) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001117781) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552019221) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32846350048)`. -/
def tailBranch62981 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32846350048) (Tr.node (17179869184, 30927327082) (Tr.node (17179869184,
    30121850944) (Tr.node (17179869184, 29587260383) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29780372261) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524712782) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30337987445) (Tr.node (17179869184,
    29613000568) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001100706) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552010498) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32837253338)`. -/
def tailBranch62995 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32837253338) (Tr.node (17179869184, 30926644452) (Tr.node (17179869184,
    30121620847) (Tr.node (17179869184, 29587159732) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29780338255) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524708488) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30337983948) (Tr.node (17179869184,
    29612919929) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001083638) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552001778) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32828175679)`. -/
def tailBranch63009 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32828175679) (Tr.node (17179869184, 30925497339) (Tr.node (17179869184,
    30121464742) (Tr.node (17179869184, 29587076940) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29780285374) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524704194) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30337978756) (Tr.node (17179869184,
    29612839312) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001066576) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29551997058) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32822976804)`. -/
def tailBranch63023 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32822976804) (Tr.node (17179869184, 30924351384) (Tr.node (17179869184,
    30121368268) (Tr.node (17179869184, 29586976343) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29780232510) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524702215) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30337937520) (Tr.node (17179869184,
    29612758718) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001061605) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29551995119) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32813946156)`. -/
def tailBranch63037 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32813946156) (Tr.node (17179869184, 30923670003) (Tr.node (17179869184,
    30121317107) (Tr.node (17179869184, 29586893587) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29780198526) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524697924) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30337896311) (Tr.node (17179869184,
    29612656380) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001056636) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29551993180) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32804934303)`. -/
def tailBranch63051 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32804934303) (Tr.node (17179869184, 30922989309) (Tr.node (17179869184,
    30121265972) (Tr.node (17179869184, 29586810852) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29780164553) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524693634) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30337855129) (Tr.node (17179869184,
    29612554071) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001051669) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29551991242) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32799754090)`. -/
def tailBranch63065 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32799754090) (Tr.node (17179869184, 30921847866) (Tr.node (17179869184,
    30121245847) (Tr.node (17179869184, 29586710338) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29780111755) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524691655) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30337849914) (Tr.node (17179869184,
    29612473534) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001046704) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29551990866) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32797342132)`. -/
def tailBranch63079 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32797342132) (Tr.node (17179869184, 30921168136) (Tr.node (17179869184,
    30121194781) (Tr.node (17179869184, 29586590329) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29780058975) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524687367) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30337846512) (Tr.node (17179869184,
    29612371289) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001029700) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29551990839) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32792190115)`. -/
def tailBranch63093 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32792190115) (Tr.node (17179869184, 30920029508) (Tr.node (17179869184,
    30121098675) (Tr.node (17179869184, 29586470349) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29780025025) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524685389) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30337841316) (Tr.node (17179869184,
    29612269073) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001024736) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29551989947) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32787048732)`. -/
def tailBranch63107 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32787048732) (Tr.node (17179869184, 30918892023) (Tr.node (17179869184,
    30121002617) (Tr.node (17179869184, 29586350399) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779991086) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524683411) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30337836124) (Tr.node (17179869184,
    29612166885) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001019773) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29551989055) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32784642515)`. -/
def tailBranch63121 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32784642515) (Tr.node (17179869184, 30918213536) (Tr.node (17179869184,
    30120847523) (Tr.node (17179869184, 29586249970) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779971822) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524682860) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30337795254) (Tr.node (17179869184,
    29612086421) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001002803) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29551988163) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32782241245)`. -/
def tailBranch63135 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32782241245) (Tr.node (17179869184, 30917078845) (Tr.node (17179869184,
    30120751535) (Tr.node (17179869184, 29586167324) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779963100) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524682309) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30337790056) (Tr.node (17179869184,
    29612025078) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000997841) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29551988135) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32777144720)`. -/
def tailBranch63149 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32777144720) (Tr.node (17179869184, 30915945290) (Tr.node (17179869184,
    30120655593) (Tr.node (17179869184, 29586066949) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779960794) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524682303) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30337786715) (Tr.node (17179869184,
    29611980257) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000992881) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29551987762) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32772058629)`. -/
def tailBranch63163 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32772058629) (Tr.node (17179869184, 30914812869) (Tr.node (17179869184,
    30120559699) (Tr.node (17179869184, 29585966600) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779958489) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524682297) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30337783376) (Tr.node (17179869184,
    29611935448) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000987923) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29551987388) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32769663118)`. -/
def tailBranch63177 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32769663118) (Tr.node (17179869184, 30914135901) (Tr.node (17179869184,
    30120463852) (Tr.node (17179869184, 29585846822) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779949781) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524681956) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30337778214) (Tr.node (17179869184,
    29611874166) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000970997) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29551985461) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32767272492)`. -/
def tailBranch63191 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32767272492) (Tr.node (17179869184, 30913797305) (Tr.node (17179869184,
    30120309272) (Tr.node (17179869184, 29585746517) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779941076) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524680401) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30337737686) (Tr.node (17179869184,
    29611829379) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000954078) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29551985088) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32762230327)`. -/
def tailBranch63205 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32762230327) (Tr.node (17179869184, 30913122080) (Tr.node (17179869184,
    30120213494) (Tr.node (17179869184, 29585646237) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779932374) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524680060) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30337732518) (Tr.node (17179869184,
    29611768136) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000949119) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29551983162) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32757198399)`. -/
def tailBranch63219 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32757198399) (Tr.node (17179869184, 30912447528) (Tr.node (17179869184,
    30120117763) (Tr.node (17179869184, 29585545981) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779923675) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524679719) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30337727353) (Tr.node (17179869184,
    29611706911) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000944162) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29551981237) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32754813550)`. -/
def tailBranch63233 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32754813550) (Tr.node (17179869184, 30912109387) (Tr.node (17179869184,
    30120066750) (Tr.node (17179869184, 29585445750) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779921368) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524679713) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30337686974) (Tr.node (17179869184,
    29611662153) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000939207) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29551980864) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32749808279)`. -/
def tailBranch63247 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32749808279) (Tr.node (17179869184, 30911436565) (Tr.node (17179869184,
    30119971140) (Tr.node (17179869184, 29585363232) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779912677) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524679372) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30337578168) (Tr.node (17179869184,
    29611600967) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000939090) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29551980490) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32744813111)`. -/
def tailBranch63261 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32744813111) (Tr.node (17179869184, 30910316054) (Tr.node (17179869184,
    30119817101) (Tr.node (17179869184, 29585263055) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779893526) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524679031) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30337469435) (Tr.node (17179869184,
    29611556229) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000936724) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29551978567) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32739828003)`. -/
def tailBranch63275 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32739828003) (Tr.node (17179869184, 30909196653) (Tr.node (17179869184,
    30119663138) (Tr.node (17179869184, 29585162902) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779874381) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524678691) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30337360772) (Tr.node (17179869184,
    29611511504) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000934360) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29551976645) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32737449453)`. -/
def tailBranch63289 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32737449453) (Tr.node (17179869184, 30908525056) (Tr.node (17179869184,
    30119437033) (Tr.node (17179869184, 29585043398) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779865693) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524677140) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30337252182) (Tr.node (17179869184,
    29611450379) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000934243) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29551976271) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32732490496)`. -/
def tailBranch63303 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32732490496) (Tr.node (17179869184, 30908186943) (Tr.node (17179869184,
    30119211040) (Tr.node (17179869184, 29584902846) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779846565) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524673507) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30337042517) (Tr.node (17179869184,
    29611405675) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000931883) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29551976244) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32724029700)`. -/
def tailBranch63317 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32724029700) (Tr.node (17179869184, 30907517058) (Tr.node (17179869184,
    30119057240) (Tr.node (17179869184, 29584783396) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779812939) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524671957) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30336934013) (Tr.node (17179869184,
    29611374821) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000929524) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29551975364) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32715585808)`. -/
def tailBranch63331 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32715585808) (Tr.node (17179869184, 30906847835) (Tr.node (17179869184,
    30118903515) (Tr.node (17179869184, 29584663975) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779779324) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524670408) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30336825581) (Tr.node (17179869184,
    29611343975) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000927165) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29551974485) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32710644406)`. -/
def tailBranch63345 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32710644406) (Tr.node (17179869184, 30906510179) (Tr.node (17179869184,
    30118808031) (Tr.node (17179869184, 29584523537) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779727176) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524670067) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30336717219) (Tr.node (17179869184,
    29611313137) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000915537) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29551974458) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32708264387)`. -/
def tailBranch63359 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32708264387) (Tr.node (17179869184, 30906172856) (Tr.node (17179869184,
    30118654489) (Tr.node (17179869184, 29584383133) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779693577) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524668518) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30336676774) (Tr.node (17179869184,
    29611268496) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000903914) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29551974431) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32703348586)`. -/
def tailBranch63373 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32703348586) (Tr.node (17179869184, 30906054084) (Tr.node (17179869184,
    30118559074) (Tr.node (17179869184, 29584263790) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779674460) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524664891) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30336568609) (Tr.node (17179869184,
    29611223867) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000876026) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29551974404) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32698442530)`. -/
def tailBranch63387 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32698442530) (Tr.node (17179869184, 30905935429) (Tr.node (17179869184,
    30118463705) (Tr.node (17179869184, 29584144476) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779655349) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524661264) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30336460515) (Tr.node (17179869184,
    29611179250) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000848148) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29551974378) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32696068409)`. -/
def tailBranch63401 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32696068409) (Tr.node (17179869184, 30905816890) (Tr.node (17179869184,
    30118310452) (Tr.node (17179869184, 29584004186) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779646651) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524659716) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30336252346) (Tr.node (17179869184,
    29611134646) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000797040) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29551973500) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32691187588)`. -/
def tailBranch63415 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32691187588) (Tr.node (17179869184, 30905481696) (Tr.node (17179869184,
    30118085729) (Tr.node (17179869184, 29583841234) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779644317) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524656091) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30336044312) (Tr.node (17179869184,
    29611073729) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000769177) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29551970578) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32686316385)`. -/
def tailBranch63429 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32686316385) (Tr.node (17179869184, 30905363231) (Tr.node (17179869184,
    30117861116) (Tr.node (17179869184, 29583653936) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779635627) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524649522) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30335936321) (Tr.node (17179869184,
    29610993975) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000718119) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29551969701) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32681454761)`. -/
def tailBranch63443 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32681454761) (Tr.node (17179869184, 30905244883) (Tr.node (17179869184,
    30117636612) (Tr.node (17179869184, 29583466683) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779626940) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524642953) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30335828400) (Tr.node (17179869184,
    29610914243) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000667081) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29551968824) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32673236257)`. -/
def tailBranch63457 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32673236257) (Tr.node (17179869184, 30905232772) (Tr.node (17179869184,
    30117327263) (Tr.node (17179869184, 29583253417) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779618256) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524639330) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30335787871) (Tr.node (17179869184,
    29610853367) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000585930) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29551968797) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32668387953)`. -/
def tailBranch63471 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32668387953) (Tr.node (17179869184, 30905217529) (Tr.node (17179869184,
    30116919601) (Tr.node (17179869184, 29583012459) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779599207) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524637781) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30335782352) (Tr.node (17179869184,
    29610792509) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000534921) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29551968770) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch63485 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32666017655) (Tr.node (17179869184, 30335741910) (Tr.node
    (17179869184, 29610747950) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30000507074) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551967894) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30905090426) (Tr.node (17179869184, 29779590526) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524637438) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30116400198) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29582771559) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch63499 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32663651982) (Tr.node (17179869184, 30335701493) (Tr.node
    (17179869184, 29610703404) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30000479238) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551967018) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30904963446) (Tr.node (17179869184, 29779581848) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524637095) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30115881048) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29582530719) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch63513 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32661290916) (Tr.node (17179869184, 30335594194) (Tr.node
    (17179869184, 29610672607) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30000467585) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551964105) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30904836590) (Tr.node (17179869184, 29779579509) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524636752) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30115236893) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29582317641) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch63527 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32660515291) (Tr.node (17179869184, 30335388143) (Tr.node
    (17179869184, 29610653024) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30000465174) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551963229) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30904709858) (Tr.node (17179869184, 29779570839) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524636747) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30114593052) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29582076925) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch63541 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32660463599) (Tr.node (17179869184, 30335182226) (Tr.node
    (17179869184, 29610622247) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30000465080) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551963202) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30904694465) (Tr.node (17179869184, 29779562172) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524636404) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30113811014) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29581806901) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch63555 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32660412007) (Tr.node (17179869184, 30334976442) (Tr.node
    (17179869184, 29610591480) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30000464986) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551963175) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30904679087) (Tr.node (17179869184, 29779553508) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524636062) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30113029358) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29581536943) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch63569 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32660234107) (Tr.node (17179869184, 30334640521) (Tr.node
    (17179869184, 29610547016) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30000464892) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551962300) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30904663725) (Tr.node (17179869184, 29779551168) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524635719) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30112386329) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29581296389) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch63583 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32660183280) (Tr.node (17179869184, 30334434930) (Tr.node
    (17179869184, 29610516262) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30000460215) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551962273) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30904537963) (Tr.node (17179869184, 29779548829) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524635714) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30111868293) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29581026570) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch63597 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32660007112) (Tr.node (17179869184, 30334327727) (Tr.node
    (17179869184, 29610485517) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30000444079) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551961908) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30904195896) (Tr.node (17179869184, 29779540179) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524635372) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30111461651) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29580786126) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch63611 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32659831283) (Tr.node (17179869184, 30334220593) (Tr.node
    (17179869184, 29610454780) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30000427949) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551961543) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30903854160) (Tr.node (17179869184, 29779531532) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524635030) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30111055207) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29580545741) .nil .nil) .nil)))

end TernaryGoldbach.MinorArcs.G2TailNum
