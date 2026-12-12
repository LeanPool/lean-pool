/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Trie005
public import LeanPool.TernaryGoldbach.MinorArcs.T2Kernel

/-! # Shared branches of the rounded tail weights -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.G2TailNum

open TernaryGoldbach.MinorArcs.T2K (Tr)

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46498 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch44833 tailBranch46497

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46510 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34126876329) (Tr.node (17179869184, 31085472433) (Tr.node
    (17179869184, 30146070707) (Tr.node (17179869184, 29602892130) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29848288036) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30584985804) (Tr.node (17179869184, 29668016951) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30033749470) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 32389449628) (Tr.node (17179869184, 30331801223) (Tr.node (17179869184,
    29609953651) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29993799867) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30863054312) (Tr.node (17179869184, 29777025451)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30097179986) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46511 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch44846 tailBranch46510

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46523 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34125524077) (Tr.node (17179869184, 31083908093) (Tr.node
    (17179869184, 30146049256) (Tr.node (17179869184, 29602823365) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29847546965) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30584659877) (Tr.node (17179869184, 29667715701) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30033695949) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 32374091743) (Tr.node (17179869184, 30331631785) (Tr.node (17179869184,
    29609933920) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29993576394) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30861534255) (Tr.node (17179869184, 29776978582)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30097126131) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46524 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch44859 tailBranch46523

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46536 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34125468526) (Tr.node (17179869184, 31083049979) (Tr.node
    (17179869184, 30146046732) (Tr.node (17179869184, 29602770095) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29846889101) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30584488376) (Tr.node (17179869184, 29667455607) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30033642450) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 32354005313) (Tr.node (17179869184, 30331546997) (Tr.node (17179869184,
    29609903220) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29993295792) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30860015607) (Tr.node (17179869184, 29776948718)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30097029304) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46537 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch44872 tailBranch46536

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46549 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34122827026) (Tr.node (17179869184, 31082686683) (Tr.node
    (17179869184, 30146044628) (Tr.node (17179869184, 29602701370) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29846231466) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30584422023) (Tr.node (17179869184, 29667154548) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30033615334) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 32333954277) (Tr.node (17179869184, 30331517794) (Tr.node (17179869184,
    29609883498) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29992951614) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30858982221) (Tr.node (17179869184, 29776901885)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30096877051) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46550 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch44885 tailBranch46549

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46562 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34120193979) (Tr.node (17179869184, 31082323828) (Tr.node
    (17179869184, 30146042525) (Tr.node (17179869184, 29602632662) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29845574060) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30584355719) (Tr.node (17179869184, 29666853578) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30033588230) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 32313938511) (Tr.node (17179869184, 30331488609) (Tr.node (17179869184,
    29609863781) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29992607568) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30857949792) (Tr.node (17179869184, 29776855066)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30096724870) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46563 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch44898 tailBranch46562

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46575 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34111213540) (Tr.node (17179869184, 31081961413) (Tr.node
    (17179869184, 30146040423) (Tr.node (17179869184, 29602563972) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29844916883) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30584184795) (Tr.node (17179869184, 29666508699) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30033578606) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 32298665227) (Tr.node (17179869184, 30331459443) (Tr.node (17179869184,
    29609852613) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29992327241) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30857308183) (Tr.node (17179869184, 29776825222)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30096504910) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46576 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch44911 tailBranch46575

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46588 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34108583058) (Tr.node (17179869184, 31081882810) (Tr.node
    (17179869184, 30146038322) (Tr.node (17179869184, 29602510746) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29844177219) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30584118531) (Tr.node (17179869184, 29666116954) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30033577606) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 32278728426) (Tr.node (17179869184, 30331456856) (Tr.node (17179869184,
    29609832910) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29991983484) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30856964410) (Tr.node (17179869184, 29776808539)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30096285055) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46589 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch44924 tailBranch46588

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46601 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34105960913) (Tr.node (17179869184, 31081881169) (Tr.node
    (17179869184, 30146035825) (Tr.node (17179869184, 29602471009) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29843437813) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30583947958) (Tr.node (17179869184, 29665675386) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30033576396) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 32263500940) (Tr.node (17179869184, 30331427752) (Tr.node (17179869184,
    29609802269) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29991639857) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30856620954) (Tr.node (17179869184, 29776778718)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30096065304) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46602 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch44937 tailBranch46601

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46614 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34103347053) (Tr.node (17179869184, 31081879530) (Tr.node
    (17179869184, 30146033330) (Tr.node (17179869184, 29602431282) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29842698664) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30583777513) (Tr.node (17179869184, 29665233949) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30033575186) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 32248300052) (Tr.node (17179869184, 30331398666) (Tr.node (17179869184,
    29609771636) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29991296362) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30856277815) (Tr.node (17179869184, 29776748907)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30095845657) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46615 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch44950 tailBranch46614

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46627 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34094556443) (Tr.node (17179869184, 31081749929) (Tr.node
    (17179869184, 30146012138) (Tr.node (17179869184, 29602403065) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29841872338) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30583607195) (Tr.node (17179869184, 29664842522) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30033574190) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 32228484883) (Tr.node (17179869184, 30331314555) (Tr.node (17179869184,
    29609741012) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29991016394) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30855639516) (Tr.node (17179869184, 29776702194)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30095693720) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46628 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch44963 tailBranch46627

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46640 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34076027069) (Tr.node (17179869184, 31081289229) (Tr.node
    (17179869184, 30145990957) (Tr.node (17179869184, 29602384389) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29841133673) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30583540949) (Tr.node (17179869184, 29664401360) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30033573195) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 32213329380) (Tr.node (17179869184, 30331146993) (Tr.node (17179869184,
    29609721322) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29990673186) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30854615982) (Tr.node (17179869184, 29776634811)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30095597004) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46641 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch44976 tailBranch46640

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46653 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34067266596) (Tr.node (17179869184, 31081159664) (Tr.node
    (17179869184, 30145988455) (Tr.node (17179869184, 29602373289) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29840307953) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30583370980) (Tr.node (17179869184, 29664010149) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30033572201) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 32198200211) (Tr.node (17179869184, 30330867663) (Tr.node (17179869184,
    29609710157) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29990260361) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30853117635) (Tr.node (17179869184, 29776543002)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30095543057) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 56167791775)`. -/
def tailBranch46654 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 56167791775) tailBranch44989 tailBranch46653

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46666 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34058533458) (Tr.node (17179869184, 31081030254) (Tr.node
    (17179869184, 30145985955) (Tr.node (17179869184, 29602362192) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29839482519) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30583201137) (Tr.node (17179869184, 29663619053) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30033571207) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 32183097286) (Tr.node (17179869184, 30330588507) (Tr.node (17179869184,
    29609698995) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29989847692) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30851620665) (Tr.node (17179869184, 29776451222)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30095489135) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 55937245030)`. -/
def tailBranch46667 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 55937245030) tailBranch45002 tailBranch46666

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46679 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34055892693) (Tr.node (17179869184, 31080901000) (Tr.node
    (17179869184, 30145964838) (Tr.node (17179869184, 29602343535) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29838744564) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30582880091) (Tr.node (17179869184, 29663228073) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30033570007) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 32171990666) (Tr.node (17179869184, 30330169553) (Tr.node (17179869184,
    29609693951) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29989435181) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30850125069) (Tr.node (17179869184, 29776383890)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30095465537) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 55062831137)`. -/
def tailBranch46680 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 55062831137) tailBranch45015 tailBranch46679

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46692 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34047237914) (Tr.node (17179869184, 31080444055) (Tr.node
    (17179869184, 30145906985) (Tr.node (17179869184, 29602324883) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29837919735) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30582360442) (Tr.node (17179869184, 29662787477) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30033559857) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 32160903245) (Tr.node (17179869184, 30329750861) (Tr.node (17179869184,
    29609688908) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29989092420) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30848067728) (Tr.node (17179869184, 29776337214)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30095459898) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54832648480)`. -/
def tailBranch46693 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54832648480) tailBranch45028 tailBranch46692

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46705 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34044600244) (Tr.node (17179869184, 31080314837) (Tr.node
    (17179869184, 30145849164) (Tr.node (17179869184, 29602296728) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29837095191) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30581594997) (Tr.node (17179869184, 29662396712) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30033558656) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 32145893210) (Tr.node (17179869184, 30329472071) (Tr.node (17179869184,
    29609687581) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29988680251) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30845360541) (Tr.node (17179869184, 29776269932)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30095454261) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54831211280)`. -/
def tailBranch46706 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54831211280) tailBranch45041 tailBranch46705

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46718 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34041970703) (Tr.node (17179869184, 31080185775) (Tr.node
    (17179869184, 30145791373) (Tr.node (17179869184, 29602268580) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29836270933) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30580830120) (Tr.node (17179869184, 29662006063) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30033557456) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 32130909033) (Tr.node (17179869184, 30329193454) (Tr.node (17179869184,
    29609686255) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29988268238) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30842655831) (Tr.node (17179869184, 29776202671)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30095448627) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54829795061)`. -/
def tailBranch46719 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54829795061) tailBranch45054 tailBranch46718

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46731 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34039349240) (Tr.node (17179869184, 31080056866) (Tr.node
    (17179869184, 30145770257) (Tr.node (17179869184, 29602249937) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29835533913) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30579772920) (Tr.node (17179869184, 29661565886) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30033556473) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 32111441859) (Tr.node (17179869184, 30328775736) (Tr.node (17179869184,
    29609686251) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29987780541) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30839215049) (Tr.node (17179869184, 29776135432)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30095425107) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54621143406)`. -/
def tailBranch46732 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54621143406) tailBranch45067 tailBranch46731

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46744 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34039245923) (Tr.node (17179869184, 31080054893) (Tr.node
    (17179869184, 30145749153) (Tr.node (17179869184, 29602238846) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29834879197) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30578716502) (Tr.node (17179869184, 29661073257) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30033555276) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 32096501904) (Tr.node (17179869184, 30328191071) (Tr.node (17179869184,
    29609686248) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29987368815) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30836514648) (Tr.node (17179869184, 29776043877)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30095419473) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54619290608)`. -/
def tailBranch46745 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54619290608) tailBranch45080 tailBranch46744

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46757 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34038308297) (Tr.node (17179869184, 31079926560) (Tr.node
    (17179869184, 30145728059) (Tr.node (17179869184, 29602220215) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29834142717) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30577321613) (Tr.node (17179869184, 29660633323) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30033554079) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 32077109655) (Tr.node (17179869184, 30327411721) (Tr.node (17179869184,
    29609684924) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29986881518) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30833080861) (Tr.node (17179869184, 29775924281)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30095395987) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54490319955)`. -/
def tailBranch46758 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54490319955) tailBranch45093 tailBranch46757

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46770 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34037373526) (Tr.node (17179869184, 31079798379) (Tr.node
    (17179869184, 30145706977) (Tr.node (17179869184, 29602201589) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29833406491) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30575927756) (Tr.node (17179869184, 29660193519) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30033552883) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 32057750584) (Tr.node (17179869184, 30326632854) (Tr.node (17179869184,
    29609683600) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29986394407) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30829650206) (Tr.node (17179869184, 29775804723)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30095372513) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54363128265)`. -/
def tailBranch46771 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54363128265) tailBranch45106 tailBranch46770

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46783 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34032342995) (Tr.node (17179869184, 31079670351) (Tr.node
    (17179869184, 30145649439) (Tr.node (17179869184, 29602173490) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29832670521) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30574873213) (Tr.node (17179869184, 29659701356) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30033551907) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 32038424577) (Tr.node (17179869184, 30325631950) (Tr.node (17179869184,
    29609678578) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29985983094) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30825401281) (Tr.node (17179869184, 29775713239)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30095366875) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53815961573)`. -/
def tailBranch46784 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53815961573) tailBranch45119 tailBranch46783

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46796 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34020014428) (Tr.node (17179869184, 31079668288) (Tr.node
    (17179869184, 30145628365) (Tr.node (17179869184, 29602133985) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29831934805) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30573481681) (Tr.node (17179869184, 29659209338) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30033542493) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 32014119823) (Tr.node (17179869184, 30324853922) (Tr.node (17179869184,
    29609667480) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29985641123) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30821156224) (Tr.node (17179869184, 29775621784)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30095343434) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53688516837)`. -/
def tailBranch46797 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53688516837) tailBranch45132 tailBranch46796

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46809 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34014997076) (Tr.node (17179869184, 31079597417) (Tr.node
    (17179869184, 30145625808) (Tr.node (17179869184, 29602094489) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29831199343) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30571707111) (Tr.node (17179869184, 29658662083) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30033516005) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 31994851574) (Tr.node (17179869184, 30324076376) (Tr.node (17179869184,
    29609647937) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29985362051) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30817733517) (Tr.node (17179869184, 29775502358)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30095290047) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53562760162)`. -/
def tailBranch46810 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53562760162) tailBranch45145 tailBranch46809

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46822 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34009994814) (Tr.node (17179869184, 31079526630) (Tr.node
    (17179869184, 30145623252) (Tr.node (17179869184, 29602055004) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29830464136) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30569933848) (Tr.node (17179869184, 29658114989) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30033489529) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 31975616067) (Tr.node (17179869184, 30323299312) (Tr.node (17179869184,
    29609628399) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29985083085) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30814313920) (Tr.node (17179869184, 29775382971)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30095236686) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53438647411)`. -/
def tailBranch46823 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53438647411) tailBranch45158 tailBranch46822

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46835 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34005007551) (Tr.node (17179869184, 31079455926) (Tr.node
    (17179869184, 30145621328) (Tr.node (17179869184, 29602002194) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29829810840) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30567732354) (Tr.node (17179869184, 29657623373) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30033437389) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 31951452875) (Tr.node (17179869184, 30322301328) (Tr.node (17179869184,
    29609617306) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29984804225) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30811625680) (Tr.node (17179869184, 29775231929)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30095183350) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53438612564)`. -/
def tailBranch46836 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53438612564) tailBranch45171 tailBranch46835

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46848 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33992905298) (Tr.node (17179869184, 31079385306) (Tr.node
    (17179869184, 30145618780) (Tr.node (17179869184, 29601934134) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29829234566) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30565961404) (Tr.node (17179869184, 29657184238) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30033351004) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 31932274605) (Tr.node (17179869184, 30321055145) (Tr.node (17179869184,
    29609612282) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29984462847) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30808212986) (Tr.node (17179869184, 29775080935)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30095088046) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53320795053)`. -/
def tailBranch46849 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53320795053) tailBranch45184 tailBranch46848

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46861 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33970655140) (Tr.node (17179869184, 31079314770) (Tr.node
    (17179869184, 30145616862) (Tr.node (17179869184, 29601848903) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29828581748) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30564191756) (Tr.node (17179869184, 29656794597) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30033221815) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 31908201944) (Tr.node (17179869184, 30319533588) (Tr.node (17179869184,
    29609607260) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29984184176) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30803991057) (Tr.node (17179869184, 29774894614)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094938737) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 52853490187)`. -/
def tailBranch46862 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 52853490187) tailBranch45197 tailBranch46861

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46874 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33948471104) (Tr.node (17179869184, 31079244316) (Tr.node
    (17179869184, 30145614945) (Tr.node (17179869184, 29601763693) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29827929155) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30562423409) (Tr.node (17179869184, 29656405069) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30033092679) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 31884169911) (Tr.node (17179869184, 30318012972) (Tr.node (17179869184,
    29609602239) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29983905610) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30799772950) (Tr.node (17179869184, 29774708353)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094789498) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 52391990500)`. -/
def tailBranch46875 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 52391990500) tailBranch45210 tailBranch46874

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46887 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33936425413) (Tr.node (17179869184, 31078915306) (Tr.node
    (17179869184, 30145595935) (Tr.node (17179869184, 29601695678) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29827195361) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30561037183) (Tr.node (17179869184, 29655966351) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30032963598) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 31865072966) (Tr.node (17179869184, 30316493296) (Tr.node (17179869184,
    29609600909) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29983564670) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30794662946) (Tr.node (17179869184, 29774483107)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094694284) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 51936153529)`. -/
def tailBranch46888 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 51936153529) tailBranch45223 tailBranch46887

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46900 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33924415307) (Tr.node (17179869184, 31078586684) (Tr.node
    (17179869184, 30145594015) (Tr.node (17179869184, 29601610516) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29826461821) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30559986162) (Tr.node (17179869184, 29655475550) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30032877310) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 31846008144) (Tr.node (17179869184, 30315249707) (Tr.node (17179869184,
    29609600905) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29983155113) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30788577417) (Tr.node (17179869184, 29774296952)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094545213) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 51815659838)`. -/
def tailBranch46901 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 51815659838) tailBranch45236 tailBranch46900

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46913 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33902495230) (Tr.node (17179869184, 31077812014) (Tr.node
    (17179869184, 30145592097) (Tr.node (17179869184, 29601506293) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29825809849) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30558602232) (Tr.node (17179869184, 29654984893) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30032748356) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 31831283967) (Tr.node (17179869184, 30313732086) (Tr.node (17179869184,
    29609599864) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29982670712) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30782497383) (Tr.node (17179869184, 29774071862)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094450065) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 51375901540)`. -/
def tailBranch46914 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 51375901540) tailBranch45249 tailBranch46913

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46926 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33880639530) (Tr.node (17179869184, 31077038254) (Tr.node
    (17179869184, 30145590180) (Tr.node (17179869184, 29601402097) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29825158102) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30557219315) (Tr.node (17179869184, 29654494379) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30032619457) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 31816584474) (Tr.node (17179869184, 30312215402) (Tr.node (17179869184,
    29609598823) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29982186494) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30776422834) (Tr.node (17179869184, 29773846843)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094354962) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50941347603)`. -/
def tailBranch46927 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50941347603) tailBranch45262 tailBranch46926

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46939 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33846078427) (Tr.node (17179869184, 31076709962) (Tr.node
    (17179869184, 30145571251) (Tr.node (17179869184, 29601297927) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29824583013) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30555458918) (Tr.node (17179869184, 29654056131) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30032439442) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 31797630679) (Tr.node (17179869184, 30310398190) (Tr.node (17179869184,
    29609594390) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29981702458) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30769293482) (Tr.node (17179869184, 29773660841)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094259904) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50819982877)`. -/
def tailBranch46940 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50819982877) tailBranch45275 tailBranch46939

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46952 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33811618233) (Tr.node (17179869184, 31076638665) (Tr.node
    (17179869184, 30145517762) (Tr.node (17179869184, 29601172806) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29824079742) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30553276197) (Tr.node (17179869184, 29653667176) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30032199848) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 31782973620) (Tr.node (17179869184, 30308883198) (Tr.node (17179869184,
    29609593350) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29981218606) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30763228957) (Tr.node (17179869184, 29773435978)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094206608) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50817983282)`. -/
def tailBranch46953 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50817983282) tailBranch45288 tailBranch46952

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46965 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33777258359) (Tr.node (17179869184, 31076567450) (Tr.node
    (17179869184, 30145412220) (Tr.node (17179869184, 29601068684) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29823505075) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30551518082) (Tr.node (17179869184, 29653229199) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30032019961) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 31772050188) (Tr.node (17179869184, 30307642637) (Tr.node (17179869184,
    29609593345) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29980809714) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30758141499) (Tr.node (17179869184, 29773211185)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094183053) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50754478517)`. -/
def tailBranch46966 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50754478517) tailBranch45301 tailBranch46965

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46978 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33742998224) (Tr.node (17179869184, 31076496319) (Tr.node
    (17179869184, 30145306734) (Tr.node (17179869184, 29600964589) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29822930606) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30549761251) (Tr.node (17179869184, 29652791350) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30031840148) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 31761144947) (Tr.node (17179869184, 30306402839) (Tr.node (17179869184,
    29609593341) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29980400977) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30753058615) (Tr.node (17179869184, 29772986464)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094159509) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50691691336)`. -/
def tailBranch46979 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50691691336) tailBranch45314 tailBranch46978

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46991 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33721329082) (Tr.node (17179869184, 31076494916) (Tr.node
    (17179869184, 30145201303) (Tr.node (17179869184, 29600839575) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29822280116) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30548005703) (Tr.node (17179869184, 29652402709) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30031600908) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 31753405657) (Tr.node (17179869184, 30305163805) (Tr.node (17179869184,
    29609592022) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29979917731) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30747012248) (Tr.node (17179869184, 29772719280)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094153705) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50690294537)`. -/
def tailBranch46992 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50690294537) tailBranch45327 tailBranch46991

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47004 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33687306763) (Tr.node (17179869184, 31076424139) (Tr.node
    (17179869184, 30145147859) (Tr.node (17179869184, 29600735527) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29821706017) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30546627289) (Tr.node (17179869184, 29651965131) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30031361768) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 31748282981) (Tr.node (17179869184, 30303653067) (Tr.node (17179869184,
    29609587043) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29979434668) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30741937654) (Tr.node (17179869184, 29772405991)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094130194) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50688913173)`. -/
def tailBranch47005 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50688913173) tailBranch45340 tailBranch47004

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47017 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33665730679) (Tr.node (17179869184, 31076422765) (Tr.node
    (17179869184, 30145128881) (Tr.node (17179869184, 29600610582) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29821132116) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30544874592) (Tr.node (17179869184, 29651475747) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30031182135) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 31743168793) (Tr.node (17179869184, 30301844097) (Tr.node (17179869184,
    29609582064) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29978870988) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30737748243) (Tr.node (17179869184, 29772138961)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094124390) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50631215612)`. -/
def tailBranch47018 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50631215612) tailBranch45353 tailBranch47017

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47030 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33644216506) (Tr.node (17179869184, 31076421392) (Tr.node
    (17179869184, 30145109913) (Tr.node (17179869184, 29600485668) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29820558412) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30543123171) (Tr.node (17179869184, 29650986506) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30031002576) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 31738063066) (Tr.node (17179869184, 30300036239) (Tr.node (17179869184,
    29609577087) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29978307520) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30733562585) (Tr.node (17179869184, 29771872016)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094118589) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50574141820)`. -/
def tailBranch47031 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50574141820) tailBranch45366 tailBranch47030

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47043 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33632228599) (Tr.node (17179869184, 31076306525) (Tr.node
    (17179869184, 30145056600) (Tr.node (17179869184, 29600360786) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29819908897) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30541747255) (Tr.node (17179869184, 29650442626) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30030763788) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 31732965770) (Tr.node (17179869184, 30298229489) (Tr.node (17179869184,
    29609566114) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29977657351) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30728503263) (Tr.node (17179869184, 29771647586)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094118588) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50318197363)`. -/
def tailBranch47044 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50318197363) tailBranch45379 tailBranch47043

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47056 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33620274894) (Tr.node (17179869184, 31076305129) (Tr.node
    (17179869184, 30144951642) (Tr.node (17179869184, 29600213131) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29819335562) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30540701143) (Tr.node (17179869184, 29649953655) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30030457403) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 31729921989) (Tr.node (17179869184, 30296098890) (Tr.node (17179869184,
    29609546809) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29976914352) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30722489317) (Tr.node (17179869184, 29771380824)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094118587) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 49729520818)`. -/
def tailBranch47057 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 49729520818) tailBranch45392 tailBranch47056

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47069 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33608355197) (Tr.node (17179869184, 31076190764) (Tr.node
    (17179869184, 30144777795) (Tr.node (17179869184, 29600088307) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29818833608) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30539655792) (Tr.node (17179869184, 29649516642) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30030075072) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 31728401067) (Tr.node (17179869184, 30294294165) (Tr.node (17179869184,
    29609535840) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29976171634) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30717438214) (Tr.node (17179869184, 29771156522)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094112542) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 48682784597)`. -/
def tailBranch47070 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 48682784597) tailBranch45405 tailBranch47069

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47082 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33596469314) (Tr.node (17179869184, 31076076530) (Tr.node
    (17179869184, 30144604040) (Tr.node (17179869184, 29599963515) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29818331828) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30538611201) (Tr.node (17179869184, 29649079758) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30029692901) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 31726882645) (Tr.node (17179869184, 30292490545) (Tr.node (17179869184,
    29609524873) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29975429194) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30712391619) (Tr.node (17179869184, 29770932291)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094106500) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 47646895579)`. -/
def tailBranch47083 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 47646895579) tailBranch45418 tailBranch47082

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 38177924936)`. -/
def tailBranch47084 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 38177924936) tailBranch47083 tailBranch46251

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47095 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33591210641) (Tr.node (17179869184, 31076075088) (Tr.node
    (17179869184, 30144344304) (Tr.node (17179869184, 29599859617) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29817896596) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30537567368) (Tr.node (17179869184, 29648643000) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30029310889) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 31726358774) (Tr.node (17179869184, 30290985061) (Tr.node (17179869184,
    29609513910) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29974779903) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30708220907) (Tr.node (17179869184, 29770746796)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094106499) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 47068293000)`. -/
def tailBranch47096 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 47068293000) tailBranch45431 tailBranch47095

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 37264160492)`. -/
def tailBranch47097 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 37264160492) tailBranch47096 tailBranch46264

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47108 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33589898982) (Tr.node (17179869184, 31076006797) (Tr.node
    (17179869184, 30144084705) (Tr.node (17179869184, 29599734894) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29817395183) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30536806652) (Tr.node (17179869184, 29648255200) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30029004924) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 31726311684) (Tr.node (17179869184, 30289183838) (Tr.node (17179869184,
    29609494634) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29974217455) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30704841319) (Tr.node (17179869184, 29770596344)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094100468) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 46495564660)`. -/
def tailBranch47109 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 46495564660) tailBranch45444 tailBranch47108

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 37256474546)`. -/
def tailBranch47110 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 37256474546) tailBranch47109 tailBranch46277

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47121 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33584684609) (Tr.node (17179869184, 31075938584) (Tr.node
    (17179869184, 30143911144) (Tr.node (17179869184, 29599587456) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29816822957) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30535764553) (Tr.node (17179869184, 29647818712) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30028699086) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 31725790721) (Tr.node (17179869184, 30287060783) (Tr.node (17179869184,
    29609483675) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29973735560) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30700678768) (Tr.node (17179869184, 29770477252)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094100467) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45928592482)`. -/
def tailBranch47122 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45928592482) tailBranch45457 tailBranch47121

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 36721125082)`. -/
def tailBranch47123 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 36721125082) tailBranch47122 tailBranch46290

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47134 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33579484863) (Tr.node (17179869184, 31075870450) (Tr.node
    (17179869184, 30143737674) (Tr.node (17179869184, 29599440056) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29816250927) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30534723209) (Tr.node (17179869184, 29647382351) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30028393375) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 31725270609) (Tr.node (17179869184, 30284939026) (Tr.node (17179869184,
    29609472718) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29973253847) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30696519919) (Tr.node (17179869184, 29770358198)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094100466) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45367261911)`. -/
def tailBranch47135 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45367261911) tailBranch45470 tailBranch47134

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 36200444588)`. -/
def tailBranch47136 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 36200444588) tailBranch47135 tailBranch46303

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47147 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33578169645) (Tr.node (17179869184, 31075558401) (Tr.node
    (17179869184, 30143632850) (Tr.node (17179869184, 29599315417) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29815603515) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30533963769) (Tr.node (17179869184, 29646946118) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30028012098) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 31725223034) (Tr.node (17179869184, 30282469874) (Tr.node (17179869184,
    29609453463) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29972692096) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30692364764) (Tr.node (17179869184, 29770207909)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094094749) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45108774239)`. -/
def tailBranch47148 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45108774239) tailBranch45483 tailBranch47147

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 36198758414)`. -/
def tailBranch47149 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 36198758414) tailBranch47148 tailBranch46316

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47160 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33573013236) (Tr.node (17179869184, 31074826490) (Tr.node
    (17179869184, 30143579427) (Tr.node (17179869184, 29599190809) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29815031852) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30532924150) (Tr.node (17179869184, 29646510012) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30027546990) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 31724705792) (Tr.node (17179869184, 30280002230) (Tr.node (17179869184,
    29609423592) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29972130556) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30688995197) (Tr.node (17179869184, 29770057668)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094089034) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45034626924)`. -/
def tailBranch47161 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45034626924) tailBranch45496 tailBranch47160

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 35732226025)`. -/
def tailBranch47162 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 35732226025) tailBranch47161 tailBranch46329

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47173 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33571698165) (Tr.node (17179869184, 31073499982) (Tr.node
    (17179869184, 30143560218) (Tr.node (17179869184, 29599043533) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29814384910) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30531560952) (Tr.node (17179869184, 29646022463) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30027165996) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 31724658016) (Tr.node (17179869184, 30277883946) (Tr.node (17179869184,
    29609404344) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29971649327) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30685628619) (Tr.node (17179869184, 29769907474)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094083322) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45032967219)`. -/
def tailBranch47174 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45032967219) tailBranch45509 tailBranch47173

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 67708721175)`. -/
def tailBranch47175 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 67708721175) tailBranch47174 tailBranch46342

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47186 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33570386742) (Tr.node (17179869184, 31072174994) (Tr.node
    (17179869184, 30143541018) (Tr.node (17179869184, 29598896294) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29813738189) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30530198738) (Tr.node (17179869184, 29645535056) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30026785161) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 31724610319) (Tr.node (17179869184, 30275766953) (Tr.node (17179869184,
    29609385102) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29971168279) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30682265024) (Tr.node (17179869184, 29769757328)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094077612) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45031323397)`. -/
def tailBranch47187 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45031323397) tailBranch45522 tailBranch47186

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 64045733940)`. -/
def tailBranch47188 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 64045733940) tailBranch47187 tailBranch46355

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47199 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33569078946) (Tr.node (17179869184, 31070851523) (Tr.node
    (17179869184, 30143538884) (Tr.node (17179869184, 29598724519) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29813167063) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30528470277) (Tr.node (17179869184, 29645099302) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30026320705) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 31724532263) (Tr.node (17179869184, 30273971907) (Tr.node (17179869184,
    29609355261) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29970761240) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30678126765) (Tr.node (17179869184, 29769607228)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094077612) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44997704789)`. -/
def tailBranch47200 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44997704789) tailBranch45535 tailBranch47199

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 63090765716)`. -/
def tailBranch47201 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 63090765716) tailBranch47200 tailBranch46368

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47212 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33564021128) (Tr.node (17179869184, 31070121223) (Tr.node
    (17179869184, 30143519718) (Tr.node (17179869184, 29598577349) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29812520811) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30526743062) (Tr.node (17179869184, 29644712281) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30025764416) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 31723930770) (Tr.node (17179869184, 30272471924) (Tr.node (17179869184,
    29609325429) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29970421984) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30673135217) (Tr.node (17179869184, 29769488353)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094071663) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44996256144)`. -/
def tailBranch47213 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44996256144) tailBranch45548 tailBranch47212

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 63083626260)`. -/
def tailBranch47214 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 63083626260) tailBranch47213 tailBranch46381

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47225 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33558977224) (Tr.node (17179869184, 31069391757) (Tr.node
    (17179869184, 30143500563) (Tr.node (17179869184, 29598405668) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29811950051) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30524607275) (Tr.node (17179869184, 29644371078) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30025108102) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 31722317537) (Tr.node (17179869184, 30271240218) (Tr.node (17179869184,
    29609282696) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29970144297) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30667212179) (Tr.node (17179869184, 29769369514)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094071663) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44964004112)`. -/
def tailBranch47226 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44964004112) tailBranch45561 tailBranch47225

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 62495028173)`. -/
def tailBranch47227 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 62495028173) tailBranch47226 tailBranch46394

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47238 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33553947157) (Tr.node (17179869184, 31068663123) (Tr.node
    (17179869184, 30143481417) (Tr.node (17179869184, 29598234030) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29811379486) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30522473026) (Tr.node (17179869184, 29644029974) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30024452060) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 31720706904) (Tr.node (17179869184, 30270009261) (Tr.node (17179869184,
    29609239975) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29969866714) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30661294371) (Tr.node (17179869184, 29769250713)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094071662) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44932049338)`. -/
def tailBranch47239 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44932049338) tailBranch45574 tailBranch47238

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 61919658134)`. -/
def tailBranch47240 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 61919658134) tailBranch47239 tailBranch46407

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47251 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33542837956) (Tr.node (17179869184, 31068350151) (Tr.node
    (17179869184, 30143428348) (Tr.node (17179869184, 29598086960) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29810809116) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30519888217) (Tr.node (17179869184, 29643643318) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30023896383) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 31719098863) (Tr.node (17179869184, 30268512353) (Tr.node (17179869184,
    29609210160) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29969527887) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30656314456) (Tr.node (17179869184, 29769159449)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094065992) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44780367088)`. -/
def tailBranch47252 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44780367088) tailBranch45587 tailBranch47251

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 61356934621)`. -/
def tailBranch47253 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 61356934621) tailBranch47252 tailBranch46420

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47264 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33537821986) (Tr.node (17179869184, 31067623746) (Tr.node
    (17179869184, 30143324489) (Tr.node (17179869184, 29597939926) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29810309409) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30517756728) (Tr.node (17179869184, 29643256774) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30023240928) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 31718497546) (Tr.node (17179869184, 30267282737) (Tr.node (17179869184,
    29609190931) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29969121769) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30651338930) (Tr.node (17179869184, 29769092083)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094065992) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44424736831)`. -/
def tailBranch47265 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44424736831) tailBranch45600 tailBranch47264

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 61356199286)`. -/
def tailBranch47266 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 61356199286) tailBranch47265 tailBranch46433

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47277 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33536494485) (Tr.node (17179869184, 31066313905) (Tr.node
    (17179869184, 30143271454) (Tr.node (17179869184, 29597792931) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29809739453) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30515175975) (Tr.node (17179869184, 29642821882) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30022685672) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 31718416670) (Tr.node (17179869184, 30266053867) (Tr.node (17179869184,
    29609179972) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29968783172) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30647217520) (Tr.node (17179869184, 29769000884)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094060333) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44274327414)`. -/
def tailBranch47278 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44274327414) tailBranch45613 tailBranch47277

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 60840684598)`. -/
def tailBranch47279 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 60840684598) tailBranch47278 tailBranch46446

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47290 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33535170587) (Tr.node (17179869184, 31065005551) (Tr.node
    (17179869184, 30143218446) (Tr.node (17179869184, 29597645972) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29809169693) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30512597074) (Tr.node (17179869184, 29642387116) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30022130645) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 31718335924) (Tr.node (17179869184, 30264825743) (Tr.node (17179869184,
    29609169017) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29968444701) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30643099737) (Tr.node (17179869184, 29768909714)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094054676) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44125254987)`. -/
def tailBranch47291 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44125254987) tailBranch45626 tailBranch47290

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 60335799840)`. -/
def tailBranch47292 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 60335799840) tailBranch47291 tailBranch46459

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47303 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33533850271) (Tr.node (17179869184, 31064280489) (Tr.node
    (17179869184, 30143114813) (Tr.node (17179869184, 29597521639) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29808670450) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30509527437) (Tr.node (17179869184, 29642000882) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30021476089) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 31718255307) (Tr.node (17179869184, 30263837800) (Tr.node (17179869184,
    29609149809) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29968106357) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30639753085) (Tr.node (17179869184, 29768818573)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094054676) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 43783261201)`. -/
def tailBranch47304 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 43783261201) tailBranch45639 tailBranch47303

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 59841115476)`. -/
def tailBranch47305 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 59841115476) tailBranch47304 tailBranch46472

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47316 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33533844459) (Tr.node (17179869184, 31063556248) (Tr.node
    (17179869184, 30143061838) (Tr.node (17179869184, 29597374761) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29808101103) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30506951898) (Tr.node (17179869184, 29641566383) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30020921482) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 31718214012) (Tr.node (17179869184, 30262850455) (Tr.node (17179869184,
    29609130606) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29967829266) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30637096546) (Tr.node (17179869184, 29768727460)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094048803) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 43174824277)`. -/
def tailBranch47317 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 43174824277) tailBranch45652 tailBranch47316

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 59356227488)`. -/
def tailBranch47318 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 59356227488) tailBranch47317 tailBranch46485

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47329 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33532537852) (Tr.node (17179869184, 31063242811) (Tr.node
    (17179869184, 30142958345) (Tr.node (17179869184, 29597203472) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29807602178) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30504378204) (Tr.node (17179869184, 29641080809) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30020458475) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 31718134091) (Tr.node (17179869184, 30262076688) (Tr.node (17179869184,
    29609111409) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29967552279) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30635049519) (Tr.node (17179869184, 29768660172)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094025564) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 42836764224)`. -/
def tailBranch47330 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 42836764224) tailBranch45665 tailBranch47329

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 59355307223)`. -/
def tailBranch47331 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 59355307223) tailBranch47330 tailBranch46498

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47342 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33531234753) (Tr.node (17179869184, 31062929728) (Tr.node
    (17179869184, 30142854906) (Tr.node (17179869184, 29597032226) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29807103424) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30501806354) (Tr.node (17179869184, 29640595376) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30019995659) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 31718054298) (Tr.node (17179869184, 30261303390) (Tr.node (17179869184,
    29609092216) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29967275395) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30633004288) (Tr.node (17179869184, 29768592904)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094002335) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 42501606009)`. -/
def tailBranch47343 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 42501606009) tailBranch45678 tailBranch47342

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 59354404487)`. -/
def tailBranch47344 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 59354404487) tailBranch47343 tailBranch46511

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47355 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33531228088) (Tr.node (17179869184, 31062857087) (Tr.node
    (17179869184, 30142801971) (Tr.node (17179869184, 29596885447) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29806670357) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30498746603) (Tr.node (17179869184, 29640161227) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30019533035) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 31718013822) (Tr.node (17179869184, 30260318109) (Tr.node (17179869184,
    29609062494) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29967053534) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30631487499) (Tr.node (17179869184, 29768501893)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30093996460) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 42169300240)`. -/
def tailBranch47356 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 42169300240) tailBranch45691 tailBranch47355

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 58929135870)`. -/
def tailBranch47357 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 58929135870) tailBranch47356 tailBranch46524

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47368 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33530282143) (Tr.node (17179869184, 31062545076) (Tr.node
    (17179869184, 30142698671) (Tr.node (17179869184, 29596761239) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29806237437) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30496178095) (Tr.node (17179869184, 29639676091) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30018979462) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 31717973411) (Tr.node (17179869184, 30259545625) (Tr.node (17179869184,
    29609019957) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29966880573) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30630419601) (Tr.node (17179869184, 29768383575)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30093990588) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 42020150900)`. -/
def tailBranch47369 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 42020150900) tailBranch45704 tailBranch47368

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 58511670788)`. -/
def tailBranch47370 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 58511670788) tailBranch47369 tailBranch46537

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47381 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33529338717) (Tr.node (17179869184, 31062472424) (Tr.node
    (17179869184, 30142595424) (Tr.node (17179869184, 29596657708) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29805865488) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30494057263) (Tr.node (17179869184, 29639191095) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30018326868) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 31717894856) (Tr.node (17179869184, 30258959871) (Tr.node (17179869184,
    29608977430) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29966750402) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30629352638) (Tr.node (17179869184, 29768292613)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30093990587) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41980504147)`. -/
def tailBranch47382 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41980504147) tailBranch45717 tailBranch47381

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 58509024506)`. -/
def tailBranch47383 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 58509024506) tailBranch47382 tailBranch46550

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47394 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33528397797) (Tr.node (17179869184, 31062399853) (Tr.node
    (17179869184, 30142492232) (Tr.node (17179869184, 29596554204) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29805493666) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30491937945) (Tr.node (17179869184, 29638706241) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30017674544) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 31717816426) (Tr.node (17179869184, 30258374470) (Tr.node (17179869184,
    29608934916) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29966620279) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30628286606) (Tr.node (17179869184, 29768201679)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30093990586) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41941186417)`. -/
def tailBranch47395 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41941186417) tailBranch45730 tailBranch47394

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 58506425063)`. -/
def tailBranch47396 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 58506425063) tailBranch47395 tailBranch46563

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47407 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33528392490) (Tr.node (17179869184, 31062089617) (Tr.node
    (17179869184, 30142322222) (Tr.node (17179869184, 29596469478) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29805061231) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30489375601) (Tr.node (17179869184, 29638272552) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30017022489) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 31717776812) (Tr.node (17179869184, 30257603624) (Tr.node (17179869184,
    29608905216) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29966447545) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30627589108) (Tr.node (17179869184, 29768083490)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30093990585) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41902192292)`. -/
def tailBranch47408 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41902192292) tailBranch45743 tailBranch47407

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 58248709796)`. -/
def tailBranch47409 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 58248709796) tailBranch47408 tailBranch46576

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47420 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33528387197) (Tr.node (17179869184, 31062017036) (Tr.node
    (17179869184, 30142219107) (Tr.node (17179869184, 29596366030) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29804563656) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30486328936) (Tr.node (17179869184, 29637838988) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30016469710) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 31717319015) (Tr.node (17179869184, 30257018825) (Tr.node (17179869184,
    29608862728) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29966274876) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30626525290) (Tr.node (17179869184, 29767934497)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30093985039) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41901868767)`. -/
def tailBranch47421 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41901868767) tailBranch45756 tailBranch47420

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 57152162210)`. -/
def tailBranch47422 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 57152162210) tailBranch47421 tailBranch46589

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47433 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33527464277) (Tr.node (17179869184, 31061944535) (Tr.node
    (17179869184, 30142166206) (Tr.node (17179869184, 29596281342) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29803996421) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30482756833) (Tr.node (17179869184, 29637453683) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30016007943) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 31715990344) (Tr.node (17179869184, 30256249027) (Tr.node (17179869184,
    29608833042) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29966144869) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30625828721) (Tr.node (17179869184, 29767785551)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30093962577) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41876718170)`. -/
def tailBranch47434 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41876718170) tailBranch45769 tailBranch47433

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 56893903635)`. -/
def tailBranch47435 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 56893903635) tailBranch47434 tailBranch46602

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47446 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33526543783) (Tr.node (17179869184, 31061872116) (Tr.node
    (17179869184, 30142113333) (Tr.node (17179869184, 29596196675) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29803429379) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30479187272) (Tr.node (17179869184, 29637068490) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30015546366) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 31714663761) (Tr.node (17179869184, 30255479693) (Tr.node (17179869184,
    29608803363) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29966014911) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30625132759) (Tr.node (17179869184, 29767636652)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30093940125) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41851769587)`. -/
def tailBranch47447 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41851769587) tailBranch45782 tailBranch47446

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 56639913992)`. -/
def tailBranch47448 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 56639913992) tailBranch47447 tailBranch46615

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47459 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33526539287) (Tr.node (17179869184, 31061564339) (Tr.node
    (17179869184, 30142060487) (Tr.node (17179869184, 29596093316) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29802932266) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30475052154) (Tr.node (17179869184, 29636635332) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30015167488) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 31713339258) (Tr.node (17179869184, 30254895742) (Tr.node (17179869184,
    29608760917) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29965921520) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30624725672) (Tr.node (17179869184, 29767453453)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30093889449) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41827019801)`. -/
def tailBranch47460 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41827019801) tailBranch45795 tailBranch47459

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 56639893876)`. -/
def tailBranch47461 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 56639893876) tailBranch47460 tailBranch46628

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47472 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33525355174) (Tr.node (17179869184, 31061491910) (Tr.node
    (17179869184, 30141957679) (Tr.node (17179869184, 29595969413) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29802500438) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30471487280) (Tr.node (17179869184, 29636250348) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30014788766) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 31712881308) (Tr.node (17179869184, 30254127453) (Tr.node (17179869184,
    29608731251) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29965858650) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30624318938) (Tr.node (17179869184, 29767232428)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30093799257) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41802465666)`. -/
def tailBranch47473 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41802465666) tailBranch45808 tailBranch47472

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 56401969326)`. -/
def tailBranch47474 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 56401969326) tailBranch47473 tailBranch46641

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41802317817)`. -/
def tailBranch47485 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41802317817) (Tr.node (17179869184, 33525350338) (Tr.node (17179869184,
    31061185174) (Tr.node (17179869184, 30141904866) (Tr.node (17179869184, 29595823116) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29802068757) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30468449644) (Tr.node (17179869184, 29635817455) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30014327829) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 31712424074) (Tr.node (17179869184, 30253149844) (Tr.node (17179869184,
    29608712078) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29965820264) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30623625355) (Tr.node (17179869184, 29766970055)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30093709107) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47486 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch47485 tailBranch45821

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47487 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch46654 tailBranch47486

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41802171118)`. -/
def tailBranch47498 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41802171118) (Tr.node (17179869184, 33525345514) (Tr.node (17179869184,
    31060878780) (Tr.node (17179869184, 30141852081) (Tr.node (17179869184, 29595676856) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29801637222) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30465414163) (Tr.node (17179869184, 29635384687) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30013867082) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 31711967553) (Tr.node (17179869184, 30252172824) (Tr.node (17179869184,
    29608692910) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29965781892) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30622932374) (Tr.node (17179869184, 29766707765)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30093618997) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47499 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch47498 tailBranch45834

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47500 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch46667 tailBranch47499

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47501 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch47084 tailBranch47500

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41778980782)`. -/
def tailBranch47511 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41778980782) (Tr.node (17179869184, 33524462047) (Tr.node (17179869184,
    31060806251) (Tr.node (17179869184, 30141832736) (Tr.node (17179869184, 29595530633) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29801140852) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30462862419) (Tr.node (17179869184, 29635000010) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30013488763) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 31711925444) (Tr.node (17179869184, 30251196389) (Tr.node (17179869184,
    29608681945) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29965761972) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30621877805) (Tr.node (17179869184, 29766486922)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30093478211) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47512 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch47511 tailBranch45847

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47513 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch46680 tailBranch47512

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47514 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch47097 tailBranch47513

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41778865018)`. -/
def tailBranch47524 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41778865018) (Tr.node (17179869184, 33524457603) (Tr.node (17179869184,
    31060500888) (Tr.node (17179869184, 30141813401) (Tr.node (17179869184, 29595360195) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29800575160) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30459831599) (Tr.node (17179869184, 29634567507) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30013184696) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 31711855860) (Tr.node (17179869184, 30250220541) (Tr.node (17179869184,
    29608662790) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29965754501) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30621185744) (Tr.node (17179869184, 29766224809)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30093337490) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47525 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch47524 tailBranch45860

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47526 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch46693 tailBranch47525

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47527 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch47110 tailBranch47526

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41749513580)`. -/
def tailBranch47537 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41749513580) (Tr.node (17179869184, 33524453171) (Tr.node (17179869184,
    31059803242) (Tr.node (17179869184, 30141811044) (Tr.node (17179869184, 29595189799) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29800079104) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30456281281) (Tr.node (17179869184, 29634084405) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30012946727) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 31711321027) (Tr.node (17179869184, 30249011350) (Tr.node (17179869184,
    29608651829) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29965747033) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30620779695) (Tr.node (17179869184, 29766004091)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30093247463) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47538 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch47537 tailBranch45873

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47539 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch46706 tailBranch47538

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47540 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch47123 tailBranch47539

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41720383665)`. -/
def tailBranch47550 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41720383665) (Tr.node (17179869184, 33524448750) (Tr.node (17179869184,
    31059106370) (Tr.node (17179869184, 30141808687) (Tr.node (17179869184, 29595019447) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29799583217) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30452733477) (Tr.node (17179869184, 29633601444) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30012708856) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 31710787025) (Tr.node (17179869184, 30247802883) (Tr.node (17179869184,
    29608640872) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29965739567) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30620373998) (Tr.node (17179869184, 29765783442)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30093157478) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47551 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch47550 tailBranch45886

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47552 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch46719 tailBranch47551

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47553 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch47136 tailBranch47552

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41720213760)`. -/
def tailBranch47563 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41720213760) (Tr.node (17179869184, 33523588741) (Tr.node (17179869184,
    31057860139) (Tr.node (17179869184, 30141806333) (Tr.node (17179869184, 29594873354) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29799152308) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30449188182) (Tr.node (17179869184, 29633169287) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30012405220) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 31709357193) (Tr.node (17179869184, 30246336724) (Tr.node (17179869184,
    29608629917) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29965738556) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30620177882) (Tr.node (17179869184, 29765521601)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30093017002) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47564 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch47563 tailBranch45899

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47565 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch46732 tailBranch47564

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47566 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch47149 tailBranch47565

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41699975431)`. -/
def tailBranch47576 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41699975431) (Tr.node (17179869184, 33523584673) (Tr.node (17179869184,
    31057164290) (Tr.node (17179869184, 30141803979) (Tr.node (17179869184, 29594749646) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29798721544) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30446164872) (Tr.node (17179869184, 29632785085) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30012027869) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 31706603859) (Tr.node (17179869184, 30244588341) (Tr.node (17179869184,
    29608618965) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29965738038) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30619773097) (Tr.node (17179869184, 29765301078)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30092814897) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47577 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch47576 tailBranch45912

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47578 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch46745 tailBranch47577

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47579 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch47162 tailBranch47578

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41679886464)`. -/
def tailBranch47589 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41679886464) (Tr.node (17179869184, 33522482480) (Tr.node (17179869184,
    31056858892) (Tr.node (17179869184, 30141802242) (Tr.node (17179869184, 29594625969) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29798351119) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30442624968) (Tr.node (17179869184, 29632445993) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30011650671) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 31702103325) (Tr.node (17179869184, 30243123774) (Tr.node (17179869184,
    29608599846) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29965737520) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30619577172) (Tr.node (17179869184, 29765039413)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30092540059) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47590 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch47589 tailBranch45925

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47591 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch46758 tailBranch47590

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47592 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch47175 tailBranch47591

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41659944670)`. -/
def tailBranch47602 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41659944670) (Tr.node (17179869184, 33521383094) (Tr.node (17179869184,
    31056553832) (Tr.node (17179869184, 30141800506) (Tr.node (17179869184, 29594502323) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29797980818) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30439087563) (Tr.node (17179869184, 29632107000) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30011273629) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 31697609731) (Tr.node (17179869184, 30241660084) (Tr.node (17179869184,
    29608580731) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29965737002) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30619381415) (Tr.node (17179869184, 29764777831)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30092265347) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47603 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch47602 tailBranch45938

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47604 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch46771 tailBranch47603

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47605 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch47188 tailBranch47604

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41659854772)`. -/
def tailBranch47615 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41659854772) (Tr.node (17179869184, 33517279116) (Tr.node (17179869184,
    31055861322) (Tr.node (17179869184, 30141783162) (Tr.node (17179869184, 29594399172) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29797550535) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30434994455) (Tr.node (17179869184, 29631768104) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30010815074) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 31694864391) (Tr.node (17179869184, 30240454494) (Tr.node (17179869184,
    29608561622) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29965731040) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30619185827) (Tr.node (17179869184, 29764557489)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30092063458) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47616 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch47615 tailBranch45951

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47617 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch46784 tailBranch47616

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47618 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch47201 tailBranch47617

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41634890113)`. -/
def tailBranch47628 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41634890113) (Tr.node (17179869184, 33508290021) (Tr.node (17179869184,
    31055556593) (Tr.node (17179869184, 30141781424) (Tr.node (17179869184, 29594296048) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29797055813) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30430305992) (Tr.node (17179869184, 29631384386) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30010438308) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 31692123272) (Tr.node (17179869184, 30239249625) (Tr.node (17179869184,
    29608550677) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29965713711) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30618783069) (Tr.node (17179869184, 29764296082)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30091789033) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47629 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch47628 tailBranch45964

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47630 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch46797 tailBranch47629

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47631 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch47214 tailBranch47630

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41542236021)`. -/
def tailBranch47641 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41542236021) (Tr.node (17179869184, 33492563925) (Tr.node (17179869184,
    31055482342) (Tr.node (17179869184, 30141779099) (Tr.node (17179869184, 29594211544) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29796492207) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30426218245) (Tr.node (17179869184, 29631045673) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30010135247) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 31687656353) (Tr.node (17179869184, 30238045474) (Tr.node (17179869184,
    29608531580) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29965679107) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30618099667) (Tr.node (17179869184, 29764034757)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30091514733) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47642 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch47641 tailBranch45977

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47643 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch46810 tailBranch47642

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47644 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch47227 tailBranch47643

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41450241394)`. -/
def tailBranch47654 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41450241394) (Tr.node (17179869184, 33476877491) (Tr.node (17179869184,
    31055408174) (Tr.node (17179869184, 30141776775) (Tr.node (17179869184, 29594127061) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29795928791) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30422133375) (Tr.node (17179869184, 29630707058) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30009832310) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 31683196280) (Tr.node (17179869184, 30236842042) (Tr.node (17179869184,
    29608512489) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29965644516) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30617416852) (Tr.node (17179869184, 29763773513)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30091240558) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47655 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch47654 tailBranch45990

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47656 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch46823 tailBranch47655

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47657 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch47240 tailBranch47656

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41425154676)`. -/
def tailBranch47667 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41425154676) (Tr.node (17179869184, 33467927060) (Tr.node (17179869184,
    31055334086) (Tr.node (17179869184, 30141757743) (Tr.node (17179869184, 29594059331) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29795292103) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30418051379) (Tr.node (17179869184, 29630410595) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30009456070) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 31676605189) (Tr.node (17179869184, 30235383356) (Tr.node (17179869184,
    29608493402) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29965627196) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30617014712) (Tr.node (17179869184, 29763512351)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30090882975) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47668 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch47667 tailBranch46003

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47669 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch46836 tailBranch47668

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47670 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch47253 tailBranch47669

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41424914378)`. -/
def tailBranch47680 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41424914378) (Tr.node (17179869184, 33452338459) (Tr.node (17179869184,
    31055031708) (Tr.node (17179869184, 30141755418) (Tr.node (17179869184, 29593974896) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29794729044) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30413972253) (Tr.node (17179869184, 29630153461) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30009153353) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 31667476680) (Tr.node (17179869184, 30234181213) (Tr.node (17179869184,
    29608474321) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29965592639) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30616333340) (Tr.node (17179869184, 29763206730)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30090431013) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47681 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch47680 tailBranch46016

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47682 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch46849 tailBranch47681

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47683 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch47266 tailBranch47682

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41409190848)`. -/
def tailBranch47693 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41409190848) (Tr.node (17179869184, 33443418484) (Tr.node (17179869184,
    31054957617) (Tr.node (17179869184, 30141753093) (Tr.node (17179869184, 29593907196) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29794235046) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30410449608) (Tr.node (17179869184, 29629932838) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30008777451) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 31660902133) (Tr.node (17179869184, 30233210559) (Tr.node (17179869184,
    29608444859) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29965534968) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30615931680) (Tr.node (17179869184, 29762853189)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30089873735) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47694 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch47693 tailBranch46029

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47695 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch46862 tailBranch47694

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 67016459577)`. -/
def tailBranch47696 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 67016459577) tailBranch47279 tailBranch47695

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41393576131)`. -/
def tailBranch47706 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41393576131) (Tr.node (17179869184, 33434520781) (Tr.node (17179869184,
    31054883608) (Tr.node (17179869184, 30141750769) (Tr.node (17179869184, 29593839513) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29793741214) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30406929435) (Tr.node (17179869184, 29629712279) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30008401704) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 31654337600) (Tr.node (17179869184, 30232240483) (Tr.node (17179869184,
    29608415405) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29965477318) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30615530365) (Tr.node (17179869184, 29762499759)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30089316710) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47707 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch47706 tailBranch46042

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47708 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch46875 tailBranch47707

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 60507100976)`. -/
def tailBranch47709 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 60507100976) tailBranch47292 tailBranch47708

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47710 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch47709 tailBranch47501

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41324686109)`. -/
def tailBranch47719 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41324686109) (Tr.node (17179869184, 33430401233) (Tr.node (17179869184,
    31054582889) (Tr.node (17179869184, 30141749064) (Tr.node (17179869184, 29593786704) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29793247549) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30403411732) (Tr.node (17179869184, 29629455388) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30008099300) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 31647783051) (Tr.node (17179869184, 30231270984) (Tr.node (17179869184,
    29608373338) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29965442784) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30615334664) (Tr.node (17179869184, 29762194394)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30088865276) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47720 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch47719 tailBranch46055

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47721 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch46888 tailBranch47720

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 60500995781)`. -/
def tailBranch47722 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 60500995781) tailBranch47305 tailBranch47721

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47723 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch47722 tailBranch47514

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41166203321)`. -/
def tailBranch47732 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41166203321) (Tr.node (17179869184, 33429232313) (Tr.node (17179869184,
    31053903738) (Tr.node (17179869184, 30141731983) (Tr.node (17179869184, 29593746921) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29792818300) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30400407609) (Tr.node (17179869184, 29629198572) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30007797020) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 31638722455) (Tr.node (17179869184, 30230302062) (Tr.node (17179869184,
    29608316426) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29965425464) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30615139130) (Tr.node (17179869184, 29761841199)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30088308810) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47733 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch47732 tailBranch46068

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47734 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch46901 tailBranch47733

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 60495220763)`. -/
def tailBranch47735 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 60495220763) tailBranch47318 tailBranch47734

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47736 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch47735 tailBranch47527

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41008795001)`. -/
def tailBranch47745 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41008795001) (Tr.node (17179869184, 33425142671) (Tr.node (17179869184,
    31053603345) (Tr.node (17179869184, 30141683581) (Tr.node (17179869184, 29593707148) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29792324990) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30397875926) (Tr.node (17179869184, 29628941829) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30007421796) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 31626760449) (Tr.node (17179869184, 30229333715) (Tr.node (17179869184,
    29608242439) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29965390963) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30614739254) (Tr.node (17179869184, 29761536010)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30087636448) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47746 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch47745 tailBranch46081

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47747 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch46914 tailBranch47746

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 56655513447)`. -/
def tailBranch47748 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 56655513447) tailBranch47331 tailBranch47747

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47749 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch47748 tailBranch47540

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40852446677)`. -/
def tailBranch47758 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40852446677) (Tr.node (17179869184, 33421063140) (Tr.node (17179869184,
    31053303281) (Tr.node (17179869184, 30141635204) (Tr.node (17179869184, 29593667385) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29791831847) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30395346015) (Tr.node (17179869184, 29628685161) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30007046724) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 31614816553) (Tr.node (17179869184, 30228365942) (Tr.node (17179869184,
    29608168472) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29965356474) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30614339719) (Tr.node (17179869184, 29761230915)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30086964391) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47759 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch47758 tailBranch46094

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47760 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch46927 tailBranch47759

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 53003185156)`. -/
def tailBranch47761 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 53003185156) tailBranch47344 tailBranch47760

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47762 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch47761 tailBranch47553

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40783983280)`. -/
def tailBranch47771 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40783983280) (Tr.node (17179869184, 33416993669) (Tr.node (17179869184,
    31052627338) (Tr.node (17179869184, 30141539662) (Tr.node (17179869184, 29593614640) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29791402990) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30393246985) (Tr.node (17179869184, 29628464878) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30006744757) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 31599589773) (Tr.node (17179869184, 30227603508) (Tr.node (17179869184,
    29608075214) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29965321999) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30613664552) (Tr.node (17179869184, 29760970269)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30086292641) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47772 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch47771 tailBranch46107

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47773 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch46940 tailBranch47772

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 52990200922)`. -/
def tailBranch47774 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 52990200922) tailBranch47357 tailBranch47773

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47775 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch47774 tailBranch47566

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40715974792)`. -/
def tailBranch47784 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40715974792) (Tr.node (17179869184, 33415821275) (Tr.node (17179869184,
    31051952131) (Tr.node (17179869184, 30141381134) (Tr.node (17179869184, 29593547091) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29791033894) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30390720925) (Tr.node (17179869184, 29628278184) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30006370022) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 31587677259) (Tr.node (17179869184, 30226637012) (Tr.node (17179869184,
    29608001282) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29965264534) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30613265493) (Tr.node (17179869184, 29760709703)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30085737036) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47785 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch47784 tailBranch46120

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47786 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch46953 tailBranch47785

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 50669042356)`. -/
def tailBranch47787 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 50669042356) tailBranch47370 tailBranch47786

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47788 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch47787 tailBranch47579

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40699045548)`. -/
def tailBranch47797 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40699045548) (Tr.node (17179869184, 33411780977) (Tr.node (17179869184,
    31051652392) (Tr.node (17179869184, 30141143846) (Tr.node (17179869184, 29593494369) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29790605347) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30388196630) (Tr.node (17179869184, 29628091543) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30006068273) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 31572501634) (Tr.node (17179869184, 30225875367) (Tr.node (17179869184,
    29607927369) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29965178264) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30612866774) (Tr.node (17179869184, 29760404921)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30085065952) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47798 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch47797 tailBranch46133

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47799 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch46966 tailBranch47798

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 50667487166)`. -/
def tailBranch47800 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 50667487166) tailBranch47383 tailBranch47799

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 110219816452)`. -/
def tailBranch47801 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 110219816452) tailBranch47800 tailBranch47592

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40682227316)`. -/
def tailBranch47810 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40682227316) (Tr.node (17179869184, 33407750569) (Tr.node (17179869184,
    31051352979) (Tr.node (17179869184, 30140906680) (Tr.node (17179869184, 29593441660) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29790176944) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30385674096) (Tr.node (17179869184, 29627904955) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30005766647) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 31557348848) (Tr.node (17179869184, 30225114173) (Tr.node (17179869184,
    29607853476) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29965092025) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30612468394) (Tr.node (17179869184, 29760100234)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30084395172) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47811 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch47810 tailBranch46146

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47812 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch46979 tailBranch47811

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 50665995471)`. -/
def tailBranch47813 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 50665995471) tailBranch47396 tailBranch47812

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 109908892417)`. -/
def tailBranch47814 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 109908892417) tailBranch47813 tailBranch47605

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47815 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch47814 tailBranch47710

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40665518650)`. -/
def tailBranch47823 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40665518650) (Tr.node (17179869184, 33406576970) (Tr.node (17179869184,
    31050680944) (Tr.node (17179869184, 30140575131) (Tr.node (17179869184, 29593388964) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29789684743) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30383580070) (Tr.node (17179869184, 29627718421) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30005465144) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 31538561302) (Tr.node (17179869184, 30224533056) (Tr.node (17179869184,
    29607796641) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29964971203) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30612273025) (Tr.node (17179869184, 29759795641)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30083598254) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47824 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch47823 tailBranch46159

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47825 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch46992 tailBranch47824

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 50664562289)`. -/
def tailBranch47826 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 50664562289) tailBranch47409 tailBranch47825

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 109630761389)`. -/
def tailBranch47827 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 109630761389) tailBranch47826 tailBranch47618

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47828 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch47827 tailBranch47723

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40665510789)`. -/
def tailBranch47836 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40665510789) (Tr.node (17179869184, 33406550215) (Tr.node (17179869184,
    31049488970) (Tr.node (17179869184, 30140338164) (Tr.node (17179869184, 29593349243) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29789192708) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30381874177) (Tr.node (17179869184, 29627498495) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30005228577) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 31519801944) (Tr.node (17179869184, 30223952283) (Tr.node (17179869184,
    29607754621) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29964810011) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30611875523) (Tr.node (17179869184, 29759443460)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30082928029) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47837 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch47836 tailBranch46172

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47838 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch47005 tailBranch47837

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 49133022635)`. -/
def tailBranch47839 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 49133022635) tailBranch47422 tailBranch47838

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 86923850639)`. -/
def tailBranch47840 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 86923850639) tailBranch47839 tailBranch47631

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47841 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch47840 tailBranch47736

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40649224561)`. -/
def tailBranch47849 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40649224561) (Tr.node (17179869184, 33405387139) (Tr.node (17179869184,
    31047630696) (Tr.node (17179869184, 30140179861) (Tr.node (17179869184, 29593296577) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29788632541) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30380516212) (Tr.node (17179869184, 29627278632) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30004927347) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 31504706915) (Tr.node (17179869184, 30223526973) (Tr.node (17179869184,
    29607697820) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29964602678) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30611478358) (Tr.node (17179869184, 29759040269)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30082373435) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47850 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch47849 tailBranch46185

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47851 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch47018 tailBranch47850

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 47657187841)`. -/
def tailBranch47852 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 47657187841) tailBranch47435 tailBranch47851

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 86923376067)`. -/
def tailBranch47853 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 86923376067) tailBranch47852 tailBranch47644

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(68719476736, 188312024189)`. -/
def tailBranch47854 : Tr (ℕ × ℕ) :=
  Tr.node (68719476736, 188312024189) tailBranch47853 tailBranch47749

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40633042400)`. -/
def tailBranch47862 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40633042400) (Tr.node (17179869184, 33404226882) (Tr.node (17179869184,
    31045774432) (Tr.node (17179869184, 30140021639) (Tr.node (17179869184, 29593243925) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29788072563) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30379159191) (Tr.node (17179869184, 29627058832) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30004626239) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 31489634466) (Tr.node (17179869184, 30223101914) (Tr.node (17179869184,
    29607641035) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29964395422) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30611081529) (Tr.node (17179869184, 29758637204)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30081819093) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47863 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch47862 tailBranch46198

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47864 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch47031 tailBranch47863

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 46233147546)`. -/
def tailBranch47865 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 46233147546) tailBranch47448 tailBranch47864

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 86922939503)`. -/
def tailBranch47866 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 86922939503) tailBranch47865 tailBranch47657

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(68719476736, 98112967458)`. -/
def tailBranch47867 : Tr (ℕ × ℕ) :=
  Tr.node (68719476736, 98112967458) tailBranch47866 tailBranch47762

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47868 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch47867 tailBranch47815

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40633023417)`. -/
def tailBranch47875 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40633023417) (Tr.node (17179869184, 33400289430) (Tr.node (17179869184,
    31043920174) (Tr.node (17179869184, 30139926151) (Tr.node (17179869184, 29593204227) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29787580979) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30377457368) (Tr.node (17179869184, 29626872485) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30004389911) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 31477809958) (Tr.node (17179869184, 30222522367) (Tr.node (17179869184,
    29607567265) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29964136303) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30610413030) (Tr.node (17179869184, 29758285319)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30081265003) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47876 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch47875 tailBranch46211

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47877 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch47044 tailBranch47876

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 46225086814)`. -/
def tailBranch47878 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 46225086814) tailBranch47461 tailBranch47877

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 74016607389)`. -/
def tailBranch47879 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 74016607389) tailBranch47878 tailBranch47670

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(68719476736, 95165047638)`. -/
def tailBranch47880 : Tr (ℕ × ℕ) :=
  Tr.node (68719476736, 95165047638) tailBranch47879 tailBranch47775

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(274877906944, 444918075802)`. -/
def tailBranch47881 : Tr (ℕ × ℕ) :=
  Tr.node (274877906944, 444918075802) tailBranch47880 tailBranch47828

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40617240155)`. -/
def tailBranch47888 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40617240155) (Tr.node (17179869184, 33396361476) (Tr.node (17179869184,
    31041257871) (Tr.node (17179869184, 30139830712) (Tr.node (17179869184, 29593175653) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29787153296) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30375372311) (Tr.node (17179869184, 29626652821) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30004210483) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 31462787564) (Tr.node (17179869184, 30221943162) (Tr.node (17179869184,
    29607510505) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29963877280) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30609403053) (Tr.node (17179869184, 29757882519)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30080596156) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47889 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch47888 tailBranch46224

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47890 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch47057 tailBranch47889

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 45338791172)`. -/
def tailBranch47891 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 45338791172) tailBranch47474 tailBranch47890

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 73946059550)`. -/
def tailBranch47892 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 73946059550) tailBranch47891 tailBranch47683

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 110572313052)`. -/
def tailBranch47893 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 110572313052) tailBranch47892 tailBranch47788

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(137438953472, 152299416690)`. -/
def tailBranch47894 : Tr (ℕ × ℕ) :=
  Tr.node (137438953472, 152299416690) tailBranch47893 tailBranch47841

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(549755813888, 1483286220167)`. -/
def tailBranch47895 : Tr (ℕ × ℕ) :=
  Tr.node (549755813888, 1483286220167) tailBranch47894 tailBranch47868

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40557026794)`. -/
def tailBranch47901 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40557026794) (Tr.node (17179869184, 33388058916) (Tr.node (17179869184,
    31038598438) (Tr.node (17179869184, 30139782166) (Tr.node (17179869184, 29593135978) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29786725756) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30373672598) (Tr.node (17179869184, 29626397124) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30004080093) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 31450993776) (Tr.node (17179869184, 30221186012) (Tr.node (17179869184,
    29607468523) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29963560698) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30608393929) (Tr.node (17179869184, 29757479844)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30080042518) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47902 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch47901 tailBranch46237

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 41702404677)`. -/
def tailBranch47903 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 41702404677) tailBranch47070 tailBranch47902

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47904 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch47903 tailBranch47487

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47905 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch47696 tailBranch47904

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47906 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch47801 tailBranch47905

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47907 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch47854 tailBranch47906

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47908 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch47881 tailBranch47907

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch47909 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch47895 tailBranch47908

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch49149 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32666017655) (Tr.node (17179869184, 30335741910) (Tr.node
    (17179869184, 29610747950) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30000507074) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30905090426) (Tr.node
    (17179869184, 29779590526) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30116400198) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29582771559) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch49163 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32663651982) (Tr.node (17179869184, 30335701493) (Tr.node
    (17179869184, 29610703404) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30000479238) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30904963446) (Tr.node
    (17179869184, 29779581848) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30115881048) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29582530719) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch49177 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32661290916) (Tr.node (17179869184, 30335594194) (Tr.node
    (17179869184, 29610672607) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30000467585) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30904836590) (Tr.node
    (17179869184, 29779579509) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30115236893) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29582317641) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch49191 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32660515291) (Tr.node (17179869184, 30335388143) (Tr.node
    (17179869184, 29610653024) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30000465174) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30904709858) (Tr.node
    (17179869184, 29779570839) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30114593052) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29582076925) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch49205 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32660463599) (Tr.node (17179869184, 30335182226) (Tr.node
    (17179869184, 29610622247) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30000465080) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30904694465) (Tr.node
    (17179869184, 29779562172) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30113811014) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29581806901) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch49219 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32660412007) (Tr.node (17179869184, 30334976442) (Tr.node
    (17179869184, 29610591480) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30000464986) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30904679087) (Tr.node
    (17179869184, 29779553508) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30113029358) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29581536943) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch49233 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32660234107) (Tr.node (17179869184, 30334640521) (Tr.node
    (17179869184, 29610547016) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30000464892) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30904663725) (Tr.node
    (17179869184, 29779551168) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30112386329) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29581296389) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch49247 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32660183280) (Tr.node (17179869184, 30334434930) (Tr.node
    (17179869184, 29610516262) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30000460215) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30904537963) (Tr.node
    (17179869184, 29779548829) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30111868293) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29581026570) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch49261 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32660007112) (Tr.node (17179869184, 30334327727) (Tr.node
    (17179869184, 29610485517) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30000444079) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30904195896) (Tr.node
    (17179869184, 29779540179) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30111461651) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29580786126) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch49275 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32659831283) (Tr.node (17179869184, 30334220593) (Tr.node
    (17179869184, 29610454780) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30000427949) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30903854160) (Tr.node
    (17179869184, 29779531532) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30111055207) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29580545741) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch49289 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32659781853) (Tr.node (17179869184, 30334179952) (Tr.node
    (17179869184, 29610435216) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30000393514) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30903191503) (Tr.node
    (17179869184, 29779512602) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30110648960) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29580333013) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch49303 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32659732517) (Tr.node (17179869184, 30334073010) (Tr.node
    (17179869184, 29610424307) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30000377391) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30902103550) (Tr.node
    (17179869184, 29779479423) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30110242911) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29580146240) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch49317 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32658993817) (Tr.node (17179869184, 30334032388) (Tr.node
    (17179869184, 29610404756) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30000342992) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30901016647) (Tr.node
    (17179869184, 29779428037) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30109726360) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29579959512) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch49331 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32658256525) (Tr.node (17179869184, 30333991793) (Tr.node
    (17179869184, 29610385211) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30000308606) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30899930794) (Tr.node
    (17179869184, 29779376668) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30109210060) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29579772830) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch49345 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32657520636) (Tr.node (17179869184, 30333985973) (Tr.node
    (17179869184, 29610374307) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30000249144) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30899269614) (Tr.node
    (17179869184, 29779343511) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30108694011) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29579610380) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch49359 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32657470058) (Tr.node (17179869184, 30333980156) (Tr.node
    (17179869184, 29610369538) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30000189704) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30898186309) (Tr.node
    (17179869184, 29779324588) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30108054550) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29579470468) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch49373 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32657305508) (Tr.node (17179869184, 30333977790) (Tr.node
    (17179869184, 29610358642) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30000130288) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30896578306) (Tr.node
    (17179869184, 29779305671) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30107538944) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29579308103) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch49387 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32657141270) (Tr.node (17179869184, 30333975426) (Tr.node
    (17179869184, 29610347749) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30000070895) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30894971849) (Tr.node
    (17179869184, 29779286761) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30107023588) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29579145777) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch49401 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32656977342) (Tr.node (17179869184, 30333945411) (Tr.node
    (17179869184, 29610328244) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29999979706) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30893890756) (Tr.node
    (17179869184, 29779253662) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30106618563) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29578983491) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch49415 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32656928727) (Tr.node (17179869184, 30333943042) (Tr.node
    (17179869184, 29610297644) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29999849965) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30893230619) (Tr.node
    (17179869184, 29779234760) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30106103762) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29578821244) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch49429 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32656880203) (Tr.node (17179869184, 30333937305) (Tr.node
    (17179869184, 29610253469) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29999758833) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30892887627) (Tr.node
    (17179869184, 29779226098) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30105699079) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29578681481) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch49443 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32656831770) (Tr.node (17179869184, 30333931571) (Tr.node
    (17179869184, 29610209306) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29999667737) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30892544963) (Tr.node
    (17179869184, 29779217438) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30105294592) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29578541752) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch49457 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32656671888) (Tr.node (17179869184, 30333925841) (Tr.node
    (17179869184, 29610178725) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29999538179) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30891887422) (Tr.node
    (17179869184, 29779215067) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30104986810) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29578422811) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch49471 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32656624145) (Tr.node (17179869184, 30333923502) (Tr.node
    (17179869184, 29610159231) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29999363441) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30891545161) (Tr.node
    (17179869184, 29779215048) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30104679176) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29578283155) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch49485 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32656465780) (Tr.node (17179869184, 30333893822) (Tr.node
    (17179869184, 29610148335) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29999188770) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30891415846) (Tr.node
    (17179869184, 29779213452) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30104275374) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29578164266) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch49499 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32656307711) (Tr.node (17179869184, 30333864161) (Tr.node
    (17179869184, 29610137442) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29999014166) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30891286653) (Tr.node
    (17179869184, 29779211857) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30103871767) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29578045407) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch49513 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32655287570) (Tr.node (17179869184, 30333861811) (Tr.node
    (17179869184, 29610126552) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29998884760) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30890945871) (Tr.node
    (17179869184, 29779204767) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30103359151) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29577945626) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch49527 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32652662568) (Tr.node (17179869184, 30333832216) (Tr.node
    (17179869184, 29610115665) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29998793767) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30890605414) (Tr.node
    (17179869184, 29779188274) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30102955884) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29577845870) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch49541 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32650042432) (Tr.node (17179869184, 30333829860) (Tr.node
    (17179869184, 29610096209) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29998664477) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30889954046) (Tr.node
    (17179869184, 29779158473) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30102552811) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29577727107) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch49555 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32647427143) (Tr.node (17179869184, 30333827507) (Tr.node
    (17179869184, 29610076758) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29998535237) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30889303298) (Tr.node
    (17179869184, 29779128683) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30102149931) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29577608372) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch49569 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32646407725) (Tr.node (17179869184, 30333821925) (Tr.node
    (17179869184, 29610065876) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29998361064) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30888653167) (Tr.node
    (17179869184, 29779081702) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30101638470) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29577489666) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch49583 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32643805683) (Tr.node (17179869184, 30333816347) (Tr.node
    (17179869184, 29610061089) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29998135310) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30887594671) (Tr.node
    (17179869184, 29779013649) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30101005609) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29577389994) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch49597 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32638902624) (Tr.node (17179869184, 30333814013) (Tr.node
    (17179869184, 29610059927) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29997961254) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30886945432) (Tr.node
    (17179869184, 29778920646) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30100373053) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29577271350) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch49611 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32634008570) (Tr.node (17179869184, 30333811680) (Tr.node
    (17179869184, 29610058766) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29997787264) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30886296807) (Tr.node
    (17179869184, 29778827673) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30099740801) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29577152735) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch49625 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32626114751) (Tr.node (17179869184, 30333806136) (Tr.node
    (17179869184, 29610058765) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29997658193) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30885956881) (Tr.node
    (17179869184, 29778734730) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30099230157) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29577013519) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch49639 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32614522438) (Tr.node (17179869184, 30333803814) (Tr.node
    (17179869184, 29610058764) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29997484356) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30885617277) (Tr.node
    (17179869184, 29778613007) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30098828046) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29576894957) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch49653 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32606651331) (Tr.node (17179869184, 30333774683) (Tr.node
    (17179869184, 29610057466) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29997355368) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30885486848) (Tr.node
    (17179869184, 29778458652) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30098521432) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29576776424) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch49667 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32598794574) (Tr.node (17179869184, 30333745571) (Tr.node
    (17179869184, 29610056167) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29997226430) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30885356543) (Tr.node
    (17179869184, 29778304346) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30098214965) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29576657919) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch49681 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32590952115) (Tr.node (17179869184, 30333716477) (Tr.node
    (17179869184, 29610051120) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29997097542) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30885018383) (Tr.node
    (17179869184, 29778182721) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30097990919) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29576518853) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch49695 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32583123902) (Tr.node (17179869184, 30333714139) (Tr.node
    (17179869184, 29610049822) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29997006741) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30884680542) (Tr.node
    (17179869184, 29778089876) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30097836351) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29576400401) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch49709 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32571665895) (Tr.node (17179869184, 30333711802) (Tr.node
    (17179869184, 29610044779) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29996877967) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30884038858) (Tr.node
    (17179869184, 29778021916) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30097738353) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29576300901) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch49723 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32560228626) (Tr.node (17179869184, 30333709466) (Tr.node
    (17179869184, 29610039738) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29996749244) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30883397777) (Tr.node
    (17179869184, 29777953977) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30097640403) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29576201425) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch49737 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32544505313) (Tr.node (17179869184, 30333704065) (Tr.node
    (17179869184, 29610034698) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29996620569) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30882357859) (Tr.node
    (17179869184, 29777861239) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30097586114) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29576083069) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch49751 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32523834505) (Tr.node (17179869184, 30333701740) (Tr.node
    (17179869184, 29610029660) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29996447414) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30880824122) (Tr.node
    (17179869184, 29777768530) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30097488281) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29575983637) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch49765 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32508159466) (Tr.node (17179869184, 30333672914) (Tr.node
    (17179869184, 29610024622) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29996223229) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30879785734) (Tr.node
    (17179869184, 29777700642) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30097434027) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29575865342) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch49779 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32492512595) (Tr.node (17179869184, 30333644106) (Tr.node
    (17179869184, 29610019587) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29995999129) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30878748318) (Tr.node
    (17179869184, 29777632776) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30097379798) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29575747076) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch49793 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32481142545) (Tr.node (17179869184, 30333559414) (Tr.node
    (17179869184, 29610018287) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29995717511) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30877219895) (Tr.node
    (17179869184, 29777540174) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30097356344) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29575647707) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch49807 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32469792853) (Tr.node (17179869184, 30333389540) (Tr.node
    (17179869184, 29610016987) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29995371862) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30875106814) (Tr.node
    (17179869184, 29777419018) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30097350942) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29575529503) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch49821 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32454246221) (Tr.node (17179869184, 30333105298) (Tr.node
    (17179869184, 29610011958) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29995090436) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30872995704) (Tr.node
    (17179869184, 29777326466) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30097327522) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29575430178) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch49835 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32438727327) (Tr.node (17179869184, 30332821236) (Tr.node
    (17179869184, 29610006931) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29994809118) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30870886563) (Tr.node
    (17179869184, 29777233944) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30097304114) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29575330876) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch49849 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32427424472) (Tr.node (17179869184, 30332651557) (Tr.node
    (17179869184, 29609995751) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29994585344) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30869362333) (Tr.node
    (17179869184, 29777166150) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30097280716) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29575248797) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch49863 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32411968779) (Tr.node (17179869184, 30332367934) (Tr.node
    (17179869184, 29609975999) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29994361656) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30867257704) (Tr.node
    (17179869184, 29777119236) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30097226749) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29575149548) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch49877 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32400699222) (Tr.node (17179869184, 30332084490) (Tr.node
    (17179869184, 29609964823) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29994080708) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30865155031) (Tr.node
    (17179869184, 29777072336) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30097203362) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29575031510) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch49891 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32389449628) (Tr.node (17179869184, 30331801223) (Tr.node
    (17179869184, 29609953651) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29993799867) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30863054312) (Tr.node
    (17179869184, 29777025451) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30097179986) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29574913500) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch49905 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32374091743) (Tr.node (17179869184, 30331631785) (Tr.node
    (17179869184, 29609933920) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29993576394) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30861534255) (Tr.node
    (17179869184, 29776978582) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30097126131) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29574795519) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch49919 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32354005313) (Tr.node (17179869184, 30331546997) (Tr.node
    (17179869184, 29609903220) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29993295792) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30860015607) (Tr.node
    (17179869184, 29776948718) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30097029304) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29574677566) .nil .nil) .nil)))

end TernaryGoldbach.MinorArcs.G2TailNum
