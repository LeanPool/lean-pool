/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Trie001
public import LeanPool.TernaryGoldbach.MinorArcs.T2Kernel

/-! # Shared branches of the rounded tail weights -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.G2TailNum

open TernaryGoldbach.MinorArcs.T2K (Tr)

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch26386 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34281009897) (Tr.node (17179869184, 31099897069) (Tr.node
    (17179869184, 30146452930) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30585697573) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033839736) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 32560228626) (Tr.node (17179869184, 30333709466) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30883397777) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30097640403) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch26399 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34223058347) (Tr.node (17179869184, 31099028862) (Tr.node
    (17179869184, 30146395063) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30585694145) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033838759) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 32544505313) (Tr.node (17179869184, 30333704065) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30882357859) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30097586114) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch26412 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34185628575) (Tr.node (17179869184, 31098161726) (Tr.node
    (17179869184, 30146281078) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30585684112) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033837471) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 32523834505) (Tr.node (17179869184, 30333701740) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30880824122) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30097488281) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch26425 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34164160668) (Tr.node (17179869184, 31097801257) (Tr.node
    (17179869184, 30146223248) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30585674086) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033836497) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 32508159466) (Tr.node (17179869184, 30333672914) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30879785734) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30097434027) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch26438 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34142764203) (Tr.node (17179869184, 31097441232) (Tr.node
    (17179869184, 30146165449) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30585664067) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033835523) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 32492512595) (Tr.node (17179869184, 30333644106) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30878748318) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30097379798) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch26451 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34132789985) (Tr.node (17179869184, 31096578801) (Tr.node
    (17179869184, 30146144869) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30585654057) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033834549) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 32481142545) (Tr.node (17179869184, 30333559414) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30877219895) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30097356344) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch26464 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34129898425) (Tr.node (17179869184, 31096219176) (Tr.node
    (17179869184, 30146142696) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30585587496) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033833576) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 32469792853) (Tr.node (17179869184, 30333389540) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30875106814) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30097350942) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch26477 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34129834759) (Tr.node (17179869184, 31095359607) (Tr.node
    (17179869184, 30146140183) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30585577477) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033823950) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 32454246221) (Tr.node (17179869184, 30333105298) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30872995704) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30097327522) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch26490 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34129771302) (Tr.node (17179869184, 31094501092) (Tr.node
    (17179869184, 30146137671) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30585567465) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033814328) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 32438727327) (Tr.node (17179869184, 30332821236) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30870886563) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30097304114) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch26503 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34128379716) (Tr.node (17179869184, 31092932085) (Tr.node
    (17179869184, 30146116158) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30585501177) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033813352) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 32427424472) (Tr.node (17179869184, 30332651557) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30869362333) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30097280716) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch26516 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34126992671) (Tr.node (17179869184, 31090442499) (Tr.node
    (17179869184, 30146113644) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30585329257) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033803744) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 32411968779) (Tr.node (17179869184, 30332367934) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30867257704) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30097226749) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch26529 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34126934406) (Tr.node (17179869184, 31087955951) (Tr.node
    (17179869184, 30146092170) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30585157466) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033776601) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 32400699222) (Tr.node (17179869184, 30332084490) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30865155031) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30097203362) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch26542 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34126876329) (Tr.node (17179869184, 31085472433) (Tr.node
    (17179869184, 30146070707) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30584985804) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033749470) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 32389449628) (Tr.node (17179869184, 30331801223) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30863054312) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30097179986) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch26555 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34125524077) (Tr.node (17179869184, 31083908093) (Tr.node
    (17179869184, 30146049256) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30584659877) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033695949) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 32374091743) (Tr.node (17179869184, 30331631785) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30861534255) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30097126131) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch26568 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34125468526) (Tr.node (17179869184, 31083049979) (Tr.node
    (17179869184, 30146046732) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30584488376) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033642450) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 32354005313) (Tr.node (17179869184, 30331546997) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30860015607) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30097029304) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch26581 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34122827026) (Tr.node (17179869184, 31082686683) (Tr.node
    (17179869184, 30146044628) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30584422023) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033615334) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 32333954277) (Tr.node (17179869184, 30331517794) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30858982221) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30096877051) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch26594 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34120193979) (Tr.node (17179869184, 31082323828) (Tr.node
    (17179869184, 30146042525) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30584355719) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033588230) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 32313938511) (Tr.node (17179869184, 30331488609) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30857949792) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30096724870) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch26607 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34111213540) (Tr.node (17179869184, 31081961413) (Tr.node
    (17179869184, 30146040423) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30584184795) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033578606) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 32298665227) (Tr.node (17179869184, 30331459443) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30857308183) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30096504910) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch26620 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34108583058) (Tr.node (17179869184, 31081882810) (Tr.node
    (17179869184, 30146038322) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30584118531) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033577606) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 32278728426) (Tr.node (17179869184, 30331456856) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30856964410) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30096285055) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch26633 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34105960913) (Tr.node (17179869184, 31081881169) (Tr.node
    (17179869184, 30146035825) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30583947958) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033576396) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 32263500940) (Tr.node (17179869184, 30331427752) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30856620954) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30096065304) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch26646 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34103347053) (Tr.node (17179869184, 31081879530) (Tr.node
    (17179869184, 30146033330) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30583777513) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033575186) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 32248300052) (Tr.node (17179869184, 30331398666) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30856277815) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30095845657) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch26659 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34094556443) (Tr.node (17179869184, 31081749929) (Tr.node
    (17179869184, 30146012138) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30583607195) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033574190) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 32228484883) (Tr.node (17179869184, 30331314555) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30855639516) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30095693720) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch26672 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34076027069) (Tr.node (17179869184, 31081289229) (Tr.node
    (17179869184, 30145990957) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30583540949) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033573195) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 32213329380) (Tr.node (17179869184, 30331146993) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30854615982) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30095597004) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch26685 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34067266596) (Tr.node (17179869184, 31081159664) (Tr.node
    (17179869184, 30145988455) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30583370980) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033572201) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 32198200211) (Tr.node (17179869184, 30330867663) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30853117635) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30095543057) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch26698 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34058533458) (Tr.node (17179869184, 31081030254) (Tr.node
    (17179869184, 30145985955) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30583201137) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033571207) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 32183097286) (Tr.node (17179869184, 30330588507) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30851620665) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30095489135) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch26711 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34055892693) (Tr.node (17179869184, 31080901000) (Tr.node
    (17179869184, 30145964838) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30582880091) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033570007) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 32171990666) (Tr.node (17179869184, 30330169553) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30850125069) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30095465537) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch26724 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34047237914) (Tr.node (17179869184, 31080444055) (Tr.node
    (17179869184, 30145906985) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30582360442) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033559857) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 32160903245) (Tr.node (17179869184, 30329750861) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30848067728) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30095459898) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch26737 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34044600244) (Tr.node (17179869184, 31080314837) (Tr.node
    (17179869184, 30145849164) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30581594997) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033558656) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 32145893210) (Tr.node (17179869184, 30329472071) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30845360541) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30095454261) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch26750 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34041970703) (Tr.node (17179869184, 31080185775) (Tr.node
    (17179869184, 30145791373) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30580830120) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033557456) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 32130909033) (Tr.node (17179869184, 30329193454) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30842655831) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30095448627) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54829795061)`. -/
def tailBranch26751 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54829795061) tailBranch25086 tailBranch26750

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch26763 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34039349240) (Tr.node (17179869184, 31080056866) (Tr.node
    (17179869184, 30145770257) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30579772920) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033556473) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 32111441859) (Tr.node (17179869184, 30328775736) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30839215049) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30095425107) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54621143406)`. -/
def tailBranch26764 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54621143406) tailBranch25099 tailBranch26763

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch26776 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34039245923) (Tr.node (17179869184, 31080054893) (Tr.node
    (17179869184, 30145749153) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30578716502) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033555276) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 32096501904) (Tr.node (17179869184, 30328191071) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30836514648) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30095419473) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54619290608)`. -/
def tailBranch26777 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54619290608) tailBranch25112 tailBranch26776

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch26789 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34038308297) (Tr.node (17179869184, 31079926560) (Tr.node
    (17179869184, 30145728059) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30577321613) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033554079) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 32077109655) (Tr.node (17179869184, 30327411721) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30833080861) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30095395987) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54490319955)`. -/
def tailBranch26790 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54490319955) tailBranch25125 tailBranch26789

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch26802 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34037373526) (Tr.node (17179869184, 31079798379) (Tr.node
    (17179869184, 30145706977) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30575927756) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033552883) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 32057750584) (Tr.node (17179869184, 30326632854) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30829650206) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30095372513) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54363128265)`. -/
def tailBranch26803 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54363128265) tailBranch25138 tailBranch26802

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch26815 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34032342995) (Tr.node (17179869184, 31079670351) (Tr.node
    (17179869184, 30145649439) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30574873213) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033551907) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 32038424577) (Tr.node (17179869184, 30325631950) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30825401281) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30095366875) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53815961573)`. -/
def tailBranch26816 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53815961573) tailBranch25151 tailBranch26815

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch26828 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34020014428) (Tr.node (17179869184, 31079668288) (Tr.node
    (17179869184, 30145628365) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30573481681) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033542493) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 32014119823) (Tr.node (17179869184, 30324853922) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30821156224) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30095343434) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53688516837)`. -/
def tailBranch26829 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53688516837) tailBranch25164 tailBranch26828

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch26841 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34014997076) (Tr.node (17179869184, 31079597417) (Tr.node
    (17179869184, 30145625808) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30571707111) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033516005) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31994851574) (Tr.node (17179869184, 30324076376) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30817733517) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30095290047) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53562760162)`. -/
def tailBranch26842 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53562760162) tailBranch25177 tailBranch26841

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch26854 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34009994814) (Tr.node (17179869184, 31079526630) (Tr.node
    (17179869184, 30145623252) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30569933848) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033489529) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31975616067) (Tr.node (17179869184, 30323299312) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30814313920) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30095236686) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53438647411)`. -/
def tailBranch26855 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53438647411) tailBranch25190 tailBranch26854

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch26867 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34005007551) (Tr.node (17179869184, 31079455926) (Tr.node
    (17179869184, 30145621328) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30567732354) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033437389) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31951452875) (Tr.node (17179869184, 30322301328) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30811625680) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30095183350) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53438612564)`. -/
def tailBranch26868 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53438612564) tailBranch25203 tailBranch26867

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch26880 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33992905298) (Tr.node (17179869184, 31079385306) (Tr.node
    (17179869184, 30145618780) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30565961404) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033351004) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31932274605) (Tr.node (17179869184, 30321055145) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30808212986) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30095088046) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53320795053)`. -/
def tailBranch26881 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53320795053) tailBranch25216 tailBranch26880

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch26893 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33970655140) (Tr.node (17179869184, 31079314770) (Tr.node
    (17179869184, 30145616862) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30564191756) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033221815) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31908201944) (Tr.node (17179869184, 30319533588) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30803991057) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30094938737) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 52853490187)`. -/
def tailBranch26894 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 52853490187) tailBranch25229 tailBranch26893

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch26906 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33948471104) (Tr.node (17179869184, 31079244316) (Tr.node
    (17179869184, 30145614945) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30562423409) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033092679) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31884169911) (Tr.node (17179869184, 30318012972) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30799772950) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30094789498) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 52391990500)`. -/
def tailBranch26907 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 52391990500) tailBranch25242 tailBranch26906

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch26919 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33936425413) (Tr.node (17179869184, 31078915306) (Tr.node
    (17179869184, 30145595935) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30561037183) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30032963598) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31865072966) (Tr.node (17179869184, 30316493296) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30794662946) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30094694284) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 51936153529)`. -/
def tailBranch26920 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 51936153529) tailBranch25255 tailBranch26919

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch26932 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33924415307) (Tr.node (17179869184, 31078586684) (Tr.node
    (17179869184, 30145594015) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30559986162) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30032877310) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31846008144) (Tr.node (17179869184, 30315249707) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30788577417) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30094545213) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 51815659838)`. -/
def tailBranch26933 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 51815659838) tailBranch25268 tailBranch26932

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch26945 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33902495230) (Tr.node (17179869184, 31077812014) (Tr.node
    (17179869184, 30145592097) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30558602232) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30032748356) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31831283967) (Tr.node (17179869184, 30313732086) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30782497383) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30094450065) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 51375901540)`. -/
def tailBranch26946 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 51375901540) tailBranch25281 tailBranch26945

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch26958 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33880639530) (Tr.node (17179869184, 31077038254) (Tr.node
    (17179869184, 30145590180) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30557219315) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30032619457) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31816584474) (Tr.node (17179869184, 30312215402) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30776422834) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30094354962) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50941347603)`. -/
def tailBranch26959 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50941347603) tailBranch25294 tailBranch26958

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch26971 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33846078427) (Tr.node (17179869184, 31076709962) (Tr.node
    (17179869184, 30145571251) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30555458918) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30032439442) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31797630679) (Tr.node (17179869184, 30310398190) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30769293482) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30094259904) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50819982877)`. -/
def tailBranch26972 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50819982877) tailBranch25307 tailBranch26971

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch26984 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33811618233) (Tr.node (17179869184, 31076638665) (Tr.node
    (17179869184, 30145517762) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30553276197) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30032199848) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31782973620) (Tr.node (17179869184, 30308883198) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30763228957) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30094206608) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50817983282)`. -/
def tailBranch26985 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50817983282) tailBranch25320 tailBranch26984

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch26997 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33777258359) (Tr.node (17179869184, 31076567450) (Tr.node
    (17179869184, 30145412220) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30551518082) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30032019961) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31772050188) (Tr.node (17179869184, 30307642637) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30758141499) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30094183053) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50754478517)`. -/
def tailBranch26998 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50754478517) tailBranch25333 tailBranch26997

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27010 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33742998224) (Tr.node (17179869184, 31076496319) (Tr.node
    (17179869184, 30145306734) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30549761251) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30031840148) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31761144947) (Tr.node (17179869184, 30306402839) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30753058615) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30094159509) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50691691336)`. -/
def tailBranch27011 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50691691336) tailBranch25346 tailBranch27010

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27023 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33721329082) (Tr.node (17179869184, 31076494916) (Tr.node
    (17179869184, 30145201303) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30548005703) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30031600908) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31753405657) (Tr.node (17179869184, 30305163805) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30747012248) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30094153705) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50690294537)`. -/
def tailBranch27024 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50690294537) tailBranch25359 tailBranch27023

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27036 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33687306763) (Tr.node (17179869184, 31076424139) (Tr.node
    (17179869184, 30145147859) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30546627289) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30031361768) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31748282981) (Tr.node (17179869184, 30303653067) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30741937654) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30094130194) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50688913173)`. -/
def tailBranch27037 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50688913173) tailBranch25372 tailBranch27036

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27049 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33665730679) (Tr.node (17179869184, 31076422765) (Tr.node
    (17179869184, 30145128881) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30544874592) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30031182135) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31743168793) (Tr.node (17179869184, 30301844097) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30737748243) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30094124390) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50631215612)`. -/
def tailBranch27050 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50631215612) tailBranch25385 tailBranch27049

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27062 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33644216506) (Tr.node (17179869184, 31076421392) (Tr.node
    (17179869184, 30145109913) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30543123171) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30031002576) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31738063066) (Tr.node (17179869184, 30300036239) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30733562585) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30094118589) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50574141820)`. -/
def tailBranch27063 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50574141820) tailBranch25398 tailBranch27062

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27075 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33632228599) (Tr.node (17179869184, 31076306525) (Tr.node
    (17179869184, 30145056600) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30541747255) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30030763788) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31732965770) (Tr.node (17179869184, 30298229489) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30728503263) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30094118588) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50318197363)`. -/
def tailBranch27076 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50318197363) tailBranch25411 tailBranch27075

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27088 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33620274894) (Tr.node (17179869184, 31076305129) (Tr.node
    (17179869184, 30144951642) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30540701143) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30030457403) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31729921989) (Tr.node (17179869184, 30296098890) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30722489317) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30094118587) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 49729520818)`. -/
def tailBranch27089 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 49729520818) tailBranch25424 tailBranch27088

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27101 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33608355197) (Tr.node (17179869184, 31076190764) (Tr.node
    (17179869184, 30144777795) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30539655792) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30030075072) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31728401067) (Tr.node (17179869184, 30294294165) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30717438214) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30094112542) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 48682784597)`. -/
def tailBranch27102 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 48682784597) tailBranch25437 tailBranch27101

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27114 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33596469314) (Tr.node (17179869184, 31076076530) (Tr.node
    (17179869184, 30144604040) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30538611201) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30029692901) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31726882645) (Tr.node (17179869184, 30292490545) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30712391619) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30094106500) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 47646895579)`. -/
def tailBranch27115 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 47646895579) tailBranch25450 tailBranch27114

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27127 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33591210641) (Tr.node (17179869184, 31076075088) (Tr.node
    (17179869184, 30144344304) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30537567368) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30029310889) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31726358774) (Tr.node (17179869184, 30290985061) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30708220907) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30094106499) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 47068293000)`. -/
def tailBranch27128 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 47068293000) tailBranch25463 tailBranch27127

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27140 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33589898982) (Tr.node (17179869184, 31076006797) (Tr.node
    (17179869184, 30144084705) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30536806652) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30029004924) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31726311684) (Tr.node (17179869184, 30289183838) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30704841319) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30094100468) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 46495564660)`. -/
def tailBranch27141 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 46495564660) tailBranch25476 tailBranch27140

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27153 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33584684609) (Tr.node (17179869184, 31075938584) (Tr.node
    (17179869184, 30143911144) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30535764553) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30028699086) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31725790721) (Tr.node (17179869184, 30287060783) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30700678768) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30094100467) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45928592482)`. -/
def tailBranch27154 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45928592482) tailBranch25489 tailBranch27153

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27166 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33579484863) (Tr.node (17179869184, 31075870450) (Tr.node
    (17179869184, 30143737674) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30534723209) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30028393375) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31725270609) (Tr.node (17179869184, 30284939026) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30696519919) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30094100466) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45367261911)`. -/
def tailBranch27167 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45367261911) tailBranch25502 tailBranch27166

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27179 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33578169645) (Tr.node (17179869184, 31075558401) (Tr.node
    (17179869184, 30143632850) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30533963769) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30028012098) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31725223034) (Tr.node (17179869184, 30282469874) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30692364764) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30094094749) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45108774239)`. -/
def tailBranch27180 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45108774239) tailBranch25515 tailBranch27179

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27192 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33573013236) (Tr.node (17179869184, 31074826490) (Tr.node
    (17179869184, 30143579427) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30532924150) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30027546990) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31724705792) (Tr.node (17179869184, 30280002230) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30688995197) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30094089034) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45034626924)`. -/
def tailBranch27193 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45034626924) tailBranch25528 tailBranch27192

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27205 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33571698165) (Tr.node (17179869184, 31073499982) (Tr.node
    (17179869184, 30143560218) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30531560952) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30027165996) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31724658016) (Tr.node (17179869184, 30277883946) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30685628619) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30094083322) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45032967219)`. -/
def tailBranch27206 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45032967219) tailBranch25541 tailBranch27205

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27218 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33570386742) (Tr.node (17179869184, 31072174994) (Tr.node
    (17179869184, 30143541018) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30530198738) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30026785161) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31724610319) (Tr.node (17179869184, 30275766953) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30682265024) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30094077612) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45031323397)`. -/
def tailBranch27219 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45031323397) tailBranch25554 tailBranch27218

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27231 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33569078946) (Tr.node (17179869184, 31070851523) (Tr.node
    (17179869184, 30143538884) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30528470277) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30026320705) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31724532263) (Tr.node (17179869184, 30273971907) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30678126765) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30094077612) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44997704789)`. -/
def tailBranch27232 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44997704789) tailBranch25567 tailBranch27231

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27244 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33564021128) (Tr.node (17179869184, 31070121223) (Tr.node
    (17179869184, 30143519718) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30526743062) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30025764416) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31723930770) (Tr.node (17179869184, 30272471924) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30673135217) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30094071663) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44996256144)`. -/
def tailBranch27245 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44996256144) tailBranch25580 tailBranch27244

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27257 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33558977224) (Tr.node (17179869184, 31069391757) (Tr.node
    (17179869184, 30143500563) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30524607275) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30025108102) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31722317537) (Tr.node (17179869184, 30271240218) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30667212179) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30094071663) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44964004112)`. -/
def tailBranch27258 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44964004112) tailBranch25593 tailBranch27257

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27270 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33553947157) (Tr.node (17179869184, 31068663123) (Tr.node
    (17179869184, 30143481417) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30522473026) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30024452060) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31720706904) (Tr.node (17179869184, 30270009261) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30661294371) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30094071662) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44932049338)`. -/
def tailBranch27271 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44932049338) tailBranch25606 tailBranch27270

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27283 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33542837956) (Tr.node (17179869184, 31068350151) (Tr.node
    (17179869184, 30143428348) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30519888217) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30023896383) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31719098863) (Tr.node (17179869184, 30268512353) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30656314456) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30094065992) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44780367088)`. -/
def tailBranch27284 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44780367088) tailBranch25619 tailBranch27283

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27296 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33537821986) (Tr.node (17179869184, 31067623746) (Tr.node
    (17179869184, 30143324489) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30517756728) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30023240928) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31718497546) (Tr.node (17179869184, 30267282737) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30651338930) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30094065992) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44424736831)`. -/
def tailBranch27297 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44424736831) tailBranch25632 tailBranch27296

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27309 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33536494485) (Tr.node (17179869184, 31066313905) (Tr.node
    (17179869184, 30143271454) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30515175975) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30022685672) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31718416670) (Tr.node (17179869184, 30266053867) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30647217520) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30094060333) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44274327414)`. -/
def tailBranch27310 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44274327414) tailBranch25645 tailBranch27309

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27322 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33535170587) (Tr.node (17179869184, 31065005551) (Tr.node
    (17179869184, 30143218446) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30512597074) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30022130645) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31718335924) (Tr.node (17179869184, 30264825743) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30643099737) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30094054676) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44125254987)`. -/
def tailBranch27323 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44125254987) tailBranch25658 tailBranch27322

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27335 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33533850271) (Tr.node (17179869184, 31064280489) (Tr.node
    (17179869184, 30143114813) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30509527437) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30021476089) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31718255307) (Tr.node (17179869184, 30263837800) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30639753085) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30094054676) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 43783261201)`. -/
def tailBranch27336 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 43783261201) tailBranch25671 tailBranch27335

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27348 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33533844459) (Tr.node (17179869184, 31063556248) (Tr.node
    (17179869184, 30143061838) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30506951898) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30020921482) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31718214012) (Tr.node (17179869184, 30262850455) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30637096546) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30094048803) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 43174824277)`. -/
def tailBranch27349 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 43174824277) tailBranch25684 tailBranch27348

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27361 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33532537852) (Tr.node (17179869184, 31063242811) (Tr.node
    (17179869184, 30142958345) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30504378204) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30020458475) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31718134091) (Tr.node (17179869184, 30262076688) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30635049519) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30094025564) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 42836764224)`. -/
def tailBranch27362 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 42836764224) tailBranch25697 tailBranch27361

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27374 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33531234753) (Tr.node (17179869184, 31062929728) (Tr.node
    (17179869184, 30142854906) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30501806354) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30019995659) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31718054298) (Tr.node (17179869184, 30261303390) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30633004288) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30094002335) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 42501606009)`. -/
def tailBranch27375 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 42501606009) tailBranch25710 tailBranch27374

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27387 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33531228088) (Tr.node (17179869184, 31062857087) (Tr.node
    (17179869184, 30142801971) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30498746603) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30019533035) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31718013822) (Tr.node (17179869184, 30260318109) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30631487499) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30093996460) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 42169300240)`. -/
def tailBranch27388 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 42169300240) tailBranch25723 tailBranch27387

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27400 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33530282143) (Tr.node (17179869184, 31062545076) (Tr.node
    (17179869184, 30142698671) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30496178095) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30018979462) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31717973411) (Tr.node (17179869184, 30259545625) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30630419601) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30093990588) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 42020150900)`. -/
def tailBranch27401 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 42020150900) tailBranch25736 tailBranch27400

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27413 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33529338717) (Tr.node (17179869184, 31062472424) (Tr.node
    (17179869184, 30142595424) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30494057263) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30018326868) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31717894856) (Tr.node (17179869184, 30258959871) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30629352638) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30093990587) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41980504147)`. -/
def tailBranch27414 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41980504147) tailBranch25749 tailBranch27413

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27426 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33528397797) (Tr.node (17179869184, 31062399853) (Tr.node
    (17179869184, 30142492232) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30491937945) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30017674544) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31717816426) (Tr.node (17179869184, 30258374470) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30628286606) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30093990586) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41941186417)`. -/
def tailBranch27427 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41941186417) tailBranch25762 tailBranch27426

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27439 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33528392490) (Tr.node (17179869184, 31062089617) (Tr.node
    (17179869184, 30142322222) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30489375601) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30017022489) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31717776812) (Tr.node (17179869184, 30257603624) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30627589108) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30093990585) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41902192292)`. -/
def tailBranch27440 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41902192292) tailBranch25775 tailBranch27439

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27452 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33528387197) (Tr.node (17179869184, 31062017036) (Tr.node
    (17179869184, 30142219107) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30486328936) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30016469710) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31717319015) (Tr.node (17179869184, 30257018825) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30626525290) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30093985039) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41901868767)`. -/
def tailBranch27453 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41901868767) tailBranch25788 tailBranch27452

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27465 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33527464277) (Tr.node (17179869184, 31061944535) (Tr.node
    (17179869184, 30142166206) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30482756833) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30016007943) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31715990344) (Tr.node (17179869184, 30256249027) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30625828721) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30093962577) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41876718170)`. -/
def tailBranch27466 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41876718170) tailBranch25801 tailBranch27465

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27478 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33526543783) (Tr.node (17179869184, 31061872116) (Tr.node
    (17179869184, 30142113333) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30479187272) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30015546366) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31714663761) (Tr.node (17179869184, 30255479693) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30625132759) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30093940125) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41851769587)`. -/
def tailBranch27479 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41851769587) tailBranch25814 tailBranch27478

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27491 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33526539287) (Tr.node (17179869184, 31061564339) (Tr.node
    (17179869184, 30142060487) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30475052154) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30015167488) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31713339258) (Tr.node (17179869184, 30254895742) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30624725672) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30093889449) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41827019801)`. -/
def tailBranch27492 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41827019801) tailBranch25827 tailBranch27491

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27504 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33525355174) (Tr.node (17179869184, 31061491910) (Tr.node
    (17179869184, 30141957679) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30471487280) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30014788766) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31712881308) (Tr.node (17179869184, 30254127453) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30624318938) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30093799257) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41802465666)`. -/
def tailBranch27505 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41802465666) tailBranch25840 tailBranch27504

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41802317817)`. -/
def tailBranch27517 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41802317817) (Tr.node (17179869184, 33525350338) (Tr.node (17179869184,
    31061185174) (Tr.node (17179869184, 30141904866) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30468449644) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30014327829) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31712424074) (Tr.node (17179869184,
    30253149844) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30623625355) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30093709107) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27518 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch27517 tailBranch25853

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41802171118)`. -/
def tailBranch27530 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41802171118) (Tr.node (17179869184, 33525345514) (Tr.node (17179869184,
    31060878780) (Tr.node (17179869184, 30141852081) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30465414163) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30013867082) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31711967553) (Tr.node (17179869184,
    30252172824) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30622932374) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30093618997) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27531 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch27530 tailBranch25866

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41778980782)`. -/
def tailBranch27543 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41778980782) (Tr.node (17179869184, 33524462047) (Tr.node (17179869184,
    31060806251) (Tr.node (17179869184, 30141832736) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30462862419) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30013488763) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31711925444) (Tr.node (17179869184,
    30251196389) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30621877805) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30093478211) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27544 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch27543 tailBranch25879

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41778865018)`. -/
def tailBranch27556 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41778865018) (Tr.node (17179869184, 33524457603) (Tr.node (17179869184,
    31060500888) (Tr.node (17179869184, 30141813401) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30459831599) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30013184696) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31711855860) (Tr.node (17179869184,
    30250220541) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30621185744) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30093337490) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27557 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch27556 tailBranch25892

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41749513580)`. -/
def tailBranch27569 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41749513580) (Tr.node (17179869184, 33524453171) (Tr.node (17179869184,
    31059803242) (Tr.node (17179869184, 30141811044) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30456281281) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30012946727) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31711321027) (Tr.node (17179869184,
    30249011350) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30620779695) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30093247463) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27570 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch27569 tailBranch25905

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41720383665)`. -/
def tailBranch27582 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41720383665) (Tr.node (17179869184, 33524448750) (Tr.node (17179869184,
    31059106370) (Tr.node (17179869184, 30141808687) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30452733477) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30012708856) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31710787025) (Tr.node (17179869184,
    30247802883) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30620373998) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30093157478) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27583 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch27582 tailBranch25918

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27584 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch26751 tailBranch27583

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41720213760)`. -/
def tailBranch27595 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41720213760) (Tr.node (17179869184, 33523588741) (Tr.node (17179869184,
    31057860139) (Tr.node (17179869184, 30141806333) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30449188182) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30012405220) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31709357193) (Tr.node (17179869184,
    30246336724) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30620177882) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30093017002) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27596 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch27595 tailBranch25931

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27597 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch26764 tailBranch27596

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41699975431)`. -/
def tailBranch27608 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41699975431) (Tr.node (17179869184, 33523584673) (Tr.node (17179869184,
    31057164290) (Tr.node (17179869184, 30141803979) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30446164872) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30012027869) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31706603859) (Tr.node (17179869184,
    30244588341) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30619773097) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30092814897) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27609 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch27608 tailBranch25944

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27610 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch26777 tailBranch27609

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41679886464)`. -/
def tailBranch27621 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41679886464) (Tr.node (17179869184, 33522482480) (Tr.node (17179869184,
    31056858892) (Tr.node (17179869184, 30141802242) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30442624968) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30011650671) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31702103325) (Tr.node (17179869184,
    30243123774) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30619577172) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30092540059) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27622 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch27621 tailBranch25957

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27623 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch26790 tailBranch27622

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41659944670)`. -/
def tailBranch27634 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41659944670) (Tr.node (17179869184, 33521383094) (Tr.node (17179869184,
    31056553832) (Tr.node (17179869184, 30141800506) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30439087563) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30011273629) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31697609731) (Tr.node (17179869184,
    30241660084) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30619381415) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30092265347) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27635 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch27634 tailBranch25970

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27636 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch26803 tailBranch27635

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41659854772)`. -/
def tailBranch27647 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41659854772) (Tr.node (17179869184, 33517279116) (Tr.node (17179869184,
    31055861322) (Tr.node (17179869184, 30141783162) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30434994455) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30010815074) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31694864391) (Tr.node (17179869184,
    30240454494) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30619185827) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30092063458) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27648 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch27647 tailBranch25983

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27649 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch26816 tailBranch27648

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41634890113)`. -/
def tailBranch27660 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41634890113) (Tr.node (17179869184, 33508290021) (Tr.node (17179869184,
    31055556593) (Tr.node (17179869184, 30141781424) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30430305992) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30010438308) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31692123272) (Tr.node (17179869184,
    30239249625) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30618783069) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30091789033) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27661 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch27660 tailBranch25996

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27662 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch26829 tailBranch27661

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41542236021)`. -/
def tailBranch27673 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41542236021) (Tr.node (17179869184, 33492563925) (Tr.node (17179869184,
    31055482342) (Tr.node (17179869184, 30141779099) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30426218245) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30010135247) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31687656353) (Tr.node (17179869184,
    30238045474) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30618099667) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30091514733) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27674 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch27673 tailBranch26009

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27675 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch26842 tailBranch27674

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41450241394)`. -/
def tailBranch27686 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41450241394) (Tr.node (17179869184, 33476877491) (Tr.node (17179869184,
    31055408174) (Tr.node (17179869184, 30141776775) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30422133375) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30009832310) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31683196280) (Tr.node (17179869184,
    30236842042) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30617416852) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30091240558) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27687 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch27686 tailBranch26022

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27688 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch26855 tailBranch27687

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41425154676)`. -/
def tailBranch27699 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41425154676) (Tr.node (17179869184, 33467927060) (Tr.node (17179869184,
    31055334086) (Tr.node (17179869184, 30141757743) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30418051379) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30009456070) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31676605189) (Tr.node (17179869184,
    30235383356) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30617014712) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30090882975) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27700 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch27699 tailBranch26035

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27701 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch26868 tailBranch27700

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41424914378)`. -/
def tailBranch27712 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41424914378) (Tr.node (17179869184, 33452338459) (Tr.node (17179869184,
    31055031708) (Tr.node (17179869184, 30141755418) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30413972253) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30009153353) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31667476680) (Tr.node (17179869184,
    30234181213) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30616333340) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30090431013) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27713 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch27712 tailBranch26048

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27714 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch26881 tailBranch27713

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41409190848)`. -/
def tailBranch27725 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41409190848) (Tr.node (17179869184, 33443418484) (Tr.node (17179869184,
    31054957617) (Tr.node (17179869184, 30141753093) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30410449608) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30008777451) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31660902133) (Tr.node (17179869184,
    30233210559) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30615931680) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30089873735) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27726 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch27725 tailBranch26061

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27727 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch26894 tailBranch27726

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41393576131)`. -/
def tailBranch27738 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41393576131) (Tr.node (17179869184, 33434520781) (Tr.node (17179869184,
    31054883608) (Tr.node (17179869184, 30141750769) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30406929435) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30008401704) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31654337600) (Tr.node (17179869184,
    30232240483) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30615530365) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30089316710) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27739 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch27738 tailBranch26074

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27740 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch26907 tailBranch27739

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41324686109)`. -/
def tailBranch27751 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41324686109) (Tr.node (17179869184, 33430401233) (Tr.node (17179869184,
    31054582889) (Tr.node (17179869184, 30141749064) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30403411732) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30008099300) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31647783051) (Tr.node (17179869184,
    30231270984) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30615334664) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30088865276) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27752 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch27751 tailBranch26087

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27753 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch26920 tailBranch27752

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41166203321)`. -/
def tailBranch27764 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41166203321) (Tr.node (17179869184, 33429232313) (Tr.node (17179869184,
    31053903738) (Tr.node (17179869184, 30141731983) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30400407609) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30007797020) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31638722455) (Tr.node (17179869184,
    30230302062) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30615139130) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30088308810) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27765 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch27764 tailBranch26100

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27766 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch26933 tailBranch27765

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41008795001)`. -/
def tailBranch27777 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41008795001) (Tr.node (17179869184, 33425142671) (Tr.node (17179869184,
    31053603345) (Tr.node (17179869184, 30141683581) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30397875926) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30007421796) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31626760449) (Tr.node (17179869184,
    30229333715) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30614739254) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30087636448) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27778 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch27777 tailBranch26113

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27779 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch26946 tailBranch27778

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40852446677)`. -/
def tailBranch27790 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40852446677) (Tr.node (17179869184, 33421063140) (Tr.node (17179869184,
    31053303281) (Tr.node (17179869184, 30141635204) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30395346015) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30007046724) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31614816553) (Tr.node (17179869184,
    30228365942) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30614339719) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30086964391) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27791 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch27790 tailBranch26126

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27792 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch26959 tailBranch27791

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40783983280)`. -/
def tailBranch27803 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40783983280) (Tr.node (17179869184, 33416993669) (Tr.node (17179869184,
    31052627338) (Tr.node (17179869184, 30141539662) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30393246985) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30006744757) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31599589773) (Tr.node (17179869184,
    30227603508) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30613664552) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30086292641) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27804 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch27803 tailBranch26139

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27805 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch26972 tailBranch27804

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40715974792)`. -/
def tailBranch27816 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40715974792) (Tr.node (17179869184, 33415821275) (Tr.node (17179869184,
    31051952131) (Tr.node (17179869184, 30141381134) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30390720925) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30006370022) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31587677259) (Tr.node (17179869184,
    30226637012) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30613265493) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30085737036) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27817 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch27816 tailBranch26152

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27818 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch26985 tailBranch27817

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40699045548)`. -/
def tailBranch27829 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40699045548) (Tr.node (17179869184, 33411780977) (Tr.node (17179869184,
    31051652392) (Tr.node (17179869184, 30141143846) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30388196630) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30006068273) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31572501634) (Tr.node (17179869184,
    30225875367) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30612866774) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30085065952) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27830 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch27829 tailBranch26165

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27831 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch26998 tailBranch27830

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40682227316)`. -/
def tailBranch27842 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40682227316) (Tr.node (17179869184, 33407750569) (Tr.node (17179869184,
    31051352979) (Tr.node (17179869184, 30140906680) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30385674096) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30005766647) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31557348848) (Tr.node (17179869184,
    30225114173) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30612468394) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30084395172) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27843 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch27842 tailBranch26178

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27844 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch27011 tailBranch27843

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40665518650)`. -/
def tailBranch27855 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40665518650) (Tr.node (17179869184, 33406576970) (Tr.node (17179869184,
    31050680944) (Tr.node (17179869184, 30140575131) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30383580070) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30005465144) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31538561302) (Tr.node (17179869184,
    30224533056) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30612273025) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30083598254) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27856 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch27855 tailBranch26191

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27857 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch27024 tailBranch27856

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40665510789)`. -/
def tailBranch27868 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40665510789) (Tr.node (17179869184, 33406550215) (Tr.node (17179869184,
    31049488970) (Tr.node (17179869184, 30140338164) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30381874177) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30005228577) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31519801944) (Tr.node (17179869184,
    30223952283) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30611875523) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30082928029) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27869 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch27868 tailBranch26204

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27870 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch27037 tailBranch27869

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40649224561)`. -/
def tailBranch27881 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40649224561) (Tr.node (17179869184, 33405387139) (Tr.node (17179869184,
    31047630696) (Tr.node (17179869184, 30140179861) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30380516212) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30004927347) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31504706915) (Tr.node (17179869184,
    30223526973) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30611478358) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30082373435) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27882 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch27881 tailBranch26217

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27883 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch27050 tailBranch27882

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40633042400)`. -/
def tailBranch27894 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40633042400) (Tr.node (17179869184, 33404226882) (Tr.node (17179869184,
    31045774432) (Tr.node (17179869184, 30140021639) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30379159191) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30004626239) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31489634466) (Tr.node (17179869184,
    30223101914) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30611081529) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30081819093) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27895 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch27894 tailBranch26230

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27896 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch27063 tailBranch27895

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40633023417)`. -/
def tailBranch27907 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40633023417) (Tr.node (17179869184, 33400289430) (Tr.node (17179869184,
    31043920174) (Tr.node (17179869184, 30139926151) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30377457368) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30004389911) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31477809958) (Tr.node (17179869184,
    30222522367) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30610413030) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30081265003) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27908 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch27907 tailBranch26243

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27909 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch27076 tailBranch27908

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40617240155)`. -/
def tailBranch27920 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40617240155) (Tr.node (17179869184, 33396361476) (Tr.node (17179869184,
    31041257871) (Tr.node (17179869184, 30139830712) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30375372311) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30004210483) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31462787564) (Tr.node (17179869184,
    30221943162) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30609403053) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30080596156) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27921 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch27920 tailBranch26256

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27922 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch27089 tailBranch27921

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40557026794)`. -/
def tailBranch27933 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40557026794) (Tr.node (17179869184, 33388058916) (Tr.node (17179869184,
    31038598438) (Tr.node (17179869184, 30139782166) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30373672598) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30004080093) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31450993776) (Tr.node (17179869184,
    30221186012) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30608393929) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30080042518) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27934 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch27933 tailBranch26269

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 41702404677)`. -/
def tailBranch27935 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 41702404677) tailBranch27102 tailBranch27934

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40497188596)`. -/
def tailBranch27946 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40497188596) (Tr.node (17179869184, 33379776290) (Tr.node (17179869184,
    31035941870) (Tr.node (17179869184, 30139733645) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30371974066) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30003949757) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31439217526) (Tr.node (17179869184,
    30220429309) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30607385658) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30079489130) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27947 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch27946 tailBranch26282

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 38177924936)`. -/
def tailBranch27948 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 38177924936) tailBranch27115 tailBranch27947

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40366305594)`. -/
def tailBranch27959 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40366305594) (Tr.node (17179869184, 33365563958) (Tr.node (17179869184,
    31034093219) (Tr.node (17179869184, 30139685149) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30369893907) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30003770590) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31424272116) (Tr.node (17179869184,
    30219471356) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30605967904) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30078935993) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27960 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch27959 tailBranch26295

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 37264160492)`. -/
def tailBranch27961 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 37264160492) tailBranch27128 tailBranch27960

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40236228031)`. -/
def tailBranch27972 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40236228031) (Tr.node (17179869184, 33357308624) (Tr.node (17179869184,
    31031443303) (Tr.node (17179869184, 30139589989) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30368197478) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30003591495) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31412526345) (Tr.node (17179869184,
    30218288731) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30604961016) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30078268520) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27973 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch27972 tailBranch26308

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 37256474546)`. -/
def tailBranch27974 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 37256474546) tailBranch27141 tailBranch27973

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40176788700)`. -/
def tailBranch27985 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40176788700) (Tr.node (17179869184, 33353385190) (Tr.node (17179869184,
    31028796232) (Tr.node (17179869184, 30139541523) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30366845237) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30003355914) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31400797962) (Tr.node (17179869184,
    30216858093) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30603546024) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30077715834) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27986 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch27985 tailBranch26321

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 36721125082)`. -/
def tailBranch27987 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 36721125082) tailBranch27154 tailBranch27986

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40117710704)`. -/
def tailBranch27998 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40117710704) (Tr.node (17179869184, 33349471087) (Tr.node (17179869184,
    31026152000) (Tr.node (17179869184, 30139493081) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30365493933) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30003120427) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31389086916) (Tr.node (17179869184,
    30215428296) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30602132222) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30077163397) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch27999 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch27998 tailBranch26334

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 36200444588)`. -/
def tailBranch28000 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 36200444588) tailBranch27167 tailBranch27999

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch28001 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch28000 tailBranch27584

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40101156232)`. -/
def tailBranch28011 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40101156232) (Tr.node (17179869184, 33348275632) (Tr.node (17179869184,
    31022569011) (Tr.node (17179869184, 30139398123) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30364143563) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30002941508) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31374244597) (Tr.node (17179869184,
    30213999339) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30601127245) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30076714744) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch28012 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch28011 tailBranch26347

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 36198758414)`. -/
def tailBranch28013 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 36198758414) tailBranch27180 tailBranch28012

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch28014 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch28013 tailBranch27597

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40043117265)`. -/
def tailBranch28024 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40043117265) (Tr.node (17179869184, 33344388300) (Tr.node (17179869184,
    31017907401) (Tr.node (17179869184, 30139349711) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30363097187) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30002811361) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31355911345) (Tr.node (17179869184,
    30212299763) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30600460980) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30076266294) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch28025 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch28024 tailBranch26360

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 35732226025)`. -/
def tailBranch28026 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 35732226025) tailBranch27193 tailBranch28025

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch28027 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch28026 tailBranch27610

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40026588004)`. -/
def tailBranch28037 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40026588004) (Tr.node (17179869184, 33340510147) (Tr.node (17179869184,
    31014330992) (Tr.node (17179869184, 30139254877) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30362315753) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30002722211) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31341107820) (Tr.node (17179869184,
    30210872332) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30600063667) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30075714704) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch28038 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch28037 tailBranch26373

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 67708721175)`. -/
def tailBranch28039 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 67708721175) tailBranch27206 tailBranch28038

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch28040 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch28039 tailBranch27623

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40010156840)`. -/
def tailBranch28050 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40010156840) (Tr.node (17179869184, 33336641130) (Tr.node (17179869184,
    31010758401) (Tr.node (17179869184, 30139160091) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30361534858) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30002633097) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31326326049) (Tr.node (17179869184,
    30209445738) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30599666687) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30075163362) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch28051 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch28050 tailBranch26386

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 64045733940)`. -/
def tailBranch28052 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 64045733940) tailBranch27219 tailBranch28051

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch28053 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch28052 tailBranch27636

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39993822616)`. -/
def tailBranch28063 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39993822616) (Tr.node (17179869184, 33332781206) (Tr.node (17179869184,
    31008123646) (Tr.node (17179869184, 30139003561) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30360754502) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30002503144) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31314679295) (Tr.node (17179869184,
    30207749483) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30599002604) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30074498428) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch28064 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch28063 tailBranch26399

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 63090765716)`. -/
def tailBranch28065 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 63090765716) tailBranch27232 tailBranch28064

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch28066 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch28065 tailBranch27649

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39993471332)`. -/
def tailBranch28076 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39993471332) (Tr.node (17179869184, 33331581828) (Tr.node (17179869184,
    31006282673) (Tr.node (17179869184, 30138847110) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30359974684) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30002414087) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31299945668) (Tr.node (17179869184,
    30206324410) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30598003698) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30073709385) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch28077 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch28076 tailBranch26412

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 63083626260)`. -/
def tailBranch28078 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 63083626260) tailBranch27245 tailBranch28077

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch28079 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch28078 tailBranch27662

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39993122096)`. -/
def tailBranch28089 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39993122096) (Tr.node (17179869184, 33327747910) (Tr.node (17179869184,
    31003654443) (Tr.node (17179869184, 30138613678) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30359420019) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30002325067) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31281773356) (Tr.node (17179869184,
    30205146637) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30597340474) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30072785746) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch28090 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch28089 tailBranch26425

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 62495028173)`. -/
def tailBranch28091 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 62495028173) tailBranch27258 tailBranch28090

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch28092 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch28091 tailBranch27675

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39992774885)`. -/
def tailBranch28102 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39992774885) (Tr.node (17179869184, 33323922939) (Tr.node (17179869184,
    31001029008) (Tr.node (17179869184, 30138380364) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30358865737) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30002236082) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31263627592) (Tr.node (17179869184,
    30203969553) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30596677804) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30071862524) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch28103 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch28102 tailBranch26438

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 61919658134)`. -/
def tailBranch28104 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 61919658134) tailBranch27271 tailBranch28103

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch28105 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch28104 tailBranch27688

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39985154378)`. -/
def tailBranch28115 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39985154378) (Tr.node (17179869184, 33322723151) (Tr.node (17179869184,
    30999192376) (Tr.node (17179869184, 30138224082) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30358497872) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30002106393) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31248948902) (Tr.node (17179869184,
    30202547282) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30596015688) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30071074430) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch28116 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch28115 tailBranch26451

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 61356934621)`. -/
def tailBranch28117 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 61356934621) tailBranch27284 tailBranch28116

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch28118 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch28117 tailBranch27701

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39948286605)`. -/
def tailBranch28128 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39948286605) (Tr.node (17179869184, 33322666058) (Tr.node (17179869184,
    30998002771) (Tr.node (17179869184, 30137991048) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30357944493) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30002017465) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31234291593) (Tr.node (17179869184,
    30201125843) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30595619531) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30070410670) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch28129 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch28128 tailBranch26464

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 61356199286)`. -/
def tailBranch28130 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 61356199286) tailBranch27297 tailBranch28129

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch28131 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch28130 tailBranch27714

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39911628905)`. -/
def tailBranch28141 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39911628905) (Tr.node (17179869184, 33322289677) (Tr.node (17179869184,
    30996170789) (Tr.node (17179869184, 30137666084) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30357577019) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001961608) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31222716910) (Tr.node (17179869184,
    30199950549) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30595421131) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30069747209) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch28142 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch28141 tailBranch26477

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 60840684598)`. -/
def tailBranch28143 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 60840684598) tailBranch27310 tailBranch28142

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 67016459577)`. -/
def tailBranch28144 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 67016459577) tailBranch28143 tailBranch27727

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39875178899)`. -/
def tailBranch28154 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39875178899) (Tr.node (17179869184, 33321914165) (Tr.node (17179869184,
    30994340747) (Tr.node (17179869184, 30137341284) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30357209797) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001905773) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31211159038) (Tr.node (17179869184,
    30198775942) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30595222896) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30069084046) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch28155 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch28154 tailBranch26490

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 60335799840)`. -/
def tailBranch28156 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 60335799840) tailBranch27323 tailBranch28155

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 60507100976)`. -/
def tailBranch28157 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 60507100976) tailBranch28156 tailBranch27740

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39867422529)`. -/
def tailBranch28167 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39867422529) (Tr.node (17179869184, 33319787380) (Tr.node (17179869184,
    30992512641) (Tr.node (17179869184, 30136909534) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30356657837) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001875317) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31202305316) (Tr.node (17179869184,
    30197823596) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30594828113) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30068421181) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch28168 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch28167 tailBranch26503

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 59841115476)`. -/
def tailBranch28169 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 59841115476) tailBranch27336 tailBranch28168

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 60500995781)`. -/
def tailBranch28170 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 60500995781) tailBranch28169 tailBranch27753

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39867236843)`. -/
def tailBranch28180 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39867236843) (Tr.node (17179869184, 33314497303) (Tr.node (17179869184,
    30991326247) (Tr.node (17179869184, 30136585013) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30356106255) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001819539) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31195789645) (Tr.node (17179869184,
    30197070004) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30594630072) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30067635089) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch28181 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch28180 tailBranch26516

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 59356227488)`. -/
def tailBranch28182 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 59356227488) tailBranch27349 tailBranch28181

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 60495220763)`. -/
def tailBranch28183 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 60495220763) tailBranch28182 tailBranch27766

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39859665570)`. -/
def tailBranch28193 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39859665570) (Tr.node (17179869184, 33304651422) (Tr.node (17179869184,
    30990642460) (Tr.node (17179869184, 30136260658) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30355739560) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001789100) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31186965145) (Tr.node (17179869184,
    30196316851) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30594561417) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30066715394) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch28194 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch28193 tailBranch26529

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 59355307223)`. -/
def tailBranch28195 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 59355307223) tailBranch27362 tailBranch28194

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 56655513447)`. -/
def tailBranch28196 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 56655513447) tailBranch28195 tailBranch27779

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39852136244)`. -/
def tailBranch28206 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39852136244) (Tr.node (17179869184, 33294828098) (Tr.node (17179869184,
    30989959394) (Tr.node (17179869184, 30135936467) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30355373117) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001758672) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31178153388) (Tr.node (17179869184,
    30195564136) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30594492818) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30065796113) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch28207 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch28206 tailBranch26542

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 59354404487)`. -/
def tailBranch28208 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 59354404487) tailBranch27375 tailBranch28207

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 53003185156)`. -/
def tailBranch28209 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 53003185156) tailBranch28208 tailBranch27792

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch28210 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch28209 tailBranch28001

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39817736109)`. -/
def tailBranch28219 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39817736109) (Tr.node (17179869184, 33289556689) (Tr.node (17179869184,
    30988777947) (Tr.node (17179869184, 30135703961) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30354822945) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001702985) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31169354337) (Tr.node (17179869184,
    30194986355) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30594486506) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30064733015) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch28220 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch28219 tailBranch26555

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 58929135870)`. -/
def tailBranch28221 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 58929135870) tailBranch27388 tailBranch28220

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 52990200922)`. -/
def tailBranch28222 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 52990200922) tailBranch28221 tailBranch27805

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch28223 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch28222 tailBranch28014

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39737595750)`. -/
def tailBranch28232 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39737595750) (Tr.node (17179869184, 33279790070) (Tr.node (17179869184,
    30987597742) (Tr.node (17179869184, 30135380149) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30354456890) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001614491) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31162866971) (Tr.node (17179869184,
    30194560242) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30594480199) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30063814495) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch28233 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch28232 tailBranch26568

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 58511670788)`. -/
def tailBranch28234 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 58511670788) tailBranch27401 tailBranch28233

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 50669042356)`. -/
def tailBranch28235 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 50669042356) tailBranch28234 tailBranch27818

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch28236 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch28235 tailBranch28027

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39703372985)`. -/
def tailBranch28245 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39703372985) (Tr.node (17179869184, 33264182941) (Tr.node (17179869184,
    30985786349) (Tr.node (17179869184, 30135056500) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30354237396) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001558837) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31158334557) (Tr.node (17179869184,
    30194134377) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30594469689) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30062752417) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch28246 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch28245 tailBranch26581

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 58509024506)`. -/
def tailBranch28247 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 58509024506) tailBranch27414 tailBranch28246

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 50667487166)`. -/
def tailBranch28248 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 50667487166) tailBranch28247 tailBranch27831

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 110219816452)`. -/
def tailBranch28249 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 110219816452) tailBranch28248 tailBranch28040

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39669335710)`. -/
def tailBranch28258 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39669335710) (Tr.node (17179869184, 33248611244) (Tr.node (17179869184,
    30983976858) (Tr.node (17179869184, 30134733015) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30354018052) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001503205) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31153808650) (Tr.node (17179869184,
    30193708760) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30594459188) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30061690815) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch28259 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch28258 tailBranch26594

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 58506425063)`. -/
def tailBranch28260 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 58506425063) tailBranch27427 tailBranch28259

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 50665995471)`. -/
def tailBranch28261 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 50665995471) tailBranch28260 tailBranch27844

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 109908892417)`. -/
def tailBranch28262 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 109908892417) tailBranch28261 tailBranch28053

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39661549026)`. -/
def tailBranch28271 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39661549026) (Tr.node (17179869184, 33233074816) (Tr.node (17179869184,
    30982799184) (Tr.node (17179869184, 30134303473) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30353652971) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001472796) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31150879658) (Tr.node (17179869184,
    30193132604) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30594452944) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30060773405) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch28272 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch28271 tailBranch26607

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 58248709796)`. -/
def tailBranch28273 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 58248709796) tailBranch27440 tailBranch28272

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 50664562289)`. -/
def tailBranch28274 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 50664562289) tailBranch28273 tailBranch27857

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 109630761389)`. -/
def tailBranch28275 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 109630761389) tailBranch28274 tailBranch28066

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39628064923)`. -/
def tailBranch28284 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39628064923) (Tr.node (17179869184, 33210438793) (Tr.node (17179869184,
    30981622743) (Tr.node (17179869184, 30133980265) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30353105501) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001460038) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31149198404) (Tr.node (17179869184,
    30192707400) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30594446705) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30059712819) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch28285 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch28284 tailBranch26620

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 57152162210)`. -/
def tailBranch28286 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 57152162210) tailBranch27453 tailBranch28285

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 49133022635)`. -/
def tailBranch28287 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 49133022635) tailBranch28286 tailBranch27870

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 86923850639)`. -/
def tailBranch28288 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 86923850639) tailBranch28287 tailBranch28079

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39620272119)`. -/
def tailBranch28297 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39620272119) (Tr.node (17179869184, 33179412200) (Tr.node (17179869184,
    30979820390) (Tr.node (17179869184, 30133748211) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30352558404) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001457379) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31148418680) (Tr.node (17179869184,
    30192132006) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30594436291) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30058796168) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch28298 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch28297 tailBranch26633

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 56893903635)`. -/
def tailBranch28299 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 56893903635) tailBranch27466 tailBranch28298

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 47657187841)`. -/
def tailBranch28300 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 47657187841) tailBranch28299 tailBranch27883

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 86923376067)`. -/
def tailBranch28301 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 86923376067) tailBranch28300 tailBranch28092

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39612520656)`. -/
def tailBranch28310 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39612520656) (Tr.node (17179869184, 33148455408) (Tr.node (17179869184,
    30978019920) (Tr.node (17179869184, 30133516274) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30352011679) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001454721) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31147640070) (Tr.node (17179869184,
    30191556947) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30594425886) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30057879927) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch28311 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch28310 tailBranch26646

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 56639913992)`. -/
def tailBranch28312 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 56639913992) tailBranch27479 tailBranch28311

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 46233147546)`. -/
def tailBranch28313 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 46233147546) tailBranch28312 tailBranch27896

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 86922939503)`. -/
def tailBranch28314 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 86922939503) tailBranch28313 tailBranch28105

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(68719476736, 98112967458)`. -/
def tailBranch28315 : Tr (ℕ × ℕ) :=
  Tr.node (68719476736, 98112967458) tailBranch28314 tailBranch28210

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39604810097)`. -/
def tailBranch28323 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39604810097) (Tr.node (17179869184, 33125937026) (Tr.node (17179869184,
    30976845997) (Tr.node (17179869184, 30133193654) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30351246686) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001452064) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31145969047) (Tr.node (17179869184,
    30190982220) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30594419709) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30057096897) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch28324 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch28323 tailBranch26659

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 56639893876)`. -/
def tailBranch28325 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 56639893876) tailBranch27492 tailBranch28324

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 46225086814)`. -/
def tailBranch28326 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 46225086814) tailBranch28325 tailBranch27909

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 74016607389)`. -/
def tailBranch28327 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 74016607389) tailBranch28326 tailBranch28118

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(68719476736, 95165047638)`. -/
def tailBranch28328 : Tr (ℕ × ℕ) :=
  Tr.node (68719476736, 95165047638) tailBranch28327 tailBranch28223

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39572561351)`. -/
def tailBranch28336 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39572561351) (Tr.node (17179869184, 33110488313) (Tr.node (17179869184,
    30975050005) (Tr.node (17179869184, 30132765539) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30350482212) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001439343) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31144300402) (Tr.node (17179869184,
    30190557760) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30594409351) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30056436515) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch28337 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch28336 tailBranch26672

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 56401969326)`. -/
def tailBranch28338 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 56401969326) tailBranch27505 tailBranch28337

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 45338791172)`. -/
def tailBranch28339 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 45338791172) tailBranch28338 tailBranch27922

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 73946059550)`. -/
def tailBranch28340 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 73946059550) tailBranch28339 tailBranch28131

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 110572313052)`. -/
def tailBranch28341 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 110572313052) tailBranch28340 tailBranch28236

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39499450992)`. -/
def tailBranch28349 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39499450992) (Tr.node (17179869184, 33100758570) (Tr.node (17179869184,
    30972501897) (Tr.node (17179869184, 30132217157) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30349936330) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001436685) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31143523055) (Tr.node (17179869184,
    30190260704) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30594399001) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30055888244) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 56167791775)`. -/
def tailBranch28350 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 56167791775) tailBranch28349 tailBranch26685

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch28351 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch28350 tailBranch27518

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch28352 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch27935 tailBranch28351

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch28353 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch28144 tailBranch28352

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch28354 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch28249 tailBranch28353

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39426720428)`. -/
def tailBranch28362 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39426720428) (Tr.node (17179869184, 33091050522) (Tr.node (17179869184,
    30969956441) (Tr.node (17179869184, 30131669052) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30349390819) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001434029) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31142746812) (Tr.node (17179869184,
    30189963820) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30594388660) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30055340218) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 55937245030)`. -/
def tailBranch28363 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 55937245030) tailBranch28362 tailBranch26698

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch28364 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch28363 tailBranch27531

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch28365 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch27948 tailBranch28364

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch28366 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch28157 tailBranch28365

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch28367 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch28262 tailBranch28366

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch28368 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch28315 tailBranch28367

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39297944429)`. -/
def tailBranch28375 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39297944429) (Tr.node (17179869184, 33075732997) (Tr.node (17179869184,
    30967413633) (Tr.node (17179869184, 30130986095) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30348628223) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001433937) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31141088249) (Tr.node (17179869184,
    30189540256) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30594382574) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30054792436) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 55062831137)`. -/
def tailBranch28376 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 55062831137) tailBranch28375 tailBranch26711

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch28377 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch28376 tailBranch27544

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch28378 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch27961 tailBranch28377

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch28379 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch28170 tailBranch28378

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch28380 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch28275 tailBranch28379

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(274877906944, 444918075802)`. -/
def tailBranch28381 : Tr (ℕ × ℕ) :=
  Tr.node (274877906944, 444918075802) tailBranch28328 tailBranch28380

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39225713605)`. -/
def tailBranch28388 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39225713605) (Tr.node (17179869184, 33060449472) (Tr.node (17179869184,
    30965622966) (Tr.node (17179869184, 30130438478) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30348083317) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001428937) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31140313188) (Tr.node (17179869184,
    30188967748) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30594372280) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30054346082) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54832648480)`. -/
def tailBranch28389 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54832648480) tailBranch28388 tailBranch26724

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch28390 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch28389 tailBranch27557

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch28391 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch27974 tailBranch28390

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch28392 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch28183 tailBranch28391

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch28393 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch28288 tailBranch28392

end TernaryGoldbach.MinorArcs.G2TailNum
