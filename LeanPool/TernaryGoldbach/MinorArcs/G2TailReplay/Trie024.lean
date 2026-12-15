/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Trie022
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Trie023
public import LeanPool.TernaryGoldbach.MinorArcs.T2Kernel

/-! # Shared branches of the rounded tail weights -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.G2TailNum

open TernaryGoldbach.MinorArcs.T2K (Tr)

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34111213540)`. -/
def tailBranch96553 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34111213540) (Tr.node (17179869184, 31081961413) (Tr.node (17179869184,
    30146040423) (Tr.node (17179869184, 29602563972) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503254359) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29844916883) (Tr.node (17179869184, 29469708042) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29530703711) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30584184795) (Tr.node (17179869184, 29666508699) (Tr.node (17179869184, 29452705457) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520056479) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30033578606) (Tr.node (17179869184, 29490746271) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554754429) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96554 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96553 tailBranch92969

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96555 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch94762 tailBranch96554

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 58248709796)`. -/
def tailBranch96556 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 58248709796) tailBranch95659 tailBranch96555

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 50664562289)`. -/
def tailBranch96557 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 50664562289) tailBranch96556 tailBranch96108

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34108583058)`. -/
def tailBranch96567 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34108583058) (Tr.node (17179869184, 31081882810) (Tr.node (17179869184,
    30146038322) (Tr.node (17179869184, 29602510746) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503253986) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29844177219) (Tr.node (17179869184, 29469641189) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29530550625) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30584118531) (Tr.node (17179869184, 29666116954) (Tr.node (17179869184, 29452649255) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519994084) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30033577606) (Tr.node (17179869184, 29490717055) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554691640) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96568 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96567 tailBranch92983

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96569 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch94776 tailBranch96568

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 57152162210)`. -/
def tailBranch96570 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 57152162210) tailBranch95673 tailBranch96569

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 49133022635)`. -/
def tailBranch96571 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 49133022635) tailBranch96570 tailBranch96122

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34105960913)`. -/
def tailBranch96581 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34105960913) (Tr.node (17179869184, 31081881169) (Tr.node (17179869184,
    30146035825) (Tr.node (17179869184, 29602471009) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503253979) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29843437813) (Tr.node (17179869184, 29469567396) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29530397570) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30583947958) (Tr.node (17179869184, 29665675386) (Tr.node (17179869184, 29452587334) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519921826) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30033576396) (Tr.node (17179869184, 29490692651) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554641236) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96582 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96581 tailBranch92997

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96583 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch94790 tailBranch96582

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 56893903635)`. -/
def tailBranch96584 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 56893903635) tailBranch95687 tailBranch96583

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 47657187841)`. -/
def tailBranch96585 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 47657187841) tailBranch96584 tailBranch96136

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34103347053)`. -/
def tailBranch96595 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34103347053) (Tr.node (17179869184, 31081879530) (Tr.node (17179869184,
    30146033330) (Tr.node (17179869184, 29602431282) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503253972) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29842698664) (Tr.node (17179869184, 29469493613) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29530244545) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30583777513) (Tr.node (17179869184, 29665233949) (Tr.node (17179869184, 29452525421) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519849581) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30033575186) (Tr.node (17179869184, 29490668251) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554590843) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96596 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96595 tailBranch93011

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96597 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch94804 tailBranch96596

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 56639913992)`. -/
def tailBranch96598 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 56639913992) tailBranch95701 tailBranch96597

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 46233147546)`. -/
def tailBranch96599 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 46233147546) tailBranch96598 tailBranch96150

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 86922939503)`. -/
def tailBranch96600 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 86922939503) tailBranch96599 tailBranch96375

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34094556443)`. -/
def tailBranch96609 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34094556443) (Tr.node (17179869184, 31081749929) (Tr.node (17179869184,
    30146012138) (Tr.node (17179869184, 29602403065) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503253965) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29841872338) (Tr.node (17179869184, 29469426787) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29530091552) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30583607195) (Tr.node (17179869184, 29664842522) (Tr.node (17179869184, 29452469241) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519787217) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30033574190) (Tr.node (17179869184, 29490639050) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554551467) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96610 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96609 tailBranch93025

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96611 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch94818 tailBranch96610

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 56639893876)`. -/
def tailBranch96612 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 56639893876) tailBranch95715 tailBranch96611

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 46225086814)`. -/
def tailBranch96613 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 46225086814) tailBranch96612 tailBranch96164

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 74016607389)`. -/
def tailBranch96614 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 74016607389) tailBranch96613 tailBranch96389

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34076027069)`. -/
def tailBranch96623 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34076027069) (Tr.node (17179869184, 31081289229) (Tr.node (17179869184,
    30145990957) (Tr.node (17179869184, 29602384389) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503253957) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29841133673) (Tr.node (17179869184, 29469353026) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29529955364) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30583540949) (Tr.node (17179869184, 29664401360) (Tr.node (17179869184, 29452418512) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519715001) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30033573195) (Tr.node (17179869184, 29490609853) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554521746) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96624 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96623 tailBranch93039

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96625 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch94832 tailBranch96624

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 56401969326)`. -/
def tailBranch96626 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 56401969326) tailBranch95729 tailBranch96625

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 45338791172)`. -/
def tailBranch96627 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 45338791172) tailBranch96626 tailBranch96178

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 73946059550)`. -/
def tailBranch96628 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 73946059550) tailBranch96627 tailBranch96403

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34067266596)`. -/
def tailBranch96637 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34067266596) (Tr.node (17179869184, 31081159664) (Tr.node (17179869184,
    30145988455) (Tr.node (17179869184, 29602373289) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503253763) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29840307953) (Tr.node (17179869184, 29469279276) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29529802437) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30583370980) (Tr.node (17179869184, 29664010149) (Tr.node (17179869184, 29452372956) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519642798) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30033572201) (Tr.node (17179869184, 29490585463) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554500322) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96638 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96637 tailBranch93053

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 56167791775)`. -/
def tailBranch96639 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 56167791775) tailBranch94846 tailBranch96638

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96640 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96639 tailBranch95743

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96641 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96192 tailBranch96640

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96642 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96417 tailBranch96641

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34058533458)`. -/
def tailBranch96651 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34058533458) (Tr.node (17179869184, 31081030254) (Tr.node (17179869184,
    30145985955) (Tr.node (17179869184, 29602362192) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503253569) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29839482519) (Tr.node (17179869184, 29469205537) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29529649540) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30583201137) (Tr.node (17179869184, 29663619053) (Tr.node (17179869184, 29452327405) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519570608) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30033571207) (Tr.node (17179869184, 29490561076) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554478902) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96652 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96651 tailBranch93067

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 55937245030)`. -/
def tailBranch96653 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 55937245030) tailBranch94860 tailBranch96652

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96654 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96653 tailBranch95757

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96655 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96206 tailBranch96654

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96656 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96431 tailBranch96655

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34055892693)`. -/
def tailBranch96665 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34055892693) (Tr.node (17179869184, 31080901000) (Tr.node (17179869184,
    30145964838) (Tr.node (17179869184, 29602343535) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503253562) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29838744564) (Tr.node (17179869184, 29469124527) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29529513428) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30582880091) (Tr.node (17179869184, 29663228073) (Tr.node (17179869184, 29452286747) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519508284) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30033570007) (Tr.node (17179869184, 29490531895) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554464418) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96666 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96665 tailBranch93081

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 55062831137)`. -/
def tailBranch96667 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 55062831137) tailBranch94874 tailBranch96666

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96668 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96667 tailBranch95771

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96669 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96220 tailBranch96668

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96670 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96445 tailBranch96669

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34047237914)`. -/
def tailBranch96679 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34047237914) (Tr.node (17179869184, 31080444055) (Tr.node (17179869184,
    30145906985) (Tr.node (17179869184, 29602324883) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503253190) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29837919735) (Tr.node (17179869184, 29469035908) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29529360597) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30582360442) (Tr.node (17179869184, 29662787477) (Tr.node (17179869184, 29452241210) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519455098) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30033559857) (Tr.node (17179869184, 29490497490) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554449937) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96680 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96679 tailBranch93095

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54832648480)`. -/
def tailBranch96681 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54832648480) tailBranch94888 tailBranch96680

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96682 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96681 tailBranch95785

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96683 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96234 tailBranch96682

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96684 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96459 tailBranch96683

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34044600244)`. -/
def tailBranch96693 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34044600244) (Tr.node (17179869184, 31080314837) (Tr.node (17179869184,
    30145849164) (Tr.node (17179869184, 29602296728) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503251903) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29837095191) (Tr.node (17179869184, 29468954921) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29529224537) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30581594997) (Tr.node (17179869184, 29662396712) (Tr.node (17179869184, 29452200562) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519410323) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30033558656) (Tr.node (17179869184, 29490468316) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554435459) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96694 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96693 tailBranch93109

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54831211280)`. -/
def tailBranch96695 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54831211280) tailBranch94902 tailBranch96694

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96696 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96695 tailBranch95799

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96697 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96248 tailBranch96696

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96698 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96473 tailBranch96697

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34041970703)`. -/
def tailBranch96707 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34041970703) (Tr.node (17179869184, 31080185775) (Tr.node (17179869184,
    30145791373) (Tr.node (17179869184, 29602268580) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503250616) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29836270933) (Tr.node (17179869184, 29468873946) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29529088504) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30580830120) (Tr.node (17179869184, 29662006063) (Tr.node (17179869184, 29452159919) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519365555) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30033557456) (Tr.node (17179869184, 29490439148) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554420985) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96708 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96707 tailBranch93123

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54829795061)`. -/
def tailBranch96709 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54829795061) tailBranch94916 tailBranch96708

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96710 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96709 tailBranch95813

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96711 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96262 tailBranch96710

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96712 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96487 tailBranch96711

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(68719476736, 98112967458)`. -/
def tailBranch96713 : Tr (ℕ × ℕ) :=
  Tr.node (68719476736, 98112967458) tailBranch96600 tailBranch96712

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34039349240)`. -/
def tailBranch96721 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34039349240) (Tr.node (17179869184, 31080056866) (Tr.node (17179869184,
    30145770257) (Tr.node (17179869184, 29602249937) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503247864) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29835533913) (Tr.node (17179869184, 29468785367) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29528968255) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30579772920) (Tr.node (17179869184, 29661565886) (Tr.node (17179869184, 29452114402) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519320796) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30033556473) (Tr.node (17179869184, 29490404760) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554399596) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96722 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96721 tailBranch93137

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54621143406)`. -/
def tailBranch96723 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54621143406) tailBranch94930 tailBranch96722

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96724 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96723 tailBranch95827

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96725 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96276 tailBranch96724

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96726 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96501 tailBranch96725

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(68719476736, 95165047638)`. -/
def tailBranch96727 : Tr (ℕ × ℕ) :=
  Tr.node (68719476736, 95165047638) tailBranch96614 tailBranch96726

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34039245923)`. -/
def tailBranch96735 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34039245923) (Tr.node (17179869184, 31080054893) (Tr.node (17179869184,
    30145749153) (Tr.node (17179869184, 29602238846) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503245112) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29834879197) (Tr.node (17179869184, 29468704413) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29528832280) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30578716502) (Tr.node (17179869184, 29661073257) (Tr.node (17179869184, 29452073769) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519283717) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30033555276) (Tr.node (17179869184, 29490364727) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554385127) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96736 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96735 tailBranch93151

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54619290608)`. -/
def tailBranch96737 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54619290608) tailBranch94944 tailBranch96736

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96738 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96737 tailBranch95841

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96739 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96290 tailBranch96738

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96740 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96515 tailBranch96739

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 110572313052)`. -/
def tailBranch96741 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 110572313052) tailBranch96628 tailBranch96740

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34038308297)`. -/
def tailBranch96749 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34038308297) (Tr.node (17179869184, 31079926560) (Tr.node (17179869184,
    30145728059) (Tr.node (17179869184, 29602220215) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503243825) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29834142717) (Tr.node (17179869184, 29468615861) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29528679622) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30577321613) (Tr.node (17179869184, 29660633323) (Tr.node (17179869184, 29452028264) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519238976) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30033554079) (Tr.node (17179869184, 29490324700) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554363749) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96750 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96749 tailBranch93165

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54490319955)`. -/
def tailBranch96751 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54490319955) tailBranch94958 tailBranch96750

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96752 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96751 tailBranch95855

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96753 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96304 tailBranch96752

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 110219816452)`. -/
def tailBranch96754 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 110219816452) tailBranch96529 tailBranch96753

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96755 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96754 tailBranch96642

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34037373526)`. -/
def tailBranch96763 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34037373526) (Tr.node (17179869184, 31079798379) (Tr.node (17179869184,
    30145706977) (Tr.node (17179869184, 29602201589) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503242539) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29833406491) (Tr.node (17179869184, 29468527322) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29528526994) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30575927756) (Tr.node (17179869184, 29660193519) (Tr.node (17179869184, 29451982766) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519194243) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30033552883) (Tr.node (17179869184, 29490284679) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554342377) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96764 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96763 tailBranch93179

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54363128265)`. -/
def tailBranch96765 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54363128265) tailBranch94972 tailBranch96764

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96766 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96765 tailBranch95869

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96767 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96318 tailBranch96766

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 109908892417)`. -/
def tailBranch96768 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 109908892417) tailBranch96543 tailBranch96767

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96769 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96768 tailBranch96656

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96770 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96713 tailBranch96769

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34032342995)`. -/
def tailBranch96777 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34032342995) (Tr.node (17179869184, 31079670351) (Tr.node (17179869184,
    30145649439) (Tr.node (17179869184, 29602173490) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503242167) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29832670521) (Tr.node (17179869184, 29468430848) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29528391096) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30574873213) (Tr.node (17179869184, 29659701356) (Tr.node (17179869184, 29451937273) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519157181) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30033551907) (Tr.node (17179869184, 29490238589) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554321009) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96778 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96777 tailBranch93193

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53815961573)`. -/
def tailBranch96779 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53815961573) tailBranch94986 tailBranch96778

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96780 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96779 tailBranch95883

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96781 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96332 tailBranch96780

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 109630761389)`. -/
def tailBranch96782 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 109630761389) tailBranch96557 tailBranch96781

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96783 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96782 tailBranch96670

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(274877906944, 444918075802)`. -/
def tailBranch96784 : Tr (ℕ × ℕ) :=
  Tr.node (274877906944, 444918075802) tailBranch96727 tailBranch96783

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34020014428)`. -/
def tailBranch96791 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34020014428) (Tr.node (17179869184, 31079668288) (Tr.node (17179869184,
    30145628365) (Tr.node (17179869184, 29602133985) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503240881) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29831934805) (Tr.node (17179869184, 29468326101) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29528270950) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30573481681) (Tr.node (17179869184, 29659209338) (Tr.node (17179869184, 29451896660) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519120125) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30033542493) (Tr.node (17179869184, 29490198579) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554306549) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96792 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96791 tailBranch93207

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53688516837)`. -/
def tailBranch96793 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53688516837) tailBranch95000 tailBranch96792

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96794 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96793 tailBranch95897

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96795 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96346 tailBranch96794

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 86923850639)`. -/
def tailBranch96796 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 86923850639) tailBranch96571 tailBranch96795

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96797 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96796 tailBranch96684

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(137438953472, 152299416690)`. -/
def tailBranch96798 : Tr (ℕ × ℕ) :=
  Tr.node (137438953472, 152299416690) tailBranch96741 tailBranch96797

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(549755813888, 1483286220167)`. -/
def tailBranch96799 : Tr (ℕ × ℕ) :=
  Tr.node (549755813888, 1483286220167) tailBranch96798 tailBranch96770

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34014997076)`. -/
def tailBranch96805 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34014997076) (Tr.node (17179869184, 31079597417) (Tr.node (17179869184,
    30145625808) (Tr.node (17179869184, 29602094489) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503240509) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29831199343) (Tr.node (17179869184, 29468212743) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29528135110) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30571707111) (Tr.node (17179869184, 29658662083) (Tr.node (17179869184, 29451860650) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519090015) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30033516005) (Tr.node (17179869184, 29490158576) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554297649) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96806 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96805 tailBranch93221

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53562760162)`. -/
def tailBranch96807 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53562760162) tailBranch95014 tailBranch96806

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96808 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96807 tailBranch95911

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96809 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96360 tailBranch96808

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 86923376067)`. -/
def tailBranch96810 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 86923376067) tailBranch96585 tailBranch96809

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(68719476736, 188312024189)`. -/
def tailBranch96811 : Tr (ℕ × ℕ) :=
  Tr.node (68719476736, 188312024189) tailBranch96810 tailBranch96698

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96812 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96811 tailBranch96755

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96813 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96784 tailBranch96812

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96814 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96799 tailBranch96813

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34009994814)`. -/
def tailBranch96819 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34009994814) (Tr.node (17179869184, 31079526630) (Tr.node (17179869184,
    30145623252) (Tr.node (17179869184, 29602055004) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503240137) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29830464136) (Tr.node (17179869184, 29468099402) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29527999297) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30569933848) (Tr.node (17179869184, 29658114989) (Tr.node (17179869184, 29451824644) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519059910) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30033489529) (Tr.node (17179869184, 29490118579) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554288752) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34005007551)`. -/
def tailBranch96833 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34005007551) (Tr.node (17179869184, 31079455926) (Tr.node (17179869184,
    30145621328) (Tr.node (17179869184, 29602002194) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503240129) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29829810840) (Tr.node (17179869184, 29467994698) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29527863512) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30567732354) (Tr.node (17179869184, 29657623373) (Tr.node (17179869184, 29451784049) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519036026) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30033437389) (Tr.node (17179869184, 29490072520) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554284068) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33992905298)`. -/
def tailBranch96847 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33992905298) (Tr.node (17179869184, 31079385306) (Tr.node (17179869184,
    30145618780) (Tr.node (17179869184, 29601934134) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503239758) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29829234566) (Tr.node (17179869184, 29467898286) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29527743454) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30565961404) (Tr.node (17179869184, 29657184238) (Tr.node (17179869184, 29451743460) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519012146) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30033351004) (Tr.node (17179869184, 29490019974) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554275176) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33970655140)`. -/
def tailBranch96861 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33970655140) (Tr.node (17179869184, 31079314770) (Tr.node (17179869184,
    30145616862) (Tr.node (17179869184, 29601848903) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503239386) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29828581748) (Tr.node (17179869184, 29467793612) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29527638150) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30564191756) (Tr.node (17179869184, 29656794597) (Tr.node (17179869184, 29451707467) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29518982060) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30033221815) (Tr.node (17179869184, 29489960516) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554260739) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33948471104)`. -/
def tailBranch96875 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33948471104) (Tr.node (17179869184, 31079244316) (Tr.node (17179869184,
    30145614945) (Tr.node (17179869184, 29601763693) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503239015) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29827929155) (Tr.node (17179869184, 29467688954) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29527532867) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30562423409) (Tr.node (17179869184, 29656405069) (Tr.node (17179869184, 29451671480) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29518951979) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30033092679) (Tr.node (17179869184, 29489901067) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554246305) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33936425413)`. -/
def tailBranch96889 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33936425413) (Tr.node (17179869184, 31078915306) (Tr.node (17179869184,
    30145595935) (Tr.node (17179869184, 29601695678) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503239007) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29827195361) (Tr.node (17179869184, 29467584311) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29527441360) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30561037183) (Tr.node (17179869184, 29655966351) (Tr.node (17179869184, 29451639811) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29518928110) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30032963598) (Tr.node (17179869184, 29489834284) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554224996) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33924415307)`. -/
def tailBranch96903 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33924415307) (Tr.node (17179869184, 31078586684) (Tr.node (17179869184,
    30145594015) (Tr.node (17179869184, 29601610516) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503238816) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29826461821) (Tr.node (17179869184, 29467471074) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29527336122) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30559986162) (Tr.node (17179869184, 29655475550) (Tr.node (17179869184, 29451608146) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29518898042) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30032877310) (Tr.node (17179869184, 29489759742) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554195482) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33902495230)`. -/
def tailBranch96917 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33902495230) (Tr.node (17179869184, 31077812014) (Tr.node (17179869184,
    30145592097) (Tr.node (17179869184, 29601506293) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503237896) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29825809849) (Tr.node (17179869184, 29467366460) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29527244649) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30558602232) (Tr.node (17179869184, 29654984893) (Tr.node (17179869184, 29451580523) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29518861063) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30032748356) (Tr.node (17179869184, 29489692978) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554174181) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33880639530)`. -/
def tailBranch96931 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33880639530) (Tr.node (17179869184, 31077038254) (Tr.node (17179869184,
    30145590180) (Tr.node (17179869184, 29601402097) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503236976) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29825158102) (Tr.node (17179869184, 29467261860) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29527153195) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30557219315) (Tr.node (17179869184, 29654494379) (Tr.node (17179869184, 29451552903) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29518824090) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30032619457) (Tr.node (17179869184, 29489626225) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554152885) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33846078427)`. -/
def tailBranch96945 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33846078427) (Tr.node (17179869184, 31076709962) (Tr.node (17179869184,
    30145571251) (Tr.node (17179869184, 29601297927) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503236785) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29824583013) (Tr.node (17179869184, 29467148674) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29527061759) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30555458918) (Tr.node (17179869184, 29654056131) (Tr.node (17179869184, 29451521252) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29518779497) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30032439442) (Tr.node (17179869184, 29489566817) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554131594) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33811618233)`. -/
def tailBranch96959 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33811618233) (Tr.node (17179869184, 31076638665) (Tr.node (17179869184,
    30145517762) (Tr.node (17179869184, 29601172806) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503236777) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29824079742) (Tr.node (17179869184, 29467044103) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29526970341) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30553276197) (Tr.node (17179869184, 29653667176) (Tr.node (17179869184, 29451493639) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29518726575) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30032199848) (Tr.node (17179869184, 29489514323) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554102113) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33777258359)`. -/
def tailBranch96973 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33777258359) (Tr.node (17179869184, 31076567450) (Tr.node (17179869184,
    30145412220) (Tr.node (17179869184, 29601068684) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503236770) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29823505075) (Tr.node (17179869184, 29466947804) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29526891704) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30551518082) (Tr.node (17179869184, 29653229199) (Tr.node (17179869184, 29451469786) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29518673661) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30032019961) (Tr.node (17179869184, 29489468315) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554080829) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33742998224)`. -/
def tailBranch96987 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33742998224) (Tr.node (17179869184, 31076496319) (Tr.node (17179869184,
    30145306734) (Tr.node (17179869184, 29600964589) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503236763) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29822930606) (Tr.node (17179869184, 29466851518) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29526813082) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30549761251) (Tr.node (17179869184, 29652791350) (Tr.node (17179869184, 29451445937) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29518620758) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30031840148) (Tr.node (17179869184, 29489422314) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554059551) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33721329082)`. -/
def tailBranch97001 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33721329082) (Tr.node (17179869184, 31076494916) (Tr.node (17179869184,
    30145201303) (Tr.node (17179869184, 29600839575) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503236572) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29822280116) (Tr.node (17179869184, 29466746994) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29526746270) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30548005703) (Tr.node (17179869184, 29652402709) (Tr.node (17179869184, 29451418336) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29518558822) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30031600908) (Tr.node (17179869184, 29489376320) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554030093) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33687306763)`. -/
def tailBranch97015 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33687306763) (Tr.node (17179869184, 31076424139) (Tr.node (17179869184,
    30145147859) (Tr.node (17179869184, 29600735527) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503236382) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29821706017) (Tr.node (17179869184, 29466642485) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29526667683) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30546627289) (Tr.node (17179869184, 29651965131) (Tr.node (17179869184, 29451390739) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29518505936) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30031361768) (Tr.node (17179869184, 29489336379) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554008823) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33665730679)`. -/
def tailBranch97029 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33665730679) (Tr.node (17179869184, 31076422765) (Tr.node (17179869184,
    30145128881) (Tr.node (17179869184, 29600610582) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503235464) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29821132116) (Tr.node (17179869184, 29466546238) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29526576371) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30544874592) (Tr.node (17179869184, 29651475747) (Tr.node (17179869184, 29451363145) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29518461383) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30031182135) (Tr.node (17179869184, 29489290400) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29553994406) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33644216506)`. -/
def tailBranch97043 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33644216506) (Tr.node (17179869184, 31076421392) (Tr.node (17179869184,
    30145109913) (Tr.node (17179869184, 29600485668) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503234547) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29820558412) (Tr.node (17179869184, 29466450005) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29526485077) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30543123171) (Tr.node (17179869184, 29650986506) (Tr.node (17179869184, 29451335555) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29518416839) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30031002576) (Tr.node (17179869184, 29489244428) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29553979993) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33632228599)`. -/
def tailBranch97057 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33632228599) (Tr.node (17179869184, 31076306525) (Tr.node (17179869184,
    30145056600) (Tr.node (17179869184, 29600360786) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503234356) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29819908897) (Tr.node (17179869184, 29466345543) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29526406532) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30541747255) (Tr.node (17179869184, 29650442626) (Tr.node (17179869184, 29451311720) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29518363986) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30030763788) (Tr.node (17179869184, 29489204503) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29553958741) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33620274894)`. -/
def tailBranch97071 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33620274894) (Tr.node (17179869184, 31076305129) (Tr.node (17179869184,
    30144951642) (Tr.node (17179869184, 29600213131) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503234349) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29819335562) (Tr.node (17179869184, 29466232518) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29526339774) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30540701143) (Tr.node (17179869184, 29649953655) (Tr.node (17179869184, 29451284137) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29518319456) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30030457403) (Tr.node (17179869184, 29489158547) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29553937492) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33608355197)`. -/
def tailBranch97085 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33608355197) (Tr.node (17179869184, 31076190764) (Tr.node (17179869184,
    30144777795) (Tr.node (17179869184, 29600088307) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503234159) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29818833608) (Tr.node (17179869184, 29466119509) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29526273029) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30539655792) (Tr.node (17179869184, 29649516642) (Tr.node (17179869184, 29451252535) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29518282535) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30030075072) (Tr.node (17179869184, 29489106136) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29553908088) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33596469314)`. -/
def tailBranch97099 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33596469314) (Tr.node (17179869184, 31076076530) (Tr.node (17179869184,
    30144604040) (Tr.node (17179869184, 29599963515) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503233969) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29818331828) (Tr.node (17179869184, 29466006516) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29526206297) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30538611201) (Tr.node (17179869184, 29649079758) (Tr.node (17179869184, 29451220938) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29518245621) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30029692901) (Tr.node (17179869184, 29489053734) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29553878691) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33591210641)`. -/
def tailBranch97113 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33591210641) (Tr.node (17179869184, 31076075088) (Tr.node (17179869184,
    30144344304) (Tr.node (17179869184, 29599859617) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503233779) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29817896596) (Tr.node (17179869184, 29465902111) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29526139578) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30537567368) (Tr.node (17179869184, 29648643000) (Tr.node (17179869184, 29451193365) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29518201119) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30029310889) (Tr.node (17179869184, 29489007796) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29553857454) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33589898982)`. -/
def tailBranch97127 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33589898982) (Tr.node (17179869184, 31076006797) (Tr.node (17179869184,
    30144084705) (Tr.node (17179869184, 29599734894) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503233771) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29817395183) (Tr.node (17179869184, 29465789151) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29526083671) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30536806652) (Tr.node (17179869184, 29648255200) (Tr.node (17179869184, 29451161776) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29518148323) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30029004924) (Tr.node (17179869184, 29488961866) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29553836221) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33584684609)`. -/
def tailBranch97141 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33584684609) (Tr.node (17179869184, 31075938584) (Tr.node (17179869184,
    30143911144) (Tr.node (17179869184, 29599587456) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503233405) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29816822957) (Tr.node (17179869184, 29465676208) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29526016982) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30535764553) (Tr.node (17179869184, 29647818712) (Tr.node (17179869184, 29451134211) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29518095537) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30028699086) (Tr.node (17179869184, 29488921972) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29553806848) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33579484863)`. -/
def tailBranch97155 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33579484863) (Tr.node (17179869184, 31075870450) (Tr.node (17179869184,
    30143737674) (Tr.node (17179869184, 29599440056) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503233038) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29816250927) (Tr.node (17179869184, 29465563281) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525950307) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30534723209) (Tr.node (17179869184, 29647382351) (Tr.node (17179869184, 29451106649) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29518042760) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30028393375) (Tr.node (17179869184, 29488882084) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29553777481) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33578169645)`. -/
def tailBranch97169 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33578169645) (Tr.node (17179869184, 31075558401) (Tr.node (17179869184,
    30143632850) (Tr.node (17179869184, 29599315417) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503233031) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29815603515) (Tr.node (17179869184, 29465441471) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525894429) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30533963769) (Tr.node (17179869184, 29646946118) (Tr.node (17179869184, 29451079091) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29517998286) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30028012098) (Tr.node (17179869184, 29488836177) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29553756259) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33573013236)`. -/
def tailBranch97183 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33573013236) (Tr.node (17179869184, 31074826490) (Tr.node (17179869184,
    30143579427) (Tr.node (17179869184, 29599190809) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503232664) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29815031852) (Tr.node (17179869184, 29465328575) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525848393) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30532924150) (Tr.node (17179869184, 29646510012) (Tr.node (17179869184, 29451055279) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29517945531) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30027546990) (Tr.node (17179869184, 29488796300) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29553726907) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33571698165)`. -/
def tailBranch97197 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33571698165) (Tr.node (17179869184, 31073499982) (Tr.node (17179869184,
    30143560218) (Tr.node (17179869184, 29599043533) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503232657) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29814384910) (Tr.node (17179869184, 29465206801) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525811243) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30531560952) (Tr.node (17179869184, 29646022463) (Tr.node (17179869184, 29451034939) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29517901072) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30027165996) (Tr.node (17179869184, 29488762028) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29553697562) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33570386742)`. -/
def tailBranch97211 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33570386742) (Tr.node (17179869184, 31072174994) (Tr.node (17179869184,
    30143541018) (Tr.node (17179869184, 29598896294) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503232650) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29813738189) (Tr.node (17179869184, 29465085045) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525774100) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30530198738) (Tr.node (17179869184, 29645535056) (Tr.node (17179869184, 29451014602) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29517856620) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30026785161) (Tr.node (17179869184, 29488727760) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29553668223) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33569078946)`. -/
def tailBranch97225 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33569078946) (Tr.node (17179869184, 31070851523) (Tr.node (17179869184,
    30143538884) (Tr.node (17179869184, 29598724519) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503232460) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29813167063) (Tr.node (17179869184, 29464972194) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525744884) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30528470277) (Tr.node (17179869184, 29645099302) (Tr.node (17179869184, 29450997462) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29517812177) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30026320705) (Tr.node (17179869184, 29488698670) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29553629451) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33564021128)`. -/
def tailBranch97239 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33564021128) (Tr.node (17179869184, 31070121223) (Tr.node (17179869184,
    30143519718) (Tr.node (17179869184, 29598577349) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503232271) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29812520811) (Tr.node (17179869184, 29464859360) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525707758) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30526743062) (Tr.node (17179869184, 29644712281) (Tr.node (17179869184, 29450977130) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29517759465) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30025764416) (Tr.node (17179869184, 29488674332) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29553579939) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33558977224)`. -/
def tailBranch97253 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33558977224) (Tr.node (17179869184, 31069391757) (Tr.node (17179869184,
    30143500563) (Tr.node (17179869184, 29598405668) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503232264) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29811950051) (Tr.node (17179869184, 29464737658) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525661777) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30524607275) (Tr.node (17179869184, 29644371078) (Tr.node (17179869184, 29450953337) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29517715037) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30025108102) (Tr.node (17179869184, 29488649997) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29553530437) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33553947157)`. -/
def tailBranch97267 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33553947157) (Tr.node (17179869184, 31068663123) (Tr.node (17179869184,
    30143481417) (Tr.node (17179869184, 29598234030) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503232257) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29811379486) (Tr.node (17179869184, 29464615974) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525615806) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30522473026) (Tr.node (17179869184, 29644029974) (Tr.node (17179869184, 29450929546) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29517670617) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30024452060) (Tr.node (17179869184, 29488625666) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29553480947) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33542837956)`. -/
def tailBranch97281 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33542837956) (Tr.node (17179869184, 31068350151) (Tr.node (17179869184,
    30143428348) (Tr.node (17179869184, 29598086960) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503232068) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29810809116) (Tr.node (17179869184, 29464485092) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525578699) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30519888217) (Tr.node (17179869184, 29643643318) (Tr.node (17179869184, 29450905759) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29517617936) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30023896383) (Tr.node (17179869184, 29488605660) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29553442203) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33537821986)`. -/
def tailBranch97295 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33537821986) (Tr.node (17179869184, 31067623746) (Tr.node (17179869184,
    30143324489) (Tr.node (17179869184, 29597939926) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503231158) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29810309409) (Tr.node (17179869184, 29464363441) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525549504) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30517756728) (Tr.node (17179869184, 29643256774) (Tr.node (17179869184, 29450878241) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29517573531) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30023240928) (Tr.node (17179869184, 29488581337) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29553392738) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33536494485)`. -/
def tailBranch97309 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33536494485) (Tr.node (17179869184, 31066313905) (Tr.node (17179869184,
    30143271454) (Tr.node (17179869184, 29597792931) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503228988) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29809739453) (Tr.node (17179869184, 29464250680) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525520314) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30515175975) (Tr.node (17179869184, 29642821882) (Tr.node (17179869184, 29450854459) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29517536691) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30022685672) (Tr.node (17179869184, 29488561336) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29553331248) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33535170587)`. -/
def tailBranch97323 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33535170587) (Tr.node (17179869184, 31065005551) (Tr.node (17179869184,
    30143218446) (Tr.node (17179869184, 29597645972) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503226819) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29809169693) (Tr.node (17179869184, 29464137936) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525491131) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30512597074) (Tr.node (17179869184, 29642387116) (Tr.node (17179869184, 29450830681) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29517499858) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30022130645) (Tr.node (17179869184, 29488541339) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29553269772) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33533850271)`. -/
def tailBranch97337 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33533850271) (Tr.node (17179869184, 31064280489) (Tr.node (17179869184,
    30143114813) (Tr.node (17179869184, 29597521639) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503222852) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29808670450) (Tr.node (17179869184, 29464025208) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525461953) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30509527437) (Tr.node (17179869184, 29642000882) (Tr.node (17179869184, 29450810365) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29517455480) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30021476089) (Tr.node (17179869184, 29488517029) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29553194978) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33533844459)`. -/
def tailBranch97351 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33533844459) (Tr.node (17179869184, 31063556248) (Tr.node (17179869184,
    30143061838) (Tr.node (17179869184, 29597374761) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503216549) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29808101103) (Tr.node (17179869184, 29463903630) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525439729) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30506951898) (Tr.node (17179869184, 29641566383) (Tr.node (17179869184, 29450786594) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29517411110) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30020921482) (Tr.node (17179869184, 29488497036) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29553133527) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33532537852)`. -/
def tailBranch97365 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33532537852) (Tr.node (17179869184, 31063242811) (Tr.node (17179869184,
    30142958345) (Tr.node (17179869184, 29597203472) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503210248) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29807602178) (Tr.node (17179869184, 29463772871) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525410565) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30504378204) (Tr.node (17179869184, 29641080809) (Tr.node (17179869184, 29450766283) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29517366748) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30020458475) (Tr.node (17179869184, 29488480939) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29553084104) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33531234753)`. -/
def tailBranch97379 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33531234753) (Tr.node (17179869184, 31062929728) (Tr.node (17179869184,
    30142854906) (Tr.node (17179869184, 29597032226) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503203948) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29807103424) (Tr.node (17179869184, 29463642130) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525381407) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30501806354) (Tr.node (17179869184, 29640595376) (Tr.node (17179869184, 29450745976) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29517322394) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30019995659) (Tr.node (17179869184, 29488464844) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29553034692) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33531228088)`. -/
def tailBranch97393 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33531228088) (Tr.node (17179869184, 31062857087) (Tr.node (17179869184,
    30142801971) (Tr.node (17179869184, 29596885447) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503194778) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29806670357) (Tr.node (17179869184, 29463511407) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525344372) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30498746603) (Tr.node (17179869184, 29640161227) (Tr.node (17179869184, 29450728855) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29517269804) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30019533035) (Tr.node (17179869184, 29488448752) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552995991) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33530282143)`. -/
def tailBranch97407 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33530282143) (Tr.node (17179869184, 31062545076) (Tr.node (17179869184,
    30142698671) (Tr.node (17179869184, 29596761239) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503188479) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29806237437) (Tr.node (17179869184, 29463389894) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525315224) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30496178095) (Tr.node (17179869184, 29639676091) (Tr.node (17179869184, 29450711737) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29517225465) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30018979462) (Tr.node (17179869184, 29488436130) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552966689) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33529338717)`. -/
def tailBranch97421 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33529338717) (Tr.node (17179869184, 31062472424) (Tr.node (17179869184,
    30142595424) (Tr.node (17179869184, 29596657708) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503184514) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29805865488) (Tr.node (17179869184, 29463277253) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525293016) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30494057263) (Tr.node (17179869184, 29639191095) (Tr.node (17179869184, 29450691438) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29517188669) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30018326868) (Tr.node (17179869184, 29488420043) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552945478) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33528397797)`. -/
def tailBranch97435 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33528397797) (Tr.node (17179869184, 31062399853) (Tr.node (17179869184,
    30142492232) (Tr.node (17179869184, 29596554204) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503180550) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29805493666) (Tr.node (17179869184, 29463164627) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525270813) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30491937945) (Tr.node (17179869184, 29638706241) (Tr.node (17179869184, 29450671141) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29517151881) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30017674544) (Tr.node (17179869184, 29488403958) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552924272) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33528392490)`. -/
def tailBranch97449 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33528392490) (Tr.node (17179869184, 31062089617) (Tr.node (17179869184,
    30142322222) (Tr.node (17179869184, 29596469478) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503174255) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29805061231) (Tr.node (17179869184, 29463060531) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525241685) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30489375601) (Tr.node (17179869184, 29638272552) (Tr.node (17179869184, 29450654029) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29517107569) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30017022489) (Tr.node (17179869184, 29488383992) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552903070) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33528387197)`. -/
def tailBranch97463 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33528387197) (Tr.node (17179869184, 31062017036) (Tr.node (17179869184,
    30142219107) (Tr.node (17179869184, 29596366030) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503170292) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29804563656) (Tr.node (17179869184, 29462964627) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525212563) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30486328936) (Tr.node (17179869184, 29637838988) (Tr.node (17179869184, 29450636919) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29517055036) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30016469710) (Tr.node (17179869184, 29488359726) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552888647) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33527464277)`. -/
def tailBranch97477 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33527464277) (Tr.node (17179869184, 31061944535) (Tr.node (17179869184,
    30142166206) (Tr.node (17179869184, 29596281342) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503168122) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29803996421) (Tr.node (17179869184, 29462876577) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525190370) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30482756833) (Tr.node (17179869184, 29637453683) (Tr.node (17179869184, 29450622720) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29517002513) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30016007943) (Tr.node (17179869184, 29488339765) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552874227) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33526543783)`. -/
def tailBranch97491 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33526543783) (Tr.node (17179869184, 31061872116) (Tr.node (17179869184,
    30142113333) (Tr.node (17179869184, 29596196675) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503165952) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29803429379) (Tr.node (17179869184, 29462788539) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525168182) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30479187272) (Tr.node (17179869184, 29637068490) (Tr.node (17179869184, 29450608522) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29516950000) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30015546366) (Tr.node (17179869184, 29488319807) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552859810) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33526539287)`. -/
def tailBranch97505 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33526539287) (Tr.node (17179869184, 31061564339) (Tr.node (17179869184,
    30142060487) (Tr.node (17179869184, 29596093316) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503161991) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29802932266) (Tr.node (17179869184, 29462708016) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525139080) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30475052154) (Tr.node (17179869184, 29636635332) (Tr.node (17179869184, 29450596963) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29516905716) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30015167488) (Tr.node (17179869184, 29488299852) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552845396) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33525355174)`. -/
def tailBranch97519 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33525355174) (Tr.node (17179869184, 31061491910) (Tr.node (17179869184,
    30141957679) (Tr.node (17179869184, 29595969413) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503159822) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29802500438) (Tr.node (17179869184, 29462627504) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525116900) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30471487280) (Tr.node (17179869184, 29636250348) (Tr.node (17179869184, 29450585406) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29516853223) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30014788766) (Tr.node (17179869184, 29488275603) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552836449) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33525350338)`. -/
def tailBranch97533 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33525350338) (Tr.node (17179869184, 31061185174) (Tr.node (17179869184,
    30141904866) (Tr.node (17179869184, 29595823116) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503158909) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29802068757) (Tr.node (17179869184, 29462539506) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525100700) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30468449644) (Tr.node (17179869184, 29635817455) (Tr.node (17179869184, 29450573850) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29516808954) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30014327829) (Tr.node (17179869184, 29488255654) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552831671) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33525345514)`. -/
def tailBranch97547 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33525345514) (Tr.node (17179869184, 31060878780) (Tr.node (17179869184,
    30141852081) (Tr.node (17179869184, 29595676856) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503157997) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29801637222) (Tr.node (17179869184, 29462451521) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525084503) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30465414163) (Tr.node (17179869184, 29635384687) (Tr.node (17179869184, 29450562295) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29516764692) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30013867082) (Tr.node (17179869184, 29488235708) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552826894) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33524462047)`. -/
def tailBranch97561 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33524462047) (Tr.node (17179869184, 31060806251) (Tr.node (17179869184,
    30141832736) (Tr.node (17179869184, 29595530633) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503155829) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29801140852) (Tr.node (17179869184, 29462371041) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525073345) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30462862419) (Tr.node (17179869184, 29635000010) (Tr.node (17179869184, 29450553105) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29516727948) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30013488763) (Tr.node (17179869184, 29488211471) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552817956) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33524457603)`. -/
def tailBranch97575 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33524457603) (Tr.node (17179869184, 31060500888) (Tr.node (17179869184,
    30141813401) (Tr.node (17179869184, 29595360195) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503151874) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29800575160) (Tr.node (17179869184, 29462283082) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525066288) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30459831599) (Tr.node (17179869184, 29634567507) (Tr.node (17179869184, 29450546010) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29516683704) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30013184696) (Tr.node (17179869184, 29488182528) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552809019) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33524453171)`. -/
def tailBranch97589 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33524453171) (Tr.node (17179869184, 31059803242) (Tr.node (17179869184,
    30141811044) (Tr.node (17179869184, 29595189799) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503145597) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29800079104) (Tr.node (17179869184, 29462187313) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525059233) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30456281281) (Tr.node (17179869184, 29634084405) (Tr.node (17179869184, 29450536823) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29516646972) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30012946727) (Tr.node (17179869184, 29488148462) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552794634) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33524448750)`. -/
def tailBranch97603 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33524448750) (Tr.node (17179869184, 31059106370) (Tr.node (17179869184,
    30141808687) (Tr.node (17179869184, 29595019447) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503139321) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29799583217) (Tr.node (17179869184, 29462091558) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525052179) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30452733477) (Tr.node (17179869184, 29633601444) (Tr.node (17179869184, 29450527637) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29516610247) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30012708856) (Tr.node (17179869184, 29488114402) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552780253) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33523588741)`. -/
def tailBranch97617 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33523588741) (Tr.node (17179869184, 31057860139) (Tr.node (17179869184,
    30141806333) (Tr.node (17179869184, 29594873354) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503133047) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29799152308) (Tr.node (17179869184, 29462003634) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525041033) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30449188182) (Tr.node (17179869184, 29633169287) (Tr.node (17179869184, 29450520544) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29516566029) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30012405220) (Tr.node (17179869184, 29488085470) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552771320) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33523584673)`. -/
def tailBranch97631 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33523584673) (Tr.node (17179869184, 31057164290) (Tr.node (17179869184,
    30141803979) (Tr.node (17179869184, 29594749646) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503123921) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29798721544) (Tr.node (17179869184, 29461907907) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525029889) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30446164872) (Tr.node (17179869184, 29632785085) (Tr.node (17179869184, 29450511361) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29516513628) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30012027869) (Tr.node (17179869184, 29488056543) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552766544) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33522482480)`. -/
def tailBranch97645 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33522482480) (Tr.node (17179869184, 31056858892) (Tr.node (17179869184,
    30141802242) (Tr.node (17179869184, 29594625969) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503111411) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29798351119) (Tr.node (17179869184, 29461812193) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525022838) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30442624968) (Tr.node (17179869184, 29632445993) (Tr.node (17179869184, 29450504269) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29516469426) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30011650671) (Tr.node (17179869184, 29488032324) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552764633) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33521383094)`. -/
def tailBranch97659 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33521383094) (Tr.node (17179869184, 31056553832) (Tr.node (17179869184,
    30141800506) (Tr.node (17179869184, 29594502323) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503098904) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29797980818) (Tr.node (17179869184, 29461716493) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525015788) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30439087563) (Tr.node (17179869184, 29632107000) (Tr.node (17179869184, 29450497178) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29516425231) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30011273629) (Tr.node (17179869184, 29488008108) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552762722) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33517279116)`. -/
def tailBranch97673 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33517279116) (Tr.node (17179869184, 31055861322) (Tr.node (17179869184,
    30141783162) (Tr.node (17179869184, 29594399172) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503086399) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29797550535) (Tr.node (17179869184, 29461612666) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525004653) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30434994455) (Tr.node (17179869184, 29631768104) (Tr.node (17179869184, 29450491908) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29516372862) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30010815074) (Tr.node (17179869184, 29487988180) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552760811) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33508290021)`. -/
def tailBranch97687 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33508290021) (Tr.node (17179869184, 31055556593) (Tr.node (17179869184,
    30141781424) (Tr.node (17179869184, 29594296048) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503077278) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29797055813) (Tr.node (17179869184, 29461508853) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524997605) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30430305992) (Tr.node (17179869184, 29631384386) (Tr.node (17179869184, 29450488188) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29516328682) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30010438308) (Tr.node (17179869184, 29487963972) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552756041) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33492563925)`. -/
def tailBranch97701 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33492563925) (Tr.node (17179869184, 31055482342) (Tr.node (17179869184,
    30141779099) (Tr.node (17179869184, 29594211544) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503068157) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29796492207) (Tr.node (17179869184, 29461413191) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524993714) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30426218245) (Tr.node (17179869184, 29631045673) (Tr.node (17179869184, 29450482919) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29516276333) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30010135247) (Tr.node (17179869184, 29487944050) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552751273) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33476877491)`. -/
def tailBranch97715 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33476877491) (Tr.node (17179869184, 31055408174) (Tr.node (17179869184,
    30141776775) (Tr.node (17179869184, 29594127061) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503059039) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29795928791) (Tr.node (17179869184, 29461317543) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524989823) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30422133375) (Tr.node (17179869184, 29630707058) (Tr.node (17179869184, 29450477651) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29516223994) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30009832310) (Tr.node (17179869184, 29487924130) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552746505) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33467927060)`. -/
def tailBranch97729 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33467927060) (Tr.node (17179869184, 31055334086) (Tr.node (17179869184,
    30141757743) (Tr.node (17179869184, 29594059331) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503052768) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29795292103) (Tr.node (17179869184, 29461229709) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524982781) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30418051379) (Tr.node (17179869184, 29630410595) (Tr.node (17179869184, 29450473932) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29516171664) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30009456070) (Tr.node (17179869184, 29487908076) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552737599) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33452338459)`. -/
def tailBranch97743 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33452338459) (Tr.node (17179869184, 31055031708) (Tr.node (17179869184,
    30141755418) (Tr.node (17179869184, 29593974896) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503046499) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29794729044) (Tr.node (17179869184, 29461149354) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524971662) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30413972253) (Tr.node (17179869184, 29630153461) (Tr.node (17179869184, 29450468666) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29516127512) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30009153353) (Tr.node (17179869184, 29487895470) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552732833) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33443418484)`. -/
def tailBranch97757 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33443418484) (Tr.node (17179869184, 31054957617) (Tr.node (17179869184,
    30141753093) (Tr.node (17179869184, 29593907196) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503037386) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29794235046) (Tr.node (17179869184, 29461061546) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524955541) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30410449608) (Tr.node (17179869184, 29629932838) (Tr.node (17179869184, 29450464948) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29516090841) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30008777451) (Tr.node (17179869184, 29487882866) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552723932) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33434520781)`. -/
def tailBranch97771 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33434520781) (Tr.node (17179869184, 31054883608) (Tr.node (17179869184,
    30141750769) (Tr.node (17179869184, 29593839513) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503028274) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29793741214) (Tr.node (17179869184, 29460973750) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524939423) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30406929435) (Tr.node (17179869184, 29629712279) (Tr.node (17179869184, 29450461230) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29516054176) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30008401704) (Tr.node (17179869184, 29487870264) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552715034) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33430401233)`. -/
def tailBranch97785 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33430401233) (Tr.node (17179869184, 31054582889) (Tr.node (17179869184,
    30141749064) (Tr.node (17179869184, 29593786704) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503015791) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29793247549) (Tr.node (17179869184, 29460878176) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524928309) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30403411732) (Tr.node (17179869184, 29629455388) (Tr.node (17179869184, 29450457513) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29516024293) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30008099300) (Tr.node (17179869184, 29487860690) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552710269) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33429232313)`. -/
def tailBranch97799 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33429232313) (Tr.node (17179869184, 31053903738) (Tr.node (17179869184,
    30141731983) (Tr.node (17179869184, 29593746921) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503006682) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29792818300) (Tr.node (17179869184, 29460790404) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524912199) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30400407609) (Tr.node (17179869184, 29629198572) (Tr.node (17179869184, 29450455075) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29516000497) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30007797020) (Tr.node (17179869184, 29487848092) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552701375) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33425142671)`. -/
def tailBranch97813 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33425142671) (Tr.node (17179869184, 31053603345) (Tr.node (17179869184,
    30141683581) (Tr.node (17179869184, 29593707148) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503000415) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29792324990) (Tr.node (17179869184, 29460694858) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524901088) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30397875926) (Tr.node (17179869184, 29628941829) (Tr.node (17179869184, 29450451359) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515982094) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30007421796) (Tr.node (17179869184, 29487832056) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552696612) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33421063140)`. -/
def tailBranch97827 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33421063140) (Tr.node (17179869184, 31053303281) (Tr.node (17179869184,
    30141635204) (Tr.node (17179869184, 29593667385) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502994150) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29791831847) (Tr.node (17179869184, 29460599325) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524889980) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30395346015) (Tr.node (17179869184, 29628685161) (Tr.node (17179869184, 29450447644) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515963695) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30007046724) (Tr.node (17179869184, 29487816023) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552691850) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33416993669)`. -/
def tailBranch97841 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33416993669) (Tr.node (17179869184, 31052627338) (Tr.node (17179869184,
    30141539662) (Tr.node (17179869184, 29593614640) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502990196) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29791402990) (Tr.node (17179869184, 29460511588) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524878874) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30393246985) (Tr.node (17179869184, 29628464878) (Tr.node (17179869184, 29450445206) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515945298) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30006744757) (Tr.node (17179869184, 29487796139) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552689937) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33415821275)`. -/
def tailBranch97855 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33415821275) (Tr.node (17179869184, 31051952131) (Tr.node (17179869184,
    30141381134) (Tr.node (17179869184, 29593547091) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502983933) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29791033894) (Tr.node (17179869184, 29460431314) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524871837) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30390720925) (Tr.node (17179869184, 29628278184) (Tr.node (17179869184, 29450443777) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515926905) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30006370022) (Tr.node (17179869184, 29487776259) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552689596) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33411780977)`. -/
def tailBranch97869 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33411780977) (Tr.node (17179869184, 31051652392) (Tr.node (17179869184,
    30141143846) (Tr.node (17179869184, 29593494369) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502977671) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29790605347) (Tr.node (17179869184, 29460358168) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524867943) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30388196630) (Tr.node (17179869184, 29628091543) (Tr.node (17179869184, 29450442349) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515913206) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30006068273) (Tr.node (17179869184, 29487752117) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552687684) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33407750569)`. -/
def tailBranch97883 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33407750569) (Tr.node (17179869184, 31051352979) (Tr.node (17179869184,
    30140906680) (Tr.node (17179869184, 29593441660) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502971410) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29790176944) (Tr.node (17179869184, 29460285033) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524864050) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30385674096) (Tr.node (17179869184, 29627904955) (Tr.node (17179869184, 29450440921) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515899510) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30005766647) (Tr.node (17179869184, 29487727979) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552685773) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33406576970)`. -/
def tailBranch97897 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33406576970) (Tr.node (17179869184, 31050680944) (Tr.node (17179869184,
    30140575131) (Tr.node (17179869184, 29593388964) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502962315) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29789684743) (Tr.node (17179869184, 29460211907) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524857019) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30383580070) (Tr.node (17179869184, 29627718421) (Tr.node (17179869184, 29450440233) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515889815) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30005465144) (Tr.node (17179869184, 29487699170) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552681020) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33406550215)`. -/
def tailBranch97911 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33406550215) (Tr.node (17179869184, 31049488970) (Tr.node (17179869184,
    30140338164) (Tr.node (17179869184, 29593349243) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502949860) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29789192708) (Tr.node (17179869184, 29460145574) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524853127) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30381874177) (Tr.node (17179869184, 29627498495) (Tr.node (17179869184, 29450439546) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515876124) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30005228577) (Tr.node (17179869184, 29487665277) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552672155) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33405387139)`. -/
def tailBranch97925 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33405387139) (Tr.node (17179869184, 31047630696) (Tr.node (17179869184,
    30140179861) (Tr.node (17179869184, 29593296577) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502940767) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29788632541) (Tr.node (17179869184, 29460085699) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524851453) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30380516212) (Tr.node (17179869184, 29627278632) (Tr.node (17179869184, 29450439331) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515866432) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30004927347) (Tr.node (17179869184, 29487636475) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552657908) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33404226882)`. -/
def tailBranch97939 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33404226882) (Tr.node (17179869184, 31045774432) (Tr.node (17179869184,
    30140021639) (Tr.node (17179869184, 29593243925) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502931676) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29788072563) (Tr.node (17179869184, 29460025833) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524849779) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30379159191) (Tr.node (17179869184, 29627058832) (Tr.node (17179869184, 29450439116) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515856741) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30004626239) (Tr.node (17179869184, 29487607678) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552643664) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33400289430)`. -/
def tailBranch97953 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33400289430) (Tr.node (17179869184, 31043920174) (Tr.node (17179869184,
    30139926151) (Tr.node (17179869184, 29593204227) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502919228) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29787580979) (Tr.node (17179869184, 29459959529) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524849399) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30377457368) (Tr.node (17179869184, 29626872485) (Tr.node (17179869184, 29450438901) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515843060) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30004389911) (Tr.node (17179869184, 29487583555) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552629424) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33396361476)`. -/
def tailBranch97967 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33396361476) (Tr.node (17179869184, 31041257871) (Tr.node (17179869184,
    30139830712) (Tr.node (17179869184, 29593175653) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502902898) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29787153296) (Tr.node (17179869184, 29459899679) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524849020) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30375372311) (Tr.node (17179869184, 29626652821) (Tr.node (17179869184, 29450438892) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515824703) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30004210483) (Tr.node (17179869184, 29487554768) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552620563) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33388058916)`. -/
def tailBranch97981 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33388058916) (Tr.node (17179869184, 31038598438) (Tr.node (17179869184,
    30139782166) (Tr.node (17179869184, 29593135978) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502890454) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29786725756) (Tr.node (17179869184, 29459845950) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524849017) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30373672598) (Tr.node (17179869184, 29626397124) (Tr.node (17179869184, 29450438820) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515806348) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30004080093) (Tr.node (17179869184, 29487530651) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552615811) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33379776290)`. -/
def tailBranch97995 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33379776290) (Tr.node (17179869184, 31035941870) (Tr.node (17179869184,
    30139733645) (Tr.node (17179869184, 29593096313) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502878011) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29786298360) (Tr.node (17179869184, 29459792229) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524849013) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30371974066) (Tr.node (17179869184, 29626141500) (Tr.node (17179869184, 29450438749) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515787998) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30003949757) (Tr.node (17179869184, 29487506539) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552611059) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33365563958)`. -/
def tailBranch98009 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33365563958) (Tr.node (17179869184, 31034093219) (Tr.node (17179869184,
    30139685149) (Tr.node (17179869184, 29593043743) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502861690) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29785930301) (Tr.node (17179869184, 29459744296) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524849009) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30369893907) (Tr.node (17179869184, 29625847152) (Tr.node (17179869184, 29450438349) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515769650) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30003770590) (Tr.node (17179869184, 29487482430) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552602206) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33357308624)`. -/
def tailBranch98023 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33357308624) (Tr.node (17179869184, 31031443303) (Tr.node (17179869184,
    30139589989) (Tr.node (17179869184, 29593004095) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502845372) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29785617109) (Tr.node (17179869184, 29459696369) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524848463) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30368197478) (Tr.node (17179869184, 29625591664) (Tr.node (17179869184, 29450438277) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515745949) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30003591495) (Tr.node (17179869184, 29487453662) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552587990) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33353385190)`. -/
def tailBranch98037 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33353385190) (Tr.node (17179869184, 31028796232) (Tr.node (17179869184,
    30139541523) (Tr.node (17179869184, 29592951555) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502824654) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29785304023) (Tr.node (17179869184, 29459648449) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524848459) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30366845237) (Tr.node (17179869184, 29625372265) (Tr.node (17179869184, 29450438206) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515716212) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30003355914) (Tr.node (17179869184, 29487419825) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552579140) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33349471087)`. -/
def tailBranch98051 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33349471087) (Tr.node (17179869184, 31026152000) (Tr.node (17179869184,
    30139493081) (Tr.node (17179869184, 29592899029) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502803939) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29784991042) (Tr.node (17179869184, 29459600536) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524848455) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30365493933) (Tr.node (17179869184, 29625152929) (Tr.node (17179869184, 29450438134) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515686480) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30003120427) (Tr.node (17179869184, 29487385994) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552570292) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33348275632)`. -/
def tailBranch98065 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33348275632) (Tr.node (17179869184, 31022569011) (Tr.node (17179869184,
    30139398123) (Tr.node (17179869184, 29592846515) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502787627) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29784728405) (Tr.node (17179869184, 29459546856) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524848078) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30364143563) (Tr.node (17179869184, 29624897681) (Tr.node (17179869184, 29450437735) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515650034) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30002941508) (Tr.node (17179869184, 29487346687) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552556087) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33344388300)`. -/
def tailBranch98079 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33344388300) (Tr.node (17179869184, 31017907401) (Tr.node (17179869184,
    30139349711) (Tr.node (17179869184, 29592806898) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502775193) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29784511670) (Tr.node (17179869184, 29459498956) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524848074) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30363097187) (Tr.node (17179869184, 29624603824) (Tr.node (17179869184, 29450436740) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515620312) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30002811361) (Tr.node (17179869184, 29487307385) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552541886) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33340510147)`. -/
def tailBranch98093 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33340510147) (Tr.node (17179869184, 31014330992) (Tr.node (17179869184,
    30139254877) (Tr.node (17179869184, 29592754414) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502766109) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29784336407) (Tr.node (17179869184, 29459445292) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524848070) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30362315753) (Tr.node (17179869184, 29624348712) (Tr.node (17179869184, 29450434886) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515583880) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30002722211) (Tr.node (17179869184, 29487262200) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552521072) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33336641130)`. -/
def tailBranch98107 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33336641130) (Tr.node (17179869184, 31010758401) (Tr.node (17179869184,
    30139160091) (Tr.node (17179869184, 29592701943) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502757027) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29784161202) (Tr.node (17179869184, 29459391636) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524848066) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30361534858) (Tr.node (17179869184, 29624093673) (Tr.node (17179869184, 29450433032) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515547454) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30002633097) (Tr.node (17179869184, 29487217022) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552500263) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33332781206)`. -/
def tailBranch98121 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33332781206) (Tr.node (17179869184, 31008123646) (Tr.node (17179869184,
    30139003561) (Tr.node (17179869184, 29592662349) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502747947) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29783944715) (Tr.node (17179869184, 29459343754) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524847689) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30360754502) (Tr.node (17179869184, 29623800090) (Tr.node (17179869184, 29450432038) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515503642) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30002503144) (Tr.node (17179869184, 29487165555) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552471589) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33331581828)`. -/
def tailBranch98135 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33331581828) (Tr.node (17179869184, 31006282673) (Tr.node (17179869184,
    30138847110) (Tr.node (17179869184, 29592609908) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502741689) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29783769614) (Tr.node (17179869184, 29459301317) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524847686) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30359974684) (Tr.node (17179869184, 29623465278) (Tr.node (17179869184, 29450431638) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515467228) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30002414087) (Tr.node (17179869184, 29487114096) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552450788) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33327747910)`. -/
def tailBranch98149 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33327747910) (Tr.node (17179869184, 31003654443) (Tr.node (17179869184,
    30138613678) (Tr.node (17179869184, 29592542825) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502732612) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29783631490) (Tr.node (17179869184, 29459258886) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524847142) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30359420019) (Tr.node (17179869184, 29623171852) (Tr.node (17179869184, 29450431238) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515430821) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30002325067) (Tr.node (17179869184, 29487055941) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552422128) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33323922939)`. -/
def tailBranch98163 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33323922939) (Tr.node (17179869184, 31001029008) (Tr.node (17179869184,
    30138380364) (Tr.node (17179869184, 29592475759) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502723536) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29783493413) (Tr.node (17179869184, 29459216462) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524846599) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30358865737) (Tr.node (17179869184, 29622878510) (Tr.node (17179869184, 29450430838) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515394420) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30002236082) (Tr.node (17179869184, 29486997796) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552393475) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33322723151)`. -/
def tailBranch98177 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33322723151) (Tr.node (17179869184, 30999192376) (Tr.node (17179869184,
    30138224082) (Tr.node (17179869184, 29592392268) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502717281) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29783355382) (Tr.node (17179869184, 29459168609) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524844606) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30358497872) (Tr.node (17179869184, 29622585251) (Tr.node (17179869184, 29450430767) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515350644) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30002106393) (Tr.node (17179869184, 29486932551) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552364829) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33322666058)`. -/
def tailBranch98191 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33322666058) (Tr.node (17179869184, 30998002771) (Tr.node (17179869184,
    30137991048) (Tr.node (17179869184, 29592308797) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502713322) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29783249885) (Tr.node (17179869184, 29459115005) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524840253) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30357944493) (Tr.node (17179869184, 29622330585) (Tr.node (17179869184, 29450430367) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515306875) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30002017465) (Tr.node (17179869184, 29486859799) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552327080) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33322289677)`. -/
def tailBranch98205 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33322289677) (Tr.node (17179869184, 30996170789) (Tr.node (17179869184,
    30137666084) (Tr.node (17179869184, 29592207123) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502711136) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29783172539) (Tr.node (17179869184, 29459067166) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524832632) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30357577019) (Tr.node (17179869184, 29622037505) (Tr.node (17179869184, 29450429374) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515270492) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30001961608) (Tr.node (17179869184, 29486787058) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552289340) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33321914165)`. -/
def tailBranch98219 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33321914165) (Tr.node (17179869184, 30994340747) (Tr.node (17179869184,
    30137341284) (Tr.node (17179869184, 29592105474) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502708951) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29783095219) (Tr.node (17179869184, 29459019333) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524825013) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30357209797) (Tr.node (17179869184, 29621744509) (Tr.node (17179869184, 29450428382) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515234115) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30001905773) (Tr.node (17179869184, 29486714329) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552251608) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33319787380)`. -/
def tailBranch98233 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33319787380) (Tr.node (17179869184, 30992512641) (Tr.node (17179869184,
    30136909534) (Tr.node (17179869184, 29591983848) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502704995) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29783041659) (Tr.node (17179869184, 29458965753) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524817395) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30356657837) (Tr.node (17179869184, 29621410451) (Tr.node (17179869184, 29450427982) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515197745) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30001875317) (Tr.node (17179869184, 29486633692) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552222981) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33314497303)`. -/
def tailBranch98247 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33314497303) (Tr.node (17179869184, 30991326247) (Tr.node (17179869184,
    30136585013) (Tr.node (17179869184, 29591862252) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502701039) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29782964399) (Tr.node (17179869184, 29458906102) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524813044) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30356106255) (Tr.node (17179869184, 29621032663) (Tr.node (17179869184, 29450427911) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515154012) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30001819539) (Tr.node (17179869184, 29486560983) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552202200) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33304651422)`. -/
def tailBranch98261 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33304651422) (Tr.node (17179869184, 30990642460) (Tr.node (17179869184,
    30136260658) (Tr.node (17179869184, 29591718910) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502698854) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29782910869) (Tr.node (17179869184, 29458852536) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524808694) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30355739560) (Tr.node (17179869184, 29620698782) (Tr.node (17179869184, 29450427511) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515117653) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30001789100) (Tr.node (17179869184, 29486488285) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552188009) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33294828098)`. -/
def tailBranch98275 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33294828098) (Tr.node (17179869184, 30989959394) (Tr.node (17179869184,
    30135936467) (Tr.node (17179869184, 29591575604) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502696669) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29782857356) (Tr.node (17179869184, 29458798978) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524804345) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30355373117) (Tr.node (17179869184, 29620364997) (Tr.node (17179869184, 29450427112) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515081301) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30001758672) (Tr.node (17179869184, 29486415599) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552173821) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33289556689)`. -/
def tailBranch98289 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33289556689) (Tr.node (17179869184, 30988777947) (Tr.node (17179869184,
    30135703961) (Tr.node (17179869184, 29591408789) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502694485) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29782803861) (Tr.node (17179869184, 29458751175) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524802351) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30354822945) (Tr.node (17179869184, 29620031307) (Tr.node (17179869184, 29450426713) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515051639) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30001702985) (Tr.node (17179869184, 29486335014) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552164966) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33279790070)`. -/
def tailBranch98303 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33279790070) (Tr.node (17179869184, 30987597742) (Tr.node (17179869184,
    30135380149) (Tr.node (17179869184, 29591265548) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502693548) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29782769718) (Tr.node (17179869184, 29458708799) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524800357) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30354456890) (Tr.node (17179869184, 29619697712) (Tr.node (17179869184, 29450426641) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515027984) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30001614491) (Tr.node (17179869184, 29486246127) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552160191) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33264182941)`. -/
def tailBranch98317 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33264182941) (Tr.node (17179869184, 30985786349) (Tr.node (17179869184,
    30135056500) (Tr.node (17179869184, 29591122343) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502691365) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29782716266) (Tr.node (17179869184, 29458671521) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524798364) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30354237396) (Tr.node (17179869184, 29619405221) (Tr.node (17179869184, 29450426242) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515009656) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30001558837) (Tr.node (17179869184, 29486165566) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552158245) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33248611244)`. -/
def tailBranch98331 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33248611244) (Tr.node (17179869184, 30983976858) (Tr.node (17179869184,
    30134733015) (Tr.node (17179869184, 29590979174) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502689182) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29782662831) (Tr.node (17179869184, 29458634249) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524796372) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30354018052) (Tr.node (17179869184, 29619112813) (Tr.node (17179869184, 29450425843) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514991331) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30001503205) (Tr.node (17179869184, 29486085017) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552156299) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33233074816)`. -/
def tailBranch98345 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33233074816) (Tr.node (17179869184, 30982799184) (Tr.node (17179869184,
    30134303473) (Tr.node (17179869184, 29590836041) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502688246) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29782585812) (Tr.node (17179869184, 29458601745) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524794379) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30353652971) (Tr.node (17179869184, 29618779527) (Tr.node (17179869184, 29450425771) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514967692) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30001472796) (Tr.node (17179869184, 29485996173) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552155933) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33210438793)`. -/
def tailBranch98359 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33210438793) (Tr.node (17179869184, 30981622743) (Tr.node (17179869184,
    30133980265) (Tr.node (17179869184, 29590714645) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502686064) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29782480927) (Tr.node (17179869184, 29458569246) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524792388) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30353105501) (Tr.node (17179869184, 29618487274) (Tr.node (17179869184, 29450425372) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514944056) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30001460038) (Tr.node (17179869184, 29485898631) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552155899) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33179412200)`. -/
def tailBranch98373 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33179412200) (Tr.node (17179869184, 30979820390) (Tr.node (17179869184,
    30133748211) (Tr.node (17179869184, 29590571588) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502683882) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29782403950) (Tr.node (17179869184, 29458541188) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524788048) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30352558404) (Tr.node (17179869184, 29618233339) (Tr.node (17179869184, 29450424382) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514925739) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30001457379) (Tr.node (17179869184, 29485809812) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552155533) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33148455408)`. -/
def tailBranch98387 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33148455408) (Tr.node (17179869184, 30978019920) (Tr.node (17179869184,
    30133516274) (Tr.node (17179869184, 29590428567) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502681701) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29782326999) (Tr.node (17179869184, 29458513133) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524783709) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30352011679) (Tr.node (17179869184, 29617979476) (Tr.node (17179869184, 29450423392) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514907426) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30001454721) (Tr.node (17179869184, 29485721007) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552155167) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33125937026)`. -/
def tailBranch98401 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33125937026) (Tr.node (17179869184, 30976845997) (Tr.node (17179869184,
    30133193654) (Tr.node (17179869184, 29590262130) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502677756) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29782273618) (Tr.node (17179869184, 29458485083) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524781717) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30351246686) (Tr.node (17179869184, 29617761200) (Tr.node (17179869184, 29450422993) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514883805) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30001452064) (Tr.node (17179869184, 29485640513) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552155133) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33110488313)`. -/
def tailBranch98415 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33110488313) (Tr.node (17179869184, 30975050005) (Tr.node (17179869184,
    30132765539) (Tr.node (17179869184, 29590119174) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502675576) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29782220255) (Tr.node (17179869184, 29458452604) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524779726) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30350482212) (Tr.node (17179869184, 29617507492) (Tr.node (17179869184, 29450422595) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514860189) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30001439343) (Tr.node (17179869184, 29485551737) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552154768) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33100758570)`. -/
def tailBranch98429 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33100758570) (Tr.node (17179869184, 30972501897) (Tr.node (17179869184,
    30132217157) (Tr.node (17179869184, 29589997904) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502674639) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29782186140) (Tr.node (17179869184, 29458415374) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524775391) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30349936330) (Tr.node (17179869184, 29617253857) (Tr.node (17179869184, 29450422523) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514830594) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30001436685) (Tr.node (17179869184, 29485462974) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552152829) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33091050522)`. -/
def tailBranch98443 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33091050522) (Tr.node (17179869184, 30969956441) (Tr.node (17179869184,
    30131669052) (Tr.node (17179869184, 29589876663) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502673703) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29782152037) (Tr.node (17179869184, 29458378150) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524771056) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30349390819) (Tr.node (17179869184, 29617000293) (Tr.node (17179869184, 29450422451) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514801005) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30001434029) (Tr.node (17179869184, 29485374224) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552150890) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33075732997)`. -/
def tailBranch98457 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33075732997) (Tr.node (17179869184, 30967413633) (Tr.node (17179869184,
    30130986095) (Tr.node (17179869184, 29589775305) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502671524) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29782098741) (Tr.node (17179869184, 29458340931) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524769066) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30348628223) (Tr.node (17179869184, 29616708699) (Tr.node (17179869184, 29450422442) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514777399) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30001433937) (Tr.node (17179869184, 29485293775) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552148952) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33060449472)`. -/
def tailBranch98471 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33060449472) (Tr.node (17179869184, 30965622966) (Tr.node (17179869184,
    30130438478) (Tr.node (17179869184, 29589692043) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502667585) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29782064654) (Tr.node (17179869184, 29458308469) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524767075) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30348083317) (Tr.node (17179869184, 29616455269) (Tr.node (17179869184, 29450422370) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514759099) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30001428937) (Tr.node (17179869184, 29485221218) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552148586) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33050783892)`. -/
def tailBranch98485 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33050783892) (Tr.node (17179869184, 30963834157) (Tr.node (17179869184,
    30130011155) (Tr.node (17179869184, 29589590741) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502665406) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29782011401) (Tr.node (17179869184, 29458271261) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524762745) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30347538780) (Tr.node (17179869184, 29616163853) (Tr.node (17179869184, 29450422361) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514740803) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30001423939) (Tr.node (17179869184, 29485156141) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552146650) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33041139671)`. -/
def tailBranch98499 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33041139671) (Tr.node (17179869184, 30962047202) (Tr.node (17179869184,
    30129584048) (Tr.node (17179869184, 29589489463) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502663227) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29781958165) (Tr.node (17179869184, 29458234058) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524758415) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30346994612) (Tr.node (17179869184, 29615872519) (Tr.node (17179869184, 29450422352) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514722510) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30001418944) (Tr.node (17179869184, 29485091075) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552144714) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33035797925)`. -/
def tailBranch98513 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33035797925) (Tr.node (17179869184, 30959517453) (Tr.node (17179869184,
    30129157155) (Tr.node (17179869184, 29589406255) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502659291) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29781924101) (Tr.node (17179869184, 29458191789) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524750848) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30346234557) (Tr.node (17179869184, 29615581267) (Tr.node (17179869184, 29450422280) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514708844) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30001401610) (Tr.node (17179869184, 29485026018) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552139971) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33033486242)`. -/
def tailBranch98527 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33033486242) (Tr.node (17179869184, 30956118072) (Tr.node (17179869184,
    30128835356) (Tr.node (17179869184, 29589305032) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502657113) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29781870908) (Tr.node (17179869184, 29458149526) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524746519) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30345222996) (Tr.node (17179869184, 29615328093) (Tr.node (17179869184, 29450421882) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514699130) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30001384283) (Tr.node (17179869184, 29484968030) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552135230) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33028175929)`. -/
def tailBranch98541 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33028175929) (Tr.node (17179869184, 30953592718) (Tr.node (17179869184,
    30128408948) (Tr.node (17179869184, 29589221860) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502653178) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29781817732) (Tr.node (17179869184, 29458112337) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524744529) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30344463811) (Tr.node (17179869184, 29615110311) (Tr.node (17179869184, 29450421484) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514689417) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30001379286) (Tr.node (17179869184, 29484902994) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552126451) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33022877248)`. -/
def tailBranch98555 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33022877248) (Tr.node (17179869184, 30951069972) (Tr.node (17179869184,
    30127982754) (Tr.node (17179869184, 29589138709) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502649244) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29781764574) (Tr.node (17179869184, 29458075154) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524742539) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30343705138) (Tr.node (17179869184, 29614892590) (Tr.node (17179869184, 29450421087) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514679707) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30001374291) (Tr.node (17179869184, 29484837968) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552117674) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33013391592)`. -/
def tailBranch98569 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33013391592) (Tr.node (17179869184, 30949288737) (Tr.node (17179869184,
    30127661341) (Tr.node (17179869184, 29589055579) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502647066) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29781730539) (Tr.node (17179869184, 29458042719) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524741990) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30343162139) (Tr.node (17179869184, 29614707561) (Tr.node (17179869184, 29450420689) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514669998) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30001374195) (Tr.node (17179869184, 29484765495) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552112935) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33008108202)`. -/
def tailBranch98583 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33008108202) (Tr.node (17179869184, 30948119170) (Tr.node (17179869184,
    30127235631) (Tr.node (17179869184, 29588954470) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502646130) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29781677423) (Tr.node (17179869184, 29458014705) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524740002) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30342404646) (Tr.node (17179869184, 29614552550) (Tr.node (17179869184, 29450420617) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514656347) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30001371594) (Tr.node (17179869184, 29484700488) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552108196) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33002836309)`. -/
def tailBranch98597 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33002836309) (Tr.node (17179869184, 30947432225) (Tr.node (17179869184,
    30126691119) (Tr.node (17179869184, 29588871377) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502645918) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29781601014) (Tr.node (17179869184, 29457990790) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524738013) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30341862246) (Tr.node (17179869184, 29614424888) (Tr.node (17179869184, 29450420608) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514638086) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30001371498) (Tr.node (17179869184, 29484628038) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552106259) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32997575865)`. -/
def tailBranch98611 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32997575865) (Tr.node (17179869184, 30946745985) (Tr.node (17179869184,
    30126146880) (Tr.node (17179869184, 29588788303) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502645706) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29781524632) (Tr.node (17179869184, 29457966877) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524736026) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30341320212) (Tr.node (17179869184, 29614297261) (Tr.node (17179869184, 29450420599) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514619828) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30001371403) (Tr.node (17179869184, 29484555600) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552104322) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32988203348)`. -/
def tailBranch98625 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32988203348) (Tr.node (17179869184, 30945581141) (Tr.node (17179869184,
    30125721697) (Tr.node (17179869184, 29588721463) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502645494) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29781420772) (Tr.node (17179869184, 29457946736) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524735476) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30340778542) (Tr.node (17179869184, 29614194303) (Tr.node (17179869184, 29450420392) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514606183) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30001366435) (Tr.node (17179869184, 29484490620) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552102386) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32982958025)`. -/
def tailBranch98639 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32982958025) (Tr.node (17179869184, 30943813175) (Tr.node (17179869184,
    30125296727) (Tr.node (17179869184, 29588654640) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502645492) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29781344431) (Tr.node (17179869184, 29457930042) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524734927) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30340023557) (Tr.node (17179869184, 29614066756) (Tr.node (17179869184, 29450419723) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514587932) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30001366339) (Tr.node (17179869184, 29484425649) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552097654) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32973636069)`. -/
def tailBranch98653 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32973636069) (Tr.node (17179869184, 30942047022) (Tr.node (17179869184,
    30124975939) (Tr.node (17179869184, 29588571637) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502645185) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29781240650) (Tr.node (17179869184, 29457913350) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524734921) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30339482484) (Tr.node (17179869184, 29613963850) (Tr.node (17179869184, 29450418331) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514564410) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30001366243) (Tr.node (17179869184, 29484353246) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552095718) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32964334182)`. -/
def tailBranch98667 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32964334182) (Tr.node (17179869184, 30940282677) (Tr.node (17179869184,
    30124655312) (Tr.node (17179869184, 29588488654) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502644878) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29781136903) (Tr.node (17179869184, 29457896661) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524734916) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30338941774) (Tr.node (17179869184, 29613860974) (Tr.node (17179869184, 29450416939) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514540891) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30001366147) (Tr.node (17179869184, 29484280853) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552093783) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32949840297)`. -/
def tailBranch98681 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32949840297) (Tr.node (17179869184, 30939120941) (Tr.node (17179869184,
    30124424072) (Tr.node (17179869184, 29588387758) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502643753) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29781033190) (Tr.node (17179869184, 29457876533) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524734367) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30338578984) (Tr.node (17179869184, 29613758126) (Tr.node (17179869184, 29450414563) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514511437) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30001361198) (Tr.node (17179869184, 29484215911) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552089055) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32940568365)`. -/
def tailBranch98695 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32940568365) (Tr.node (17179869184, 30938435519) (Tr.node (17179869184,
    30124103813) (Tr.node (17179869184, 29588286886) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502643447) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29780897898) (Tr.node (17179869184, 29457852645) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524732385) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30338358564) (Tr.node (17179869184, 29613677241) (Tr.node (17179869184, 29450413172) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514481989) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30001361101) (Tr.node (17179869184, 29484143541) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552087120) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32926148803)`. -/
def tailBranch98709 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32926148803) (Tr.node (17179869184, 30937276704) (Tr.node (17179869184,
    30123872763) (Tr.node (17179869184, 29588166372) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502642322) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29780794244) (Tr.node (17179869184, 29457832522) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524730402) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30338245105) (Tr.node (17179869184, 29613615675) (Tr.node (17179869184, 29450412503) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514445942) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30001356159) (Tr.node (17179869184, 29484078617) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552085186) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32911760019)`. -/
def tailBranch98723 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32911760019) (Tr.node (17179869184, 30936119070) (Tr.node (17179869184,
    30123641829) (Tr.node (17179869184, 29588045887) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502641198) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29780690624) (Tr.node (17179869184, 29457812402) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524728420) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30338131722) (Tr.node (17179869184, 29613554125) (Tr.node (17179869184, 29450411834) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514409902) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30001351219) (Tr.node (17179869184, 29484013702) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552083251) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32902527804)`. -/
def tailBranch98737 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32902527804) (Tr.node (17179869184, 30934962616) (Tr.node (17179869184,
    30123322145) (Tr.node (17179869184, 29587904035) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502638744) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29780614401) (Tr.node (17179869184, 29457792284) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524724116) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30338089950) (Tr.node (17179869184, 29613509245) (Tr.node (17179869184, 29450410443) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514373868) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30001334141) (Tr.node (17179869184, 29483955825) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552078530) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32888212262)`. -/
def tailBranch98751 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32888212262) (Tr.node (17179869184, 30933213076) (Tr.node (17179869184,
    30123091400) (Tr.node (17179869184, 29587783605) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502636291) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29780561363) (Tr.node (17179869184, 29457768411) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524722134) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30338048207) (Tr.node (17179869184, 29613447735) (Tr.node (17179869184, 29450408070) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514330578) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30001297647) (Tr.node (17179869184, 29483904579) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552069802) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32879009580)`. -/
def tailBranch98765 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32879009580) (Tr.node (17179869184, 30932058432) (Tr.node (17179869184,
    30122860770) (Tr.node (17179869184, 29587682835) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502635167) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29780527306) (Tr.node (17179869184, 29457740463) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524721585) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30338042982) (Tr.node (17179869184, 29613366994) (Tr.node (17179869184, 29450406680) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514294556) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30001234477) (Tr.node (17179869184, 29483853340) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552055845) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32869826376)`. -/
def tailBranch98779 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32869826376) (Tr.node (17179869184, 30930904961) (Tr.node (17179869184,
    30122630255) (Tr.node (17179869184, 29587582090) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502634043) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29780493261) (Tr.node (17179869184, 29457712519) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524721036) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30338037761) (Tr.node (17179869184, 29613286275) (Tr.node (17179869184, 29450405290) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514258541) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30001171332) (Tr.node (17179869184, 29483802110) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552041892) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32864600940)`. -/
def tailBranch98793 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32864600940) (Tr.node (17179869184, 30929162073) (Tr.node (17179869184,
    30122399855) (Tr.node (17179869184, 29587461759) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502633736) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29780459226) (Tr.node (17179869184, 29457680180) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524719056) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30337996173) (Tr.node (17179869184, 29613183738) (Tr.node (17179869184, 29450403900) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514229121) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30001134863) (Tr.node (17179869184, 29483757102) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552033167) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32855465888)`. -/
def tailBranch98807 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32855465888) (Tr.node (17179869184, 30928010403) (Tr.node (17179869184,
    30122081156) (Tr.node (17179869184, 29587361058) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502632613) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29780406279) (Tr.node (17179869184, 29457652243) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524717077) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30337990946) (Tr.node (17179869184, 29613081230) (Tr.node (17179869184, 29450401528) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514193119) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30001117781) (Tr.node (17179869184, 29483705888) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552019221) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32846350048)`. -/
def tailBranch98821 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32846350048) (Tr.node (17179869184, 30927327082) (Tr.node (17179869184,
    30121850944) (Tr.node (17179869184, 29587260383) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502632306) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29780372261) (Tr.node (17179869184, 29457628384) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524712782) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30337987445) (Tr.node (17179869184, 29613000568) (Tr.node (17179869184, 29450400138) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514163709) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30001100706) (Tr.node (17179869184, 29483648069) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552010498) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32837253338)`. -/
def tailBranch98835 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32837253338) (Tr.node (17179869184, 30926644452) (Tr.node (17179869184,
    30121620847) (Tr.node (17179869184, 29587159732) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502631999) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29780338255) (Tr.node (17179869184, 29457604529) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524708488) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30337983948) (Tr.node (17179869184, 29612919929) (Tr.node (17179869184, 29450398748) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514134304) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30001083638) (Tr.node (17179869184, 29483590259) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29552001778) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32828175679)`. -/
def tailBranch98849 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32828175679) (Tr.node (17179869184, 30925497339) (Tr.node (17179869184,
    30121464742) (Tr.node (17179869184, 29587076940) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502631996) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29780285374) (Tr.node (17179869184, 29457584428) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524704194) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30337978756) (Tr.node (17179869184, 29612839312) (Tr.node (17179869184, 29450398080) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514098324) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30001066576) (Tr.node (17179869184, 29483539066) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29551997058) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32822976804)`. -/
def tailBranch98863 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32822976804) (Tr.node (17179869184, 30924351384) (Tr.node (17179869184,
    30121368268) (Tr.node (17179869184, 29586976343) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502631788) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29780232510) (Tr.node (17179869184, 29457567759) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524702215) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30337937520) (Tr.node (17179869184, 29612758718) (Tr.node (17179869184, 29450396691) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514062351) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30001061605) (Tr.node (17179869184, 29483494086) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29551995119) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32813946156)`. -/
def tailBranch98877 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32813946156) (Tr.node (17179869184, 30923670003) (Tr.node (17179869184,
    30121317107) (Tr.node (17179869184, 29586893587) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502631580) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29780198526) (Tr.node (17179869184, 29457554201) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524697924) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30337896311) (Tr.node (17179869184, 29612656380) (Tr.node (17179869184, 29450394321) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514019146) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30001056636) (Tr.node (17179869184, 29483454917) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29551993180) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32804934303)`. -/
def tailBranch98891 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32804934303) (Tr.node (17179869184, 30922989309) (Tr.node (17179869184,
    30121265972) (Tr.node (17179869184, 29586810852) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502631372) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29780164553) (Tr.node (17179869184, 29457540645) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524693634) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30337855129) (Tr.node (17179869184, 29612554071) (Tr.node (17179869184, 29450391952) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29513975948) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30001051669) (Tr.node (17179869184, 29483415753) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29551991242) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32799754090)`. -/
def tailBranch98905 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32799754090) (Tr.node (17179869184, 30921847866) (Tr.node (17179869184,
    30121245847) (Tr.node (17179869184, 29586710338) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502631370) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29780111755) (Tr.node (17179869184, 29457527091) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524691655) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30337849914) (Tr.node (17179869184, 29612473534) (Tr.node (17179869184, 29450390563) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29513924862) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30001046704) (Tr.node (17179869184, 29483376595) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29551990866) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32797342132)`. -/
def tailBranch98919 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32797342132) (Tr.node (17179869184, 30921168136) (Tr.node (17179869184,
    30121194781) (Tr.node (17179869184, 29586590329) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502631063) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29780058975) (Tr.node (17179869184, 29457510433) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524687367) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30337846512) (Tr.node (17179869184, 29612371289) (Tr.node (17179869184, 29450389175) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29513865230) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30001029700) (Tr.node (17179869184, 29483342841) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29551990839) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32792190115)`. -/
def tailBranch98933 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32792190115) (Tr.node (17179869184, 30920029508) (Tr.node (17179869184,
    30121098675) (Tr.node (17179869184, 29586470349) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502631061) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29780025025) (Tr.node (17179869184, 29457493778) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524685389) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30337841316) (Tr.node (17179869184, 29612269073) (Tr.node (17179869184, 29450386807) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29513796394) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30001024736) (Tr.node (17179869184, 29483309091) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29551989947) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32787048732)`. -/
def tailBranch98947 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32787048732) (Tr.node (17179869184, 30918892023) (Tr.node (17179869184,
    30121002617) (Tr.node (17179869184, 29586350399) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502631059) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779991086) (Tr.node (17179869184, 29457477125) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524683411) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30337836124) (Tr.node (17179869184, 29612166885) (Tr.node (17179869184, 29450384439) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29513727571) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30001019773) (Tr.node (17179869184, 29483275347) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29551989055) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32784642515)`. -/
def tailBranch98961 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32784642515) (Tr.node (17179869184, 30918213536) (Tr.node (17179869184,
    30120847523) (Tr.node (17179869184, 29586249970) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502630851) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779971822) (Tr.node (17179869184, 29457463577) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524682860) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30337795254) (Tr.node (17179869184, 29612086421) (Tr.node (17179869184, 29450380833) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29513667967) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30001002803) (Tr.node (17179869184, 29483246601) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29551988163) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32782241245)`. -/
def tailBranch98975 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32782241245) (Tr.node (17179869184, 30917078845) (Tr.node (17179869184,
    30120751535) (Tr.node (17179869184, 29586167324) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502629930) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779963100) (Tr.node (17179869184, 29457452813) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524682309) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30337790056) (Tr.node (17179869184, 29612025078) (Tr.node (17179869184, 29450378466) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29513599170) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30000997841) (Tr.node (17179869184, 29483212868) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29551988135) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32777144720)`. -/
def tailBranch98989 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32777144720) (Tr.node (17179869184, 30915945290) (Tr.node (17179869184,
    30120655593) (Tr.node (17179869184, 29586066949) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502627788) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779960794) (Tr.node (17179869184, 29457444513) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524682303) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30337786715) (Tr.node (17179869184, 29611980257) (Tr.node (17179869184, 29450374861) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29513530385) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30000992881) (Tr.node (17179869184, 29483184130) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29551987762) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32772058629)`. -/
def tailBranch99003 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32772058629) (Tr.node (17179869184, 30914812869) (Tr.node (17179869184,
    30120559699) (Tr.node (17179869184, 29585966600) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502625646) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779958489) (Tr.node (17179869184, 29457436215) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524682297) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30337783376) (Tr.node (17179869184, 29611935448) (Tr.node (17179869184, 29450371257) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29513461612) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30000987923) (Tr.node (17179869184, 29483155396) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29551987388) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32769663118)`. -/
def tailBranch99017 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32769663118) (Tr.node (17179869184, 30914135901) (Tr.node (17179869184,
    30120463852) (Tr.node (17179869184, 29585846822) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502624725) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779949781) (Tr.node (17179869184, 29457430059) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524681956) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30337778214) (Tr.node (17179869184, 29611874166) (Tr.node (17179869184, 29450368890) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29513382998) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30000970997) (Tr.node (17179869184, 29483126666) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29551985461) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32767272492)`. -/
def tailBranch99031 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32767272492) (Tr.node (17179869184, 30913797305) (Tr.node (17179869184,
    30120309272) (Tr.node (17179869184, 29585746517) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502622585) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779941076) (Tr.node (17179869184, 29457423904) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524680401) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30337737686) (Tr.node (17179869184, 29611829379) (Tr.node (17179869184, 29450367502) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29513314248) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30000954078) (Tr.node (17179869184, 29483092956) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29551985088) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32762230327)`. -/
def tailBranch99045 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32762230327) (Tr.node (17179869184, 30913122080) (Tr.node (17179869184,
    30120213494) (Tr.node (17179869184, 29585646237) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502621664) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779932374) (Tr.node (17179869184, 29457419572) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524680060) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30337732518) (Tr.node (17179869184, 29611768136) (Tr.node (17179869184, 29450366114) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29513235663) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30000949119) (Tr.node (17179869184, 29483064234) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29551983162) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32757198399)`. -/
def tailBranch99059 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32757198399) (Tr.node (17179869184, 30912447528) (Tr.node (17179869184,
    30120117763) (Tr.node (17179869184, 29585545981) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502620743) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779923675) (Tr.node (17179869184, 29457415240) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524679719) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30337727353) (Tr.node (17179869184, 29611706911) (Tr.node (17179869184, 29450364726) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29513157092) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30000944162) (Tr.node (17179869184, 29483035517) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29551981237) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32754813550)`. -/
def tailBranch99073 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32754813550) (Tr.node (17179869184, 30912109387) (Tr.node (17179869184,
    30120066750) (Tr.node (17179869184, 29585445750) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502619823) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779921368) (Tr.node (17179869184, 29457412411) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524679713) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30337686974) (Tr.node (17179869184, 29611662153) (Tr.node (17179869184, 29450362361) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29513068037) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30000939207) (Tr.node (17179869184, 29483001823) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29551980864) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32749808279)`. -/
def tailBranch99087 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32749808279) (Tr.node (17179869184, 30911436565) (Tr.node (17179869184,
    30119971140) (Tr.node (17179869184, 29585363232) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502619615) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779912677) (Tr.node (17179869184, 29457409583) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524679372) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30337578168) (Tr.node (17179869184, 29611600967) (Tr.node (17179869184, 29450360973) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29512989492) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30000939090) (Tr.node (17179869184, 29482973114) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29551980490) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32744813111)`. -/
def tailBranch99101 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32744813111) (Tr.node (17179869184, 30910316054) (Tr.node (17179869184,
    30119817101) (Tr.node (17179869184, 29585263055) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502618695) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779893526) (Tr.node (17179869184, 29457405253) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524679031) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30337469435) (Tr.node (17179869184, 29611556229) (Tr.node (17179869184, 29450358609) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29512900470) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30000936724) (Tr.node (17179869184, 29482948989) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29551978567) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32739828003)`. -/
def tailBranch99115 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32739828003) (Tr.node (17179869184, 30909196653) (Tr.node (17179869184,
    30119663138) (Tr.node (17179869184, 29585162902) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502617775) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779874381) (Tr.node (17179869184, 29457400924) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524678691) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30337360772) (Tr.node (17179869184, 29611511504) (Tr.node (17179869184, 29450356245) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29512811464) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30000934360) (Tr.node (17179869184, 29482924867) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29551976645) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32737449453)`. -/
def tailBranch99129 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32737449453) (Tr.node (17179869184, 30908525056) (Tr.node (17179869184,
    30119437033) (Tr.node (17179869184, 29585043398) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502616856) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779865693) (Tr.node (17179869184, 29457398096) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524677140) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30337252182) (Tr.node (17179869184, 29611450379) (Tr.node (17179869184, 29450352647) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29512711333) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30000934243) (Tr.node (17179869184, 29482904929) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29551976271) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32732490496)`. -/
def tailBranch99143 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32732490496) (Tr.node (17179869184, 30908186943) (Tr.node (17179869184,
    30119211040) (Tr.node (17179869184, 29584902846) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502616647) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779846565) (Tr.node (17179869184, 29457395269) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524673507) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30337042517) (Tr.node (17179869184, 29611405675) (Tr.node (17179869184, 29450347557) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29512611221) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30000931883) (Tr.node (17179869184, 29482884994) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29551976244) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32724029700)`. -/
def tailBranch99157 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32724029700) (Tr.node (17179869184, 30907517058) (Tr.node (17179869184,
    30119057240) (Tr.node (17179869184, 29584783396) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502616645) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779812939) (Tr.node (17179869184, 29457392442) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524671957) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30336934013) (Tr.node (17179869184, 29611374821) (Tr.node (17179869184, 29450343960) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29512499336) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30000929524) (Tr.node (17179869184, 29482860885) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29551975364) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32715585808)`. -/
def tailBranch99171 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32715585808) (Tr.node (17179869184, 30906847835) (Tr.node (17179869184,
    30118903515) (Tr.node (17179869184, 29584663975) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502616643) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779779324) (Tr.node (17179869184, 29457389615) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524670408) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30336825581) (Tr.node (17179869184, 29611343975) (Tr.node (17179869184, 29450340363) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29512387472) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30000927165) (Tr.node (17179869184, 29482836779) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29551974485) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32710644406)`. -/
def tailBranch99185 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32710644406) (Tr.node (17179869184, 30906510179) (Tr.node (17179869184,
    30118808031) (Tr.node (17179869184, 29584523537) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502616342) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779727176) (Tr.node (17179869184, 29457387970) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524670067) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30336717219) (Tr.node (17179869184, 29611313137) (Tr.node (17179869184, 29450338000) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29512287409) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30000915537) (Tr.node (17179869184, 29482808106) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29551974458) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32708264387)`. -/
def tailBranch99199 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32708264387) (Tr.node (17179869184, 30906172856) (Tr.node (17179869184,
    30118654489) (Tr.node (17179869184, 29584383133) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502616340) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779693577) (Tr.node (17179869184, 29457385144) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524668518) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30336676774) (Tr.node (17179869184, 29611268496) (Tr.node (17179869184, 29450334404) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29512198484) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30000903914) (Tr.node (17179869184, 29482784007) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29551974431) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32703348586)`. -/
def tailBranch99213 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32703348586) (Tr.node (17179869184, 30906054084) (Tr.node (17179869184,
    30118559074) (Tr.node (17179869184, 29584263790) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502616039) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779674460) (Tr.node (17179869184, 29457380821) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524664891) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30336568609) (Tr.node (17179869184, 29611223867) (Tr.node (17179869184, 29450329318) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29512120038) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30000876026) (Tr.node (17179869184, 29482759912) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29551974404) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32698442530)`. -/
def tailBranch99227 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32698442530) (Tr.node (17179869184, 30905935429) (Tr.node (17179869184,
    30118463705) (Tr.node (17179869184, 29584144476) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502615738) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779655349) (Tr.node (17179869184, 29457376498) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524661264) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30336460515) (Tr.node (17179869184, 29611179250) (Tr.node (17179869184, 29450324233) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29512041606) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30000848148) (Tr.node (17179869184, 29482735820) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29551974378) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32696068409)`. -/
def tailBranch99241 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32696068409) (Tr.node (17179869184, 30905816890) (Tr.node (17179869184,
    30118310452) (Tr.node (17179869184, 29584004186) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502615438) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779646651) (Tr.node (17179869184, 29457373673) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524659716) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30336252346) (Tr.node (17179869184, 29611134646) (Tr.node (17179869184, 29450320638) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29511963188) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30000797040) (Tr.node (17179869184, 29482715902) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29551973500) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32691187588)`. -/
def tailBranch99255 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32691187588) (Tr.node (17179869184, 30905481696) (Tr.node (17179869184,
    30118085729) (Tr.node (17179869184, 29583841234) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502615137) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779644317) (Tr.node (17179869184, 29457372028) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524656091) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30336044312) (Tr.node (17179869184, 29611073729) (Tr.node (17179869184, 29450318276) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29511894581) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30000769177) (Tr.node (17179869184, 29482695987) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29551970578) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32686316385)`. -/
def tailBranch99269 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32686316385) (Tr.node (17179869184, 30905363231) (Tr.node (17179869184,
    30117861116) (Tr.node (17179869184, 29583653936) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502615135) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779635627) (Tr.node (17179869184, 29457369204) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524649522) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30335936321) (Tr.node (17179869184, 29610993975) (Tr.node (17179869184, 29450315914) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29511816193) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30000718119) (Tr.node (17179869184, 29482676074) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29551969701) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32681454761)`. -/
def tailBranch99283 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32681454761) (Tr.node (17179869184, 30905244883) (Tr.node (17179869184,
    30117636612) (Tr.node (17179869184, 29583466683) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502615133) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779626940) (Tr.node (17179869184, 29457366381) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524642953) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30335828400) (Tr.node (17179869184, 29610914243) (Tr.node (17179869184, 29450313552) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29511737818) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30000667081) (Tr.node (17179869184, 29482656165) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29551968824) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32673236257)`. -/
def tailBranch99297 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32673236257) (Tr.node (17179869184, 30905232772) (Tr.node (17179869184,
    30117327263) (Tr.node (17179869184, 29583253417) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502614832) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779618256) (Tr.node (17179869184, 29457364736) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524639330) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30335787871) (Tr.node (17179869184, 29610853367) (Tr.node (17179869184, 29450311191) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29511649018) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30000585930) (Tr.node (17179869184, 29482632094) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29551968797) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32668387953)`. -/
def tailBranch99311 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32668387953) (Tr.node (17179869184, 30905217529) (Tr.node (17179869184,
    30116919601) (Tr.node (17179869184, 29583012459) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502613732) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779599207) (Tr.node (17179869184, 29457363953) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524637781) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30335782352) (Tr.node (17179869184, 29610792509) (Tr.node (17179869184, 29450309804) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29511570669) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30000534921) (Tr.node (17179869184, 29482603468) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29551968770) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch99325 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32666017655) (Tr.node (17179869184, 30335741910) (Tr.node
    (17179869184, 29610747950) (Tr.node (17179869184, 29450307443) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29511481902) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000507074) (Tr.node (17179869184, 29482574847) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551967894) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30905090426) (Tr.node (17179869184, 29779590526) (Tr.node (17179869184,
    29457363716) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524637438) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30116400198) (Tr.node (17179869184, 29502611329)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29582771559) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch99339 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32663651982) (Tr.node (17179869184, 30335701493) (Tr.node
    (17179869184, 29610703404) (Tr.node (17179869184, 29450305083) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29511393151) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000479238) (Tr.node (17179869184, 29482546229) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551967018) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30904963446) (Tr.node (17179869184, 29779581848) (Tr.node (17179869184,
    29457363479) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524637095) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30115881048) (Tr.node (17179869184, 29502608926)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29582530719) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch99353 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32661290916) (Tr.node (17179869184, 30335594194) (Tr.node
    (17179869184, 29610672607) (Tr.node (17179869184, 29450303695) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29511293339) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000467585) (Tr.node (17179869184, 29482512667) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551964105) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30904836590) (Tr.node (17179869184, 29779579509) (Tr.node (17179869184,
    29457363471) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524636752) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30115236893) (Tr.node (17179869184, 29502607826)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29582317641) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch99367 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32660515291) (Tr.node (17179869184, 30335388143) (Tr.node
    (17179869184, 29610653024) (Tr.node (17179869184, 29450303024) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29511193545) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000465174) (Tr.node (17179869184, 29482484057) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551963229) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30904709858) (Tr.node (17179869184, 29779570839) (Tr.node (17179869184,
    29457363376) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524636747) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30114593052) (Tr.node (17179869184, 29502605424)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29582076925) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch99381 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32660463599) (Tr.node (17179869184, 30335182226) (Tr.node
    (17179869184, 29610622247) (Tr.node (17179869184, 29450302811) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29511093768) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000465080) (Tr.node (17179869184, 29482450506) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551963202) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30904694465) (Tr.node (17179869184, 29779562172) (Tr.node (17179869184,
    29457362879) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524636404) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30113811014) (Tr.node (17179869184, 29502603023)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29581806901) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch99395 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32660412007) (Tr.node (17179869184, 30334976442) (Tr.node
    (17179869184, 29610591480) (Tr.node (17179869184, 29450302599) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29510994010) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000464986) (Tr.node (17179869184, 29482416960) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551963175) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30904679087) (Tr.node (17179869184, 29779553508) (Tr.node (17179869184,
    29457362382) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524636062) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30113029358) (Tr.node (17179869184, 29502600622)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29581536943) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch99409 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32660234107) (Tr.node (17179869184, 30334640521) (Tr.node
    (17179869184, 29610547016) (Tr.node (17179869184, 29450302588) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29510882558) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000464892) (Tr.node (17179869184, 29482378081) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551962300) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30904663725) (Tr.node (17179869184, 29779551168) (Tr.node (17179869184,
    29457361885) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524635719) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30112386329) (Tr.node (17179869184, 29502596421)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29581296389) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch99423 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32660183280) (Tr.node (17179869184, 30334434930) (Tr.node
    (17179869184, 29610516262) (Tr.node (17179869184, 29450302577) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29510758769) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000460215) (Tr.node (17179869184, 29482344544) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551962273) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30904537963) (Tr.node (17179869184, 29779548829) (Tr.node (17179869184,
    29457361790) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524635714) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30111868293) (Tr.node (17179869184, 29502592221)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29581026570) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch99437 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32660007112) (Tr.node (17179869184, 30334327727) (Tr.node
    (17179869184, 29610485517) (Tr.node (17179869184, 29450302512) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29510647355) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000444079) (Tr.node (17179869184, 29482315952) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551961908) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30904195896) (Tr.node (17179869184, 29779540179) (Tr.node (17179869184,
    29457361695) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524635372) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30111461651) (Tr.node (17179869184, 29502585721)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29580786126) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch99451 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32659831283) (Tr.node (17179869184, 30334220593) (Tr.node
    (17179869184, 29610454780) (Tr.node (17179869184, 29450302447) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29510535960) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000427949) (Tr.node (17179869184, 29482287365) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551961543) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30903854160) (Tr.node (17179869184, 29779531532) (Tr.node (17179869184,
    29457361600) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524635030) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30111055207) (Tr.node (17179869184, 29502579223)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29580545741) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch99465 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32659781853) (Tr.node (17179869184, 30334179952) (Tr.node
    (17179869184, 29610435216) (Tr.node (17179869184, 29450302072) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29510436280) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000393514) (Tr.node (17179869184, 29482253844) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551961178) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30903191503) (Tr.node (17179869184, 29779512602) (Tr.node (17179869184,
    29457361593) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524633488) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30110648960) (Tr.node (17179869184, 29502569927)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29580333013) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch99479 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32659732517) (Tr.node (17179869184, 30334073010) (Tr.node
    (17179869184, 29610424307) (Tr.node (17179869184, 29450301130) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29510324926) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000377391) (Tr.node (17179869184, 29482225265) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551961151) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30902103550) (Tr.node (17179869184, 29779479423) (Tr.node (17179869184,
    29457361357) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524631947) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30110242911) (Tr.node (17179869184, 29502557337)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29580146240) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch99493 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32658993817) (Tr.node (17179869184, 30334032388) (Tr.node
    (17179869184, 29610404756) (Tr.node (17179869184, 29450299366) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29510213593) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000342992) (Tr.node (17179869184, 29482201232) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551960280) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30901016647) (Tr.node (17179869184, 29779428037) (Tr.node (17179869184,
    29457361349) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524628346) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30109726360) (Tr.node (17179869184, 29502548044)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29579959512) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch99507 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32658256525) (Tr.node (17179869184, 30333991793) (Tr.node
    (17179869184, 29610385211) (Tr.node (17179869184, 29450297603) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29510102279) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000308606) (Tr.node (17179869184, 29482177202) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551959410) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30899930794) (Tr.node (17179869184, 29779376668) (Tr.node (17179869184,
    29457361341) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524624745) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30109210060) (Tr.node (17179869184, 29502538752)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29579772830) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch99521 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32657520636) (Tr.node (17179869184, 30333985973) (Tr.node
    (17179869184, 29610374307) (Tr.node (17179869184, 29450295839) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29509978660) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000249144) (Tr.node (17179869184, 29482153175) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551959382) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30899269614) (Tr.node (17179869184, 29779343511) (Tr.node (17179869184,
    29457361246) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524623204) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30108694011) (Tr.node (17179869184, 29502532257)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29579610380) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch99535 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32657470058) (Tr.node (17179869184, 30333980156) (Tr.node
    (17179869184, 29610369538) (Tr.node (17179869184, 29450294898) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29509867384) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000189704) (Tr.node (17179869184, 29482133298) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551958512) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30898186309) (Tr.node (17179869184, 29779324588) (Tr.node (17179869184,
    29457361152) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524622861) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30108054550) (Tr.node (17179869184, 29502528058)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29579470468) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch99549 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32657305508) (Tr.node (17179869184, 30333977790) (Tr.node
    (17179869184, 29610358642) (Tr.node (17179869184, 29450293956) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29509767797) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000130288) (Tr.node (17179869184, 29482117175) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551958485) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30896578306) (Tr.node (17179869184, 29779305671) (Tr.node (17179869184,
    29457360657) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524622856) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30107538944) (Tr.node (17179869184, 29502525656)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29579308103) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch99563 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32657141270) (Tr.node (17179869184, 30333975426) (Tr.node
    (17179869184, 29610347749) (Tr.node (17179869184, 29450293015) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29509668228) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000070895) (Tr.node (17179869184, 29482101055) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551958458) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30894971849) (Tr.node (17179869184, 29779286761) (Tr.node (17179869184,
    29457360161) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524622851) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30107023588) (Tr.node (17179869184, 29502523254)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29579145777) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch99577 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32656977342) (Tr.node (17179869184, 30333945411) (Tr.node
    (17179869184, 29610328244) (Tr.node (17179869184, 29450292639) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29509579693) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29999979706) (Tr.node (17179869184, 29482081188) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551958431) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30893890756) (Tr.node (17179869184, 29779253662) (Tr.node (17179869184,
    29457360067) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524622509) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30106618563) (Tr.node (17179869184, 29502522150)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29578983491) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch99591 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32656928727) (Tr.node (17179869184, 30333943042) (Tr.node
    (17179869184, 29610297644) (Tr.node (17179869184, 29450291698) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29509491173) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29999849965) (Tr.node (17179869184, 29482057183) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551958403) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30893230619) (Tr.node (17179869184, 29779234760) (Tr.node (17179869184,
    29457359572) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524622504) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30106103762) (Tr.node (17179869184, 29502521846)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29578821244) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch99605 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32656880203) (Tr.node (17179869184, 30333937305) (Tr.node
    (17179869184, 29610253469) (Tr.node (17179869184, 29450289937) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29509413032) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29999758833) (Tr.node (17179869184, 29482033183) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551957535) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30892887627) (Tr.node (17179869184, 29779226098) (Tr.node (17179869184,
    29457359477) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524622499) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30105699079) (Tr.node (17179869184, 29502520742)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29578681481) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch99619 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32656831770) (Tr.node (17179869184, 30333931571) (Tr.node
    (17179869184, 29610209306) (Tr.node (17179869184, 29450288176) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29509334904) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29999667737) (Tr.node (17179869184, 29482009185) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551956668) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30892544963) (Tr.node (17179869184, 29779217438) (Tr.node (17179869184,
    29457359382) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524622494) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30105294592) (Tr.node (17179869184, 29502519639)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29578541752) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch99633 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32656671888) (Tr.node (17179869184, 30333925841) (Tr.node
    (17179869184, 29610178725) (Tr.node (17179869184, 29450285340) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29509266502) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29999538179) (Tr.node (17179869184, 29481989328) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551953787) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30891887422) (Tr.node (17179869184, 29779215067) (Tr.node (17179869184,
    29457359375) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524622153) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30104986810) (Tr.node (17179869184, 29502518536)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29578422811) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch99647 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32656624145) (Tr.node (17179869184, 30333923502) (Tr.node
    (17179869184, 29610159231) (Tr.node (17179869184, 29450283580) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29509207175) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29999363441) (Tr.node (17179869184, 29481969474) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551952919) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30891545161) (Tr.node (17179869184, 29779215048) (Tr.node (17179869184,
    29457359141) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524622148) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30104679176) (Tr.node (17179869184, 29502518231)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29578283155) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch99661 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32656465780) (Tr.node (17179869184, 30333893822) (Tr.node
    (17179869184, 29610148335) (Tr.node (17179869184, 29450280745) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29509138799) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29999188770) (Tr.node (17179869184, 29481945489) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551950040) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30891415846) (Tr.node (17179869184, 29779213452) (Tr.node (17179869184,
    29457358906) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524621807) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30104275374) (Tr.node (17179869184, 29502518228)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29578164266) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch99675 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32656307711) (Tr.node (17179869184, 30333864161) (Tr.node
    (17179869184, 29610137442) (Tr.node (17179869184, 29450277911) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29509070435) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29999014166) (Tr.node (17179869184, 29481921507) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551947161) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30891286653) (Tr.node (17179869184, 29779211857) (Tr.node (17179869184,
    29457358672) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524621466) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30103871767) (Tr.node (17179869184, 29502518225)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29578045407) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch99689 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32655287570) (Tr.node (17179869184, 30333861811) (Tr.node
    (17179869184, 29610126552) (Tr.node (17179869184, 29450273748) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29509011136) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29998884760) (Tr.node (17179869184, 29481893008) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551941102) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30890945871) (Tr.node (17179869184, 29779204767) (Tr.node (17179869184,
    29457357899) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524621124) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30103359151) (Tr.node (17179869184, 29502518028)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29577945626) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch99703 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32652662568) (Tr.node (17179869184, 30333832216) (Tr.node
    (17179869184, 29610115665) (Tr.node (17179869184, 29450270915) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29508942798) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29998793767) (Tr.node (17179869184, 29481859601) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551938224) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30890605414) (Tr.node (17179869184, 29779188274) (Tr.node (17179869184,
    29457357665) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524621120) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30102955884) (Tr.node (17179869184, 29502518025)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29577845870) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch99717 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32650042432) (Tr.node (17179869184, 30333829860) (Tr.node
    (17179869184, 29610096209) (Tr.node (17179869184, 29450266754) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29508883519) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29998664477) (Tr.node (17179869184, 29481831110) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551935347) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30889954046) (Tr.node (17179869184, 29779158473) (Tr.node (17179869184,
    29457357657) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524620597) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30102552811) (Tr.node (17179869184, 29502518022)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29577727107) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch99731 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32647427143) (Tr.node (17179869184, 30333827507) (Tr.node
    (17179869184, 29610076758) (Tr.node (17179869184, 29450262593) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29508824251) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29998535237) (Tr.node (17179869184, 29481802622) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551932470) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30889303298) (Tr.node (17179869184, 29779128683) (Tr.node (17179869184,
    29457357649) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524620075) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30102149931) (Tr.node (17179869184, 29502518020)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29577608372) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch99745 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32646407725) (Tr.node (17179869184, 30333821925) (Tr.node
    (17179869184, 29610065876) (Tr.node (17179869184, 29450259760) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29508764993) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29998361064) (Tr.node (17179869184, 29481769232) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551931602) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30888653167) (Tr.node (17179869184, 29779081702) (Tr.node (17179869184,
    29457357555) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524620070) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30101638470) (Tr.node (17179869184, 29502517716)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29577489666) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch99759 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32643805683) (Tr.node (17179869184, 30333816347) (Tr.node
    (17179869184, 29610061089) (Tr.node (17179869184, 29450258000) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29508714142) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29998135310) (Tr.node (17179869184, 29481740753) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551931574) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30887594671) (Tr.node (17179869184, 29779013649) (Tr.node (17179869184,
    29457357547) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524620065) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30101005609) (Tr.node (17179869184, 29502517412)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29577389994) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch99773 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32638902624) (Tr.node (17179869184, 30333814013) (Tr.node
    (17179869184, 29610059927) (Tr.node (17179869184, 29450257059) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29508654906) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29997961254) (Tr.node (17179869184, 29481712277) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551931219) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30886945432) (Tr.node (17179869184, 29778920646) (Tr.node (17179869184,
    29457357454) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524619543) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30100373053) (Tr.node (17179869184, 29502517109)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29577271350) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch99787 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32634008570) (Tr.node (17179869184, 30333811680) (Tr.node
    (17179869184, 29610058766) (Tr.node (17179869184, 29450256117) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29508595681) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29997787264) (Tr.node (17179869184, 29481683806) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551930864) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30886296807) (Tr.node (17179869184, 29778827673) (Tr.node (17179869184,
    29457357360) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524619022) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30099740801) (Tr.node (17179869184, 29502516805)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29577152735) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch99801 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32626114751) (Tr.node (17179869184, 30333806136) (Tr.node
    (17179869184, 29610058765) (Tr.node (17179869184, 29450255176) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29508544855) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29997658193) (Tr.node (17179869184, 29481650438) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551930836) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30885956881) (Tr.node (17179869184, 29778734730) (Tr.node (17179869184,
    29457356868) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524617133) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30099230157) (Tr.node (17179869184, 29502515707)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29577013519) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch99815 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32614522438) (Tr.node (17179869184, 30333803814) (Tr.node
    (17179869184, 29610058764) (Tr.node (17179869184, 29450254799) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29508485652) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29997484356) (Tr.node (17179869184, 29481621975) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551930482) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30885617277) (Tr.node (17179869184, 29778613007) (Tr.node (17179869184,
    29457356774) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524613027) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30098828046) (Tr.node (17179869184, 29502515404)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29576894957) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch99829 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32606651331) (Tr.node (17179869184, 30333774683) (Tr.node
    (17179869184, 29610057466) (Tr.node (17179869184, 29450254732) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29508417439) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29997355368) (Tr.node (17179869184, 29481588618) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551928639) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30885486848) (Tr.node (17179869184, 29778458652) (Tr.node (17179869184,
    29457356680) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524611139) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30098521432) (Tr.node (17179869184, 29502515401)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29576776424) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch99843 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32598794574) (Tr.node (17179869184, 30333745571) (Tr.node
    (17179869184, 29610056167) (Tr.node (17179869184, 29450254666) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29508349237) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29997226430) (Tr.node (17179869184, 29481555267) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551926796) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30885356543) (Tr.node (17179869184, 29778304346) (Tr.node (17179869184,
    29457356586) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524609250) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30098214965) (Tr.node (17179869184, 29502515398)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29576657919) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch99857 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32590952115) (Tr.node (17179869184, 30333716477) (Tr.node
    (17179869184, 29610051120) (Tr.node (17179869184, 29450254289) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29508290063) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29997097542) (Tr.node (17179869184, 29481516637) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551926442) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30885018383) (Tr.node (17179869184, 29778182721) (Tr.node (17179869184,
    29457356578) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524607363) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30097990919) (Tr.node (17179869184, 29502515202)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29576518853) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch99871 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32583123902) (Tr.node (17179869184, 30333714139) (Tr.node
    (17179869184, 29610049822) (Tr.node (17179869184, 29450253349) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29508230899) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29997006741) (Tr.node (17179869184, 29481483295) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551924600) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30884680542) (Tr.node (17179869184, 29778089876) (Tr.node (17179869184,
    29457356346) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524606841) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30097836351) (Tr.node (17179869184, 29502515199)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29576400401) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch99885 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32571665895) (Tr.node (17179869184, 30333711802) (Tr.node
    (17179869184, 29610044779) (Tr.node (17179869184, 29450251593) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29508162737) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29996877967) (Tr.node (17179869184, 29481444678) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551924246) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30884038858) (Tr.node (17179869184, 29778021916) (Tr.node (17179869184,
    29457355577) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524604954) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30097738353) (Tr.node (17179869184, 29502515197)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29576300901) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch99899 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32560228626) (Tr.node (17179869184, 30333709466) (Tr.node
    (17179869184, 29610039738) (Tr.node (17179869184, 29450249837) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29508094587) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29996749244) (Tr.node (17179869184, 29481406067) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551923891) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30883397777) (Tr.node (17179869184, 29777953977) (Tr.node (17179869184,
    29457354809) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524603068) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30097640403) (Tr.node (17179869184, 29502515194)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29576201425) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch99913 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32544505313) (Tr.node (17179869184, 30333704065) (Tr.node
    (17179869184, 29610034698) (Tr.node (17179869184, 29450248897) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29508035451) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29996620569) (Tr.node (17179869184, 29481372738) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551922052) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30882357859) (Tr.node (17179869184, 29777861239) (Tr.node (17179869184,
    29457354040) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524602545) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30097586114) (Tr.node (17179869184, 29502514998)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29576083069) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch99927 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32523834505) (Tr.node (17179869184, 30333701740) (Tr.node
    (17179869184, 29610029660) (Tr.node (17179869184, 29450247957) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29507967327) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29996447414) (Tr.node (17179869184, 29481334139) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551920213) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30880824122) (Tr.node (17179869184, 29777768530) (Tr.node (17179869184,
    29457353807) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524600660) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30097488281) (Tr.node (17179869184, 29502514995)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29575983637) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch99941 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32508159466) (Tr.node (17179869184, 30333672914) (Tr.node
    (17179869184, 29610024622) (Tr.node (17179869184, 29450246202) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29507899214) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29996223229) (Tr.node (17179869184, 29481300819) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551915733) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30879785734) (Tr.node (17179869184, 29777700642) (Tr.node (17179869184,
    29457353039) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524600138) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30097434027) (Tr.node (17179869184, 29502514800)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29575865342) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch99955 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32492512595) (Tr.node (17179869184, 30333644106) (Tr.node
    (17179869184, 29610019587) (Tr.node (17179869184, 29450244447) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29507831114) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29995999129) (Tr.node (17179869184, 29481267504) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551911254) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30878748318) (Tr.node (17179869184, 29777632776) (Tr.node (17179869184,
    29457352271) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524599616) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30097379798) (Tr.node (17179869184, 29502514605)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29575747076) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch99969 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32481142545) (Tr.node (17179869184, 30333559414) (Tr.node
    (17179869184, 29610018287) (Tr.node (17179869184, 29450242692) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29507753399) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29995717511) (Tr.node (17179869184, 29481228924) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551906776) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30877219895) (Tr.node (17179869184, 29777540174) (Tr.node (17179869184,
    29457350658) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524599611) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30097356344) (Tr.node (17179869184, 29502513727)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29575647707) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch99983 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32469792853) (Tr.node (17179869184, 30333389540) (Tr.node
    (17179869184, 29610016987) (Tr.node (17179869184, 29450241753) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29507685321) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29995371862) (Tr.node (17179869184, 29481184695) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551898506) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30875106814) (Tr.node (17179869184, 29777419018) (Tr.node (17179869184,
    29457349890) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524599605) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30097350942) (Tr.node (17179869184, 29502513532)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29575529503) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch99997 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32454246221) (Tr.node (17179869184, 30333105298) (Tr.node
    (17179869184, 29610011958) (Tr.node (17179869184, 29450239998) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29507617255) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29995090436) (Tr.node (17179869184, 29481134432) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551890238) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30872995704) (Tr.node (17179869184, 29777326466) (Tr.node (17179869184,
    29457349658) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524599084) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30097327522) (Tr.node (17179869184, 29502512654)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29575430178) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100011 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32438727327) (Tr.node (17179869184, 30332821236) (Tr.node
    (17179869184, 29610006931) (Tr.node (17179869184, 29450238245) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29507549201) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29994809118) (Tr.node (17179869184, 29481084176) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551881971) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30870886563) (Tr.node (17179869184, 29777233944) (Tr.node (17179869184,
    29457349425) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524598563) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30097304114) (Tr.node (17179869184, 29502511776)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29575330876) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100025 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32427424472) (Tr.node (17179869184, 30332651557) (Tr.node
    (17179869184, 29609995751) (Tr.node (17179869184, 29450237305) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29507490136) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29994585344) (Tr.node (17179869184, 29481033928) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551868766) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30869362333) (Tr.node (17179869184, 29777166150) (Tr.node (17179869184,
    29457349417) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524598557) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30097280716) (Tr.node (17179869184, 29502509726)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29575248797) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100039 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32411968779) (Tr.node (17179869184, 30332367934) (Tr.node
    (17179869184, 29609975999) (Tr.node (17179869184, 29450235552) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29507439422) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29994361656) (Tr.node (17179869184, 29480977267) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551849472) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30867257704) (Tr.node (17179869184, 29777119236) (Tr.node (17179869184,
    29457349409) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524598225) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30097226749) (Tr.node (17179869184, 29502508849)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29575149548) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100053 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32400699222) (Tr.node (17179869184, 30332084490) (Tr.node
    (17179869184, 29609964823) (Tr.node (17179869184, 29450233799) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29507396419) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29994080708) (Tr.node (17179869184, 29480927033) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551836271) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30865155031) (Tr.node (17179869184, 29777072336) (Tr.node (17179869184,
    29457349176) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524598220) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30097203362) (Tr.node (17179869184, 29502506800)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29575031510) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100067 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32389449628) (Tr.node (17179869184, 30331801223) (Tr.node
    (17179869184, 29609953651) (Tr.node (17179869184, 29450232046) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29507353424) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29993799867) (Tr.node (17179869184, 29480876806) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551823073) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30863054312) (Tr.node (17179869184, 29777025451) (Tr.node (17179869184,
    29457348944) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524598215) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30097179986) (Tr.node (17179869184, 29502504751)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29574913500) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100081 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32374091743) (Tr.node (17179869184, 30331631785) (Tr.node
    (17179869184, 29609933920) (Tr.node (17179869184, 29450229228) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29507317500) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29993576394) (Tr.node (17179869184, 29480820172) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551814811) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30861534255) (Tr.node (17179869184, 29776978582) (Tr.node (17179869184,
    29457348177) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524597883) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30097126131) (Tr.node (17179869184, 29502503873)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29574795519) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100095 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32354005313) (Tr.node (17179869184, 30331546997) (Tr.node
    (17179869184, 29609903220) (Tr.node (17179869184, 29450225094) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29507274521) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29993295792) (Tr.node (17179869184, 29480769960) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551806551) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30860015607) (Tr.node (17179869184, 29776948718) (Tr.node (17179869184,
    29457346568) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524597878) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30097029304) (Tr.node (17179869184, 29502503678)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29574677566) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100109 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32333954277) (Tr.node (17179869184, 30331517794) (Tr.node
    (17179869184, 29609883498) (Tr.node (17179869184, 29450222277) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29507231550) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29992951614) (Tr.node (17179869184, 29480725781) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551793363) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30858982221) (Tr.node (17179869184, 29776901885) (Tr.node (17179869184,
    29457345802) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524597873) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30096877051) (Tr.node (17179869184, 29502503675)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29574578419) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100123 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32313938511) (Tr.node (17179869184, 30331488609) (Tr.node
    (17179869184, 29609863781) (Tr.node (17179869184, 29450219460) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29507188586) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29992607568) (Tr.node (17179869184, 29480681609) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551780179) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30857949792) (Tr.node (17179869184, 29776855066) (Tr.node (17179869184,
    29457345036) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524597868) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30096724870) (Tr.node (17179869184, 29502503672)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29574479297) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100137 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32298665227) (Tr.node (17179869184, 30331459443) (Tr.node
    (17179869184, 29609852613) (Tr.node (17179869184, 29450217707) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29507152684) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29992327241) (Tr.node (17179869184, 29480637443) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551760926) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30857308183) (Tr.node (17179869184, 29776825222) (Tr.node (17179869184,
    29457344270) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524597537) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30096504910) (Tr.node (17179869184, 29502503670)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29574361438) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100151 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32278728426) (Tr.node (17179869184, 30331456856) (Tr.node
    (17179869184, 29609832910) (Tr.node (17179869184, 29450214891) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29507123207) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29991983484) (Tr.node (17179869184, 29480593284) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551747746) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30856964410) (Tr.node (17179869184, 29776808539) (Tr.node (17179869184,
    29457344037) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524597532) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30096285055) (Tr.node (17179869184, 29502503371)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29574223234) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100165 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32263500940) (Tr.node (17179869184, 30331427752) (Tr.node
    (17179869184, 29609802269) (Tr.node (17179869184, 29450213139) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29507099521) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29991639857) (Tr.node (17179869184, 29480543113) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551739489) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30856620954) (Tr.node (17179869184, 29776778718) (Tr.node (17179869184,
    29457343805) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524597014) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30096065304) (Tr.node (17179869184, 29502502290)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29574063076) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100179 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32248300052) (Tr.node (17179869184, 30331398666) (Tr.node
    (17179869184, 29609771636) (Tr.node (17179869184, 29450211387) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29507075839) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29991296362) (Tr.node (17179869184, 29480492949) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551731235) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30856277815) (Tr.node (17179869184, 29776748907) (Tr.node (17179869184,
    29457343572) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524596496) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30095845657) (Tr.node (17179869184, 29502501209)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29573902956) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100193 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32228484883) (Tr.node (17179869184, 30331314555) (Tr.node
    (17179869184, 29609741012) (Tr.node (17179869184, 29450208573) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29507057312) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29991016394) (Tr.node (17179869184, 29480448808) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551718066) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30855639516) (Tr.node (17179869184, 29776702194) (Tr.node (17179869184,
    29457342807) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524594629) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30095693720) (Tr.node (17179869184, 29502498859)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29573719288) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100207 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32213329380) (Tr.node (17179869184, 30331146993) (Tr.node
    (17179869184, 29609721322) (Tr.node (17179869184, 29450205758) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29507033640) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29990673186) (Tr.node (17179869184, 29480410303) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551698842) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30854615982) (Tr.node (17179869184, 29776634811) (Tr.node (17179869184,
    29457342574) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524594111) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30095597004) (Tr.node (17179869184, 29502494752)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29573535663) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100221 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32198200211) (Tr.node (17179869184, 30330867663) (Tr.node
    (17179869184, 29609710157) (Tr.node (17179869184, 29450201631) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29507015118) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29990260361) (Tr.node (17179869184, 29480366175) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551679622) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30853117635) (Tr.node (17179869184, 29776543002) (Tr.node (17179869184,
    29457342566) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524594106) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30095543057) (Tr.node (17179869184, 29502492402)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29573326901) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100235 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32183097286) (Tr.node (17179869184, 30330588507) (Tr.node
    (17179869184, 29609698995) (Tr.node (17179869184, 29450197504) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29506996600) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29989847692) (Tr.node (17179869184, 29480322055) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551660407) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30851620665) (Tr.node (17179869184, 29776451222) (Tr.node (17179869184,
    29457342558) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524594101) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30095489135) (Tr.node (17179869184, 29502490052)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29573118188) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100236 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96651 tailBranch100235

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100249 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32171990666) (Tr.node (17179869184, 30330169553) (Tr.node
    (17179869184, 29609693951) (Tr.node (17179869184, 29450194691) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29506978084) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29989435181) (Tr.node (17179869184, 29480271933) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551634004) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30850125069) (Tr.node (17179869184, 29776383890) (Tr.node (17179869184,
    29457342467) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524593584) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30095465537) (Tr.node (17179869184, 29502488971)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29572882751) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100250 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96665 tailBranch100249

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100263 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32160903245) (Tr.node (17179869184, 30329750861) (Tr.node
    (17179869184, 29609688908) (Tr.node (17179869184, 29450190565) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29506954431) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29989092420) (Tr.node (17179869184, 29480227825) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551614795) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30848067728) (Tr.node (17179869184, 29776337214) (Tr.node (17179869184,
    29457341985) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524593578) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30095459898) (Tr.node (17179869184, 29502487890)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29572674132) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100264 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96679 tailBranch100263

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100277 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32145893210) (Tr.node (17179869184, 30329472071) (Tr.node
    (17179869184, 29609687581) (Tr.node (17179869184, 29450187753) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29506925014) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29988680251) (Tr.node (17179869184, 29480183723) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551595591) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30845360541) (Tr.node (17179869184, 29776269932) (Tr.node (17179869184,
    29457340805) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524593250) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30095454261) (Tr.node (17179869184, 29502485542)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29572490699) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100278 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96693 tailBranch100277

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100291 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32130909033) (Tr.node (17179869184, 30329193454) (Tr.node
    (17179869184, 29609686255) (Tr.node (17179869184, 29450184940) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29506895602) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29988268238) (Tr.node (17179869184, 29480139628) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551576390) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30842655831) (Tr.node (17179869184, 29776202671) (Tr.node (17179869184,
    29457339625) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524592922) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30095448627) (Tr.node (17179869184, 29502483194)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29572307310) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100292 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96707 tailBranch100291

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100305 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32111441859) (Tr.node (17179869184, 30328775736) (Tr.node
    (17179869184, 29609686251) (Tr.node (17179869184, 29450182128) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29506871959) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29987780541) (Tr.node (17179869184, 29480095539) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551563234) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30839215049) (Tr.node (17179869184, 29776135432) (Tr.node (17179869184,
    29457339143) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524592917) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30095425107) (Tr.node (17179869184, 29502479094)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29572123965) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100306 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96721 tailBranch100305

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100319 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32096501904) (Tr.node (17179869184, 30328191071) (Tr.node
    (17179869184, 29609686248) (Tr.node (17179869184, 29450179316) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29506842559) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29987368815) (Tr.node (17179869184, 29480057073) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551554981) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30836514648) (Tr.node (17179869184, 29776043877) (Tr.node (17179869184,
    29457337963) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524592589) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30095419473) (Tr.node (17179869184, 29502472759)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29571964153) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100320 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96735 tailBranch100319

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100333 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32077109655) (Tr.node (17179869184, 30327411721) (Tr.node
    (17179869184, 29609684924) (Tr.node (17179869184, 29450177565) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29506806775) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29986881518) (Tr.node (17179869184, 29480018613) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551541832) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30833080861) (Tr.node (17179869184, 29775924281) (Tr.node (17179869184,
    29457337481) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524591107) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30095395987) (Tr.node (17179869184, 29502463703)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29571804380) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100334 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96749 tailBranch100333

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100347 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32057750584) (Tr.node (17179869184, 30326632854) (Tr.node
    (17179869184, 29609683600) (Tr.node (17179869184, 29450175814) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29506770998) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29986394407) (Tr.node (17179869184, 29479980159) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551528686) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30829650206) (Tr.node (17179869184, 29775804723) (Tr.node (17179869184,
    29457336999) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524589625) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30095372513) (Tr.node (17179869184, 29502454648)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29571644644) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100348 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96763 tailBranch100347

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100361 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32038424577) (Tr.node (17179869184, 30325631950) (Tr.node
    (17179869184, 29609678578) (Tr.node (17179869184, 29450173004) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29506741610) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29985983094) (Tr.node (17179869184, 29479946940) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551520437) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30825401281) (Tr.node (17179869184, 29775713239) (Tr.node (17179869184,
    29457335821) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524588144) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30095366875) (Tr.node (17179869184, 29502442392)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29571506796) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100362 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96777 tailBranch100361

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100375 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32014119823) (Tr.node (17179869184, 30324853922) (Tr.node
    (17179869184, 29609667480) (Tr.node (17179869184, 29450171254) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29506712228) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29985641123) (Tr.node (17179869184, 29479908498) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551515947) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30821156224) (Tr.node (17179869184, 29775621784) (Tr.node (17179869184,
    29457333639) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524586662) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30095343434) (Tr.node (17179869184, 29502433340)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29571389212) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100376 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96791 tailBranch100375

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100389 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31994851574) (Tr.node (17179869184, 30324076376) (Tr.node
    (17179869184, 29609647937) (Tr.node (17179869184, 29450170313) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29506676472) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29985362051) (Tr.node (17179869184, 29479875287) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551507703) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30817733517) (Tr.node (17179869184, 29775502358) (Tr.node (17179869184,
    29457332460) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524583198) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30095290047) (Tr.node (17179869184, 29502424289)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29571290275) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100390 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96805 tailBranch100389

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100403 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31975616067) (Tr.node (17179869184, 30323299312) (Tr.node
    (17179869184, 29609628399) (Tr.node (17179869184, 29450169373) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29506640722) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29985083085) (Tr.node (17179869184, 29479842082) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551499460) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30814313920) (Tr.node (17179869184, 29775382971) (Tr.node (17179869184,
    29457331282) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524579734) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30095236686) (Tr.node (17179869184, 29502415240)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29571191362) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100404 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96819 tailBranch100403

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100417 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31951452875) (Tr.node (17179869184, 30322301328) (Tr.node
    (17179869184, 29609617306) (Tr.node (17179869184, 29450167624) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29506611353) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29984804225) (Tr.node (17179869184, 29479803659) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551494972) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30811625680) (Tr.node (17179869184, 29775231929) (Tr.node (17179869184,
    29457330104) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524578253) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30095183350) (Tr.node (17179869184, 29502402993)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29571073872) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100418 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96833 tailBranch100417

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100431 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31932274605) (Tr.node (17179869184, 30321055145) (Tr.node
    (17179869184, 29609612282) (Tr.node (17179869184, 29450165875) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29506587736) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29984462847) (Tr.node (17179869184, 29479770462) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551493106) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30808212986) (Tr.node (17179869184, 29775080935) (Tr.node (17179869184,
    29457327924) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524577924) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30095088046) (Tr.node (17179869184, 29502393946)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29570975002) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100432 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96847 tailBranch100431

end TernaryGoldbach.MinorArcs.G2TailNum
