/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Trie003
public import LeanPool.TernaryGoldbach.MinorArcs.T2Kernel

/-! # Shared branches of the rounded tail weights -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.G2TailNum

open TernaryGoldbach.MinorArcs.T2K (Tr)

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34616 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch34615 tailBranch32951

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 37264160492)`. -/
def tailBranch34617 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 37264160492) tailBranch33784 tailBranch34616

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34618 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch34617 tailBranch34201

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40236228031)`. -/
def tailBranch34628 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40236228031) (Tr.node (17179869184, 33357308624) (Tr.node (17179869184,
    31031443303) (Tr.node (17179869184, 30139589989) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29785617109) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30368197478) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30003591495) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31412526345) (Tr.node (17179869184, 30218288731) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29962778528) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30604961016) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30078268520) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34629 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch34628 tailBranch32964

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 37256474546)`. -/
def tailBranch34630 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 37256474546) tailBranch33797 tailBranch34629

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34631 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch34630 tailBranch34214

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40176788700)`. -/
def tailBranch34641 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40176788700) (Tr.node (17179869184, 33353385190) (Tr.node (17179869184,
    31028796232) (Tr.node (17179869184, 30139541523) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29785304023) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30366845237) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30003355914) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31400797962) (Tr.node (17179869184, 30216858093) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29962617631) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30603546024) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30077715834) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34642 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch34641 tailBranch32977

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 36721125082)`. -/
def tailBranch34643 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 36721125082) tailBranch33810 tailBranch34642

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34644 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch34643 tailBranch34227

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40117710704)`. -/
def tailBranch34654 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40117710704) (Tr.node (17179869184, 33349471087) (Tr.node (17179869184,
    31026152000) (Tr.node (17179869184, 30139493081) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29784991042) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30365493933) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30003120427) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31389086916) (Tr.node (17179869184, 30215428296) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29962456794) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30602132222) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30077163397) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34655 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch34654 tailBranch32990

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 36200444588)`. -/
def tailBranch34656 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 36200444588) tailBranch33823 tailBranch34655

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34657 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch34656 tailBranch34240

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40101156232)`. -/
def tailBranch34667 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40101156232) (Tr.node (17179869184, 33348275632) (Tr.node (17179869184,
    31022569011) (Tr.node (17179869184, 30139398123) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29784728405) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30364143563) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30002941508) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31374244597) (Tr.node (17179869184, 30213999339) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29962296015) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30601127245) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30076714744) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34668 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch34667 tailBranch33003

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 36198758414)`. -/
def tailBranch34669 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 36198758414) tailBranch33836 tailBranch34668

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34670 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch34669 tailBranch34253

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40043117265)`. -/
def tailBranch34680 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40043117265) (Tr.node (17179869184, 33344388300) (Tr.node (17179869184,
    31017907401) (Tr.node (17179869184, 30139349711) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29784511670) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30363097187) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30002811361) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31355911345) (Tr.node (17179869184, 30212299763) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29962089447) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30600460980) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30076266294) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34681 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch34680 tailBranch33016

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 35732226025)`. -/
def tailBranch34682 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 35732226025) tailBranch33849 tailBranch34681

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34683 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch34682 tailBranch34266

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40026588004)`. -/
def tailBranch34693 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40026588004) (Tr.node (17179869184, 33340510147) (Tr.node (17179869184,
    31014330992) (Tr.node (17179869184, 30139254877) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29784336407) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30362315753) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30002722211) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31341107820) (Tr.node (17179869184, 30210872332) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29961882954) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30600063667) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30075714704) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34694 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch34693 tailBranch33029

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 67708721175)`. -/
def tailBranch34695 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 67708721175) tailBranch33862 tailBranch34694

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34696 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch34695 tailBranch34279

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40010156840)`. -/
def tailBranch34706 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40010156840) (Tr.node (17179869184, 33336641130) (Tr.node (17179869184,
    31010758401) (Tr.node (17179869184, 30139160091) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29784161202) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30361534858) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30002633097) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31326326049) (Tr.node (17179869184, 30209445738) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29961676537) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30599666687) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30075163362) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34707 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch34706 tailBranch33042

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 64045733940)`. -/
def tailBranch34708 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 64045733940) tailBranch33875 tailBranch34707

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34709 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch34708 tailBranch34292

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 109908892417)`. -/
def tailBranch34710 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 109908892417) tailBranch34501 tailBranch34709

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39993822616)`. -/
def tailBranch34719 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39993822616) (Tr.node (17179869184, 33332781206) (Tr.node (17179869184,
    31008123646) (Tr.node (17179869184, 30139003561) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29783944715) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30360754502) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30002503144) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31314679295) (Tr.node (17179869184, 30207749483) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29961418717) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30599002604) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30074498428) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34720 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch34719 tailBranch33055

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 63090765716)`. -/
def tailBranch34721 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 63090765716) tailBranch33888 tailBranch34720

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34722 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch34721 tailBranch34305

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 109630761389)`. -/
def tailBranch34723 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 109630761389) tailBranch34514 tailBranch34722

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39993471332)`. -/
def tailBranch34732 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39993471332) (Tr.node (17179869184, 33331581828) (Tr.node (17179869184,
    31006282673) (Tr.node (17179869184, 30138847110) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29783769614) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30359974684) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30002414087) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31299945668) (Tr.node (17179869184, 30206324410) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29961103830) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30598003698) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30073709385) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34733 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch34732 tailBranch33068

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 63083626260)`. -/
def tailBranch34734 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 63083626260) tailBranch33901 tailBranch34733

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34735 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch34734 tailBranch34318

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 86923850639)`. -/
def tailBranch34736 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 86923850639) tailBranch34527 tailBranch34735

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39993122096)`. -/
def tailBranch34745 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39993122096) (Tr.node (17179869184, 33327747910) (Tr.node (17179869184,
    31003654443) (Tr.node (17179869184, 30138613678) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29783631490) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30359420019) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30002325067) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31281773356) (Tr.node (17179869184, 30205146637) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29960726222) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30597340474) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30072785746) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34746 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch34745 tailBranch33081

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 62495028173)`. -/
def tailBranch34747 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 62495028173) tailBranch33914 tailBranch34746

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34748 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch34747 tailBranch34331

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 86923376067)`. -/
def tailBranch34749 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 86923376067) tailBranch34540 tailBranch34748

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39992774885)`. -/
def tailBranch34758 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39992774885) (Tr.node (17179869184, 33323922939) (Tr.node (17179869184,
    31001029008) (Tr.node (17179869184, 30138380364) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29783493413) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30358865737) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30002236082) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31263627592) (Tr.node (17179869184, 30203969553) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29960348752) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30596677804) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30071862524) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34759 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch34758 tailBranch33094

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 61919658134)`. -/
def tailBranch34760 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 61919658134) tailBranch33927 tailBranch34759

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34761 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch34760 tailBranch34344

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 86922939503)`. -/
def tailBranch34762 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 86922939503) tailBranch34553 tailBranch34761

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39985154378)`. -/
def tailBranch34771 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39985154378) (Tr.node (17179869184, 33322723151) (Tr.node (17179869184,
    30999192376) (Tr.node (17179869184, 30138224082) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29783355382) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30358497872) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30002106393) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31248948902) (Tr.node (17179869184, 30202547282) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29960034166) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30596015688) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30071074430) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34772 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch34771 tailBranch33107

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 61356934621)`. -/
def tailBranch34773 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 61356934621) tailBranch33940 tailBranch34772

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34774 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch34773 tailBranch34357

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 74016607389)`. -/
def tailBranch34775 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 74016607389) tailBranch34566 tailBranch34774

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39948286605)`. -/
def tailBranch34784 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39948286605) (Tr.node (17179869184, 33322666058) (Tr.node (17179869184,
    30998002771) (Tr.node (17179869184, 30137991048) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29783249885) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30357944493) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30002017465) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31234291593) (Tr.node (17179869184, 30201125843) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29959776699) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30595619531) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30070410670) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34785 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch34784 tailBranch33120

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 61356199286)`. -/
def tailBranch34786 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 61356199286) tailBranch33953 tailBranch34785

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34787 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch34786 tailBranch34370

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 73946059550)`. -/
def tailBranch34788 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 73946059550) tailBranch34579 tailBranch34787

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39911628905)`. -/
def tailBranch34797 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39911628905) (Tr.node (17179869184, 33322289677) (Tr.node (17179869184,
    30996170789) (Tr.node (17179869184, 30137666084) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29783172539) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30357577019) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001961608) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31222716910) (Tr.node (17179869184, 30199950549) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29959570597) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30595421131) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30069747209) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34798 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch34797 tailBranch33133

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 60840684598)`. -/
def tailBranch34799 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 60840684598) tailBranch33966 tailBranch34798

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 67016459577)`. -/
def tailBranch34800 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 67016459577) tailBranch34799 tailBranch34383

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34801 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch34800 tailBranch34592

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39875178899)`. -/
def tailBranch34810 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39875178899) (Tr.node (17179869184, 33321914165) (Tr.node (17179869184,
    30994340747) (Tr.node (17179869184, 30137341284) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29783095219) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30357209797) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001905773) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31211159038) (Tr.node (17179869184, 30198775942) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29959364571) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30595222896) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30069084046) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34811 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch34810 tailBranch33146

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 60335799840)`. -/
def tailBranch34812 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 60335799840) tailBranch33979 tailBranch34811

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 60507100976)`. -/
def tailBranch34813 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 60507100976) tailBranch34812 tailBranch34396

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34814 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch34813 tailBranch34605

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34815 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch34710 tailBranch34814

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39867422529)`. -/
def tailBranch34823 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39867422529) (Tr.node (17179869184, 33319787380) (Tr.node (17179869184,
    30992512641) (Tr.node (17179869184, 30136909534) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29783041659) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30356657837) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001875317) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31202305316) (Tr.node (17179869184, 30197823596) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29959107425) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30594828113) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30068421181) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34824 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch34823 tailBranch33159

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 59841115476)`. -/
def tailBranch34825 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 59841115476) tailBranch33992 tailBranch34824

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 60500995781)`. -/
def tailBranch34826 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 60500995781) tailBranch34825 tailBranch34409

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34827 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch34826 tailBranch34618

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34828 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch34723 tailBranch34827

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39867236843)`. -/
def tailBranch34836 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39867236843) (Tr.node (17179869184, 33314497303) (Tr.node (17179869184,
    30991326247) (Tr.node (17179869184, 30136585013) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29782964399) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30356106255) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001819539) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31195789645) (Tr.node (17179869184, 30197070004) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29958850373) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30594630072) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30067635089) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34837 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch34836 tailBranch33172

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 59356227488)`. -/
def tailBranch34838 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 59356227488) tailBranch34005 tailBranch34837

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 60495220763)`. -/
def tailBranch34839 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 60495220763) tailBranch34838 tailBranch34422

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34840 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch34839 tailBranch34631

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34841 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch34736 tailBranch34840

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39859665570)`. -/
def tailBranch34849 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39859665570) (Tr.node (17179869184, 33304651422) (Tr.node (17179869184,
    30990642460) (Tr.node (17179869184, 30136260658) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29782910869) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30355739560) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001789100) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31186965145) (Tr.node (17179869184, 30196316851) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29958536629) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30594561417) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30066715394) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34850 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch34849 tailBranch33185

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 59355307223)`. -/
def tailBranch34851 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 59355307223) tailBranch34018 tailBranch34850

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 56655513447)`. -/
def tailBranch34852 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 56655513447) tailBranch34851 tailBranch34435

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34853 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch34852 tailBranch34644

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(68719476736, 188312024189)`. -/
def tailBranch34854 : Tr (ℕ × ℕ) :=
  Tr.node (68719476736, 188312024189) tailBranch34749 tailBranch34853

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39852136244)`. -/
def tailBranch34862 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39852136244) (Tr.node (17179869184, 33294828098) (Tr.node (17179869184,
    30989959394) (Tr.node (17179869184, 30135936467) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29782857356) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30355373117) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001758672) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31178153388) (Tr.node (17179869184, 30195564136) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29958222999) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30594492818) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30065796113) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34863 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch34862 tailBranch33198

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 59354404487)`. -/
def tailBranch34864 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 59354404487) tailBranch34031 tailBranch34863

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 53003185156)`. -/
def tailBranch34865 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 53003185156) tailBranch34864 tailBranch34448

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34866 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch34865 tailBranch34657

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(68719476736, 98112967458)`. -/
def tailBranch34867 : Tr (ℕ × ℕ) :=
  Tr.node (68719476736, 98112967458) tailBranch34762 tailBranch34866

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34868 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch34867 tailBranch34815

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39817736109)`. -/
def tailBranch34875 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39817736109) (Tr.node (17179869184, 33289556689) (Tr.node (17179869184,
    30988777947) (Tr.node (17179869184, 30135703961) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29782803861) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30354822945) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001702985) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31169354337) (Tr.node (17179869184, 30194986355) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29957847127) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30594486506) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30064733015) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34876 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch34875 tailBranch33211

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 58929135870)`. -/
def tailBranch34877 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 58929135870) tailBranch34044 tailBranch34876

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 52990200922)`. -/
def tailBranch34878 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 52990200922) tailBranch34877 tailBranch34461

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34879 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch34878 tailBranch34670

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(68719476736, 95165047638)`. -/
def tailBranch34880 : Tr (ℕ × ℕ) :=
  Tr.node (68719476736, 95165047638) tailBranch34775 tailBranch34879

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(274877906944, 444918075802)`. -/
def tailBranch34881 : Tr (ℕ × ℕ) :=
  Tr.node (274877906944, 444918075802) tailBranch34880 tailBranch34828

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39737595750)`. -/
def tailBranch34888 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39737595750) (Tr.node (17179869184, 33279790070) (Tr.node (17179869184,
    30987597742) (Tr.node (17179869184, 30135380149) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29782769718) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30354456890) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001614491) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31162866971) (Tr.node (17179869184, 30194560242) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29957403432) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30594480199) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30063814495) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34889 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch34888 tailBranch33224

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 58511670788)`. -/
def tailBranch34890 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 58511670788) tailBranch34057 tailBranch34889

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 50669042356)`. -/
def tailBranch34891 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 50669042356) tailBranch34890 tailBranch34474

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34892 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch34891 tailBranch34683

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 110572313052)`. -/
def tailBranch34893 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 110572313052) tailBranch34788 tailBranch34892

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(137438953472, 152299416690)`. -/
def tailBranch34894 : Tr (ℕ × ℕ) :=
  Tr.node (137438953472, 152299416690) tailBranch34893 tailBranch34841

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(549755813888, 1483286220167)`. -/
def tailBranch34895 : Tr (ℕ × ℕ) :=
  Tr.node (549755813888, 1483286220167) tailBranch34894 tailBranch34868

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39703372985)`. -/
def tailBranch34901 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39703372985) (Tr.node (17179869184, 33264182941) (Tr.node (17179869184,
    30985786349) (Tr.node (17179869184, 30135056500) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29782716266) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30354237396) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001558837) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31158334557) (Tr.node (17179869184, 30194134377) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29957027810) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30594469689) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30062752417) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34902 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch34901 tailBranch33237

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 58509024506)`. -/
def tailBranch34903 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 58509024506) tailBranch34070 tailBranch34902

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 50667487166)`. -/
def tailBranch34904 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 50667487166) tailBranch34903 tailBranch34487

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 110219816452)`. -/
def tailBranch34905 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 110219816452) tailBranch34904 tailBranch34696

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34906 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch34905 tailBranch34801

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34907 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch34854 tailBranch34906

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34908 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch34881 tailBranch34907

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34909 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch34895 tailBranch34908

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39992774885)`. -/
def tailBranch38086 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39992774885) (Tr.node (17179869184, 33323922939) (Tr.node (17179869184,
    31001029008) (Tr.node (17179869184, 30138380364) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29783493413) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30358865737) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30002236082) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31263627592) (Tr.node (17179869184, 30203969553) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29960348752) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30596677804) (Tr.node (17179869184, 29750395043) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30071862524) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39985154378)`. -/
def tailBranch38099 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39985154378) (Tr.node (17179869184, 33322723151) (Tr.node (17179869184,
    30999192376) (Tr.node (17179869184, 30138224082) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29783355382) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30358497872) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30002106393) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31248948902) (Tr.node (17179869184, 30202547282) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29960034166) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30596015688) (Tr.node (17179869184, 29749821366) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30071074430) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39948286605)`. -/
def tailBranch38112 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39948286605) (Tr.node (17179869184, 33322666058) (Tr.node (17179869184,
    30998002771) (Tr.node (17179869184, 30137991048) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29783249885) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30357944493) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30002017465) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31234291593) (Tr.node (17179869184, 30201125843) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29959776699) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30595619531) (Tr.node (17179869184, 29749308642) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30070410670) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39911628905)`. -/
def tailBranch38125 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39911628905) (Tr.node (17179869184, 33322289677) (Tr.node (17179869184,
    30996170789) (Tr.node (17179869184, 30137666084) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29783172539) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30357577019) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001961608) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31222716910) (Tr.node (17179869184, 30199950549) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29959570597) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30595421131) (Tr.node (17179869184, 29748735338) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30069747209) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39875178899)`. -/
def tailBranch38138 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39875178899) (Tr.node (17179869184, 33321914165) (Tr.node (17179869184,
    30994340747) (Tr.node (17179869184, 30137341284) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29783095219) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30357209797) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001905773) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31211159038) (Tr.node (17179869184, 30198775942) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29959364571) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30595222896) (Tr.node (17179869184, 29748162210) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30069084046) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39867422529)`. -/
def tailBranch38151 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39867422529) (Tr.node (17179869184, 33319787380) (Tr.node (17179869184,
    30992512641) (Tr.node (17179869184, 30136909534) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29783041659) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30356657837) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001875317) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31202305316) (Tr.node (17179869184, 30197823596) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29959107425) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30594828113) (Tr.node (17179869184, 29747589258) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30068421181) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39867236843)`. -/
def tailBranch38164 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39867236843) (Tr.node (17179869184, 33314497303) (Tr.node (17179869184,
    30991326247) (Tr.node (17179869184, 30136585013) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29782964399) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30356106255) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001819539) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31195789645) (Tr.node (17179869184, 30197070004) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29958850373) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30594630072) (Tr.node (17179869184, 29747016483) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30067635089) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39859665570)`. -/
def tailBranch38177 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39859665570) (Tr.node (17179869184, 33304651422) (Tr.node (17179869184,
    30990642460) (Tr.node (17179869184, 30136260658) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29782910869) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30355739560) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001789100) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31186965145) (Tr.node (17179869184, 30196316851) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29958536629) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30594561417) (Tr.node (17179869184, 29746504475) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30066715394) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39852136244)`. -/
def tailBranch38190 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39852136244) (Tr.node (17179869184, 33294828098) (Tr.node (17179869184,
    30989959394) (Tr.node (17179869184, 30135936467) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29782857356) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30355373117) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001758672) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31178153388) (Tr.node (17179869184, 30195564136) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29958222999) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30594492818) (Tr.node (17179869184, 29745992625) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30065796113) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39817736109)`. -/
def tailBranch38203 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39817736109) (Tr.node (17179869184, 33289556689) (Tr.node (17179869184,
    30988777947) (Tr.node (17179869184, 30135703961) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29782803861) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30354822945) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001702985) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31169354337) (Tr.node (17179869184, 30194986355) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29957847127) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30594486506) (Tr.node (17179869184, 29745538067) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30064733015) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39737595750)`. -/
def tailBranch38216 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39737595750) (Tr.node (17179869184, 33279790070) (Tr.node (17179869184,
    30987597742) (Tr.node (17179869184, 30135380149) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29782769718) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30354456890) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001614491) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31162866971) (Tr.node (17179869184, 30194560242) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29957403432) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30594480199) (Tr.node (17179869184, 29745026549) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30063814495) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39703372985)`. -/
def tailBranch38229 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39703372985) (Tr.node (17179869184, 33264182941) (Tr.node (17179869184,
    30985786349) (Tr.node (17179869184, 30135056500) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29782716266) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30354237396) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001558837) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31158334557) (Tr.node (17179869184, 30194134377) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29957027810) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30594469689) (Tr.node (17179869184, 29744454749) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30062752417) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39669335710)`. -/
def tailBranch38242 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39669335710) (Tr.node (17179869184, 33248611244) (Tr.node (17179869184,
    30983976858) (Tr.node (17179869184, 30134733015) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29782662831) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30354018052) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001503205) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31153808650) (Tr.node (17179869184, 30193708760) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29956652325) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30594459188) (Tr.node (17179869184, 29743883125) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30061690815) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39661549026)`. -/
def tailBranch38255 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39661549026) (Tr.node (17179869184, 33233074816) (Tr.node (17179869184,
    30982799184) (Tr.node (17179869184, 30134303473) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29782585812) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30353652971) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001472796) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31150879658) (Tr.node (17179869184, 30193132604) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29956276976) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30594452944) (Tr.node (17179869184, 29743372042) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30060773405) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39628064923)`. -/
def tailBranch38268 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39628064923) (Tr.node (17179869184, 33210438793) (Tr.node (17179869184,
    30981622743) (Tr.node (17179869184, 30133980265) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29782480927) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30353105501) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001460038) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31149198404) (Tr.node (17179869184, 30192707400) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29955963902) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30594446705) (Tr.node (17179869184, 29742861116) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30059712819) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39620272119)`. -/
def tailBranch38281 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39620272119) (Tr.node (17179869184, 33179412200) (Tr.node (17179869184,
    30979820390) (Tr.node (17179869184, 30133748211) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29782403950) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30352558404) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001457379) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31148418680) (Tr.node (17179869184, 30192132006) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29955707418) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30594436291) (Tr.node (17179869184, 29742407276) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30058796168) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39612520656)`. -/
def tailBranch38294 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39612520656) (Tr.node (17179869184, 33148455408) (Tr.node (17179869184,
    30978019920) (Tr.node (17179869184, 30133516274) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29782326999) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30352011679) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001454721) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31147640070) (Tr.node (17179869184, 30191556947) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29955451027) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30594425886) (Tr.node (17179869184, 29741953575) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30057879927) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39604810097)`. -/
def tailBranch38307 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39604810097) (Tr.node (17179869184, 33125937026) (Tr.node (17179869184,
    30976845997) (Tr.node (17179869184, 30133193654) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29782273618) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30351246686) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001452064) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31145969047) (Tr.node (17179869184, 30190982220) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29955138337) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30594419709) (Tr.node (17179869184, 29741443155) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30057096897) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39572561351)`. -/
def tailBranch38320 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39572561351) (Tr.node (17179869184, 33110488313) (Tr.node (17179869184,
    30975050005) (Tr.node (17179869184, 30132765539) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29782220255) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30350482212) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001439343) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31144300402) (Tr.node (17179869184, 30190557760) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29954825762) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30594409351) (Tr.node (17179869184, 29740989716) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30056436515) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39499450992)`. -/
def tailBranch38333 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39499450992) (Tr.node (17179869184, 33100758570) (Tr.node (17179869184,
    30972501897) (Tr.node (17179869184, 30132217157) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29782186140) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30349936330) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001436685) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31143523055) (Tr.node (17179869184, 30190260704) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29954451396) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30594399001) (Tr.node (17179869184, 29740479627) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30055888244) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39426720428)`. -/
def tailBranch38346 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39426720428) (Tr.node (17179869184, 33091050522) (Tr.node (17179869184,
    30969956441) (Tr.node (17179869184, 30131669052) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29782152037) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30349390819) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001434029) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31142746812) (Tr.node (17179869184, 30189963820) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29954077167) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30594388660) (Tr.node (17179869184, 29739969694) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30055340218) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39297944429)`. -/
def tailBranch38359 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39297944429) (Tr.node (17179869184, 33075732997) (Tr.node (17179869184,
    30967413633) (Tr.node (17179869184, 30130986095) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29782098741) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30348628223) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001433937) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31141088249) (Tr.node (17179869184, 30189540256) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29953635680) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30594382574) (Tr.node (17179869184, 29739399853) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30054792436) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39225713605)`. -/
def tailBranch38372 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39225713605) (Tr.node (17179869184, 33060449472) (Tr.node (17179869184,
    30965622966) (Tr.node (17179869184, 30130438478) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29782064654) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30348083317) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001428937) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31140313188) (Tr.node (17179869184, 30188967748) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29953194354) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30594372280) (Tr.node (17179869184, 29738890215) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30054346082) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39098580488)`. -/
def tailBranch38385 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39098580488) (Tr.node (17179869184, 33050783892) (Tr.node (17179869184,
    30963834157) (Tr.node (17179869184, 30130011155) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29782011401) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30347538780) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001423939) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31140088464) (Tr.node (17179869184, 30188544593) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29952680323) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30594293519) (Tr.node (17179869184, 29738380732) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30053990704) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 38972094362)`. -/
def tailBranch38398 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 38972094362) (Tr.node (17179869184, 33041139671) (Tr.node (17179869184,
    30962047202) (Tr.node (17179869184, 30129584048) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29781958165) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30346994612) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001418944) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31139864057) (Tr.node (17179869184, 30188121683) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29952166479) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30594214823) (Tr.node (17179869184, 29737871406) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30053635483) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 38776825810)`. -/
def tailBranch38411 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 38776825810) (Tr.node (17179869184, 33035797925) (Tr.node (17179869184,
    30959517453) (Tr.node (17179869184, 30129157155) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29781924101) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30346234557) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001401610) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31139094279) (Tr.node (17179869184, 30187550351) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29951725582) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30594204495) (Tr.node (17179869184, 29737302319) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30053189811) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 38582540984)`. -/
def tailBranch38424 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 38582540984) (Tr.node (17179869184, 33033486242) (Tr.node (17179869184,
    30956118072) (Tr.node (17179869184, 30128835356) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29781870908) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30345222996) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001384283) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31137456171) (Tr.node (17179869184, 30186979347) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29951212138) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30594198569) (Tr.node (17179869184, 29736670197) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30052643532) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 38306383649)`. -/
def tailBranch38437 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 38306383649) (Tr.node (17179869184, 33028175929) (Tr.node (17179869184,
    30953592718) (Tr.node (17179869184, 30128408948) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29781817732) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30344463811) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001379286) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31135820364) (Tr.node (17179869184, 30186557010) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29950771535) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30594133397) (Tr.node (17179869184, 29736101439) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30052198213) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 38031603663)`. -/
def tailBranch38450 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 38031603663) (Tr.node (17179869184, 33022877248) (Tr.node (17179869184,
    30951069972) (Tr.node (17179869184, 30127982754) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29781764574) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30343705138) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001374291) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31134186854) (Tr.node (17179869184, 30186134916) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29950331092) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30594068277) (Tr.node (17179869184, 29735532855) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30051753093) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37839467127)`. -/
def tailBranch38463 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37839467127) (Tr.node (17179869184, 33013391592) (Tr.node (17179869184,
    30949288737) (Tr.node (17179869184, 30127661341) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29781730539) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30343162139) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001374195) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31133418427) (Tr.node (17179869184, 30185713065) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29949957825) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30594003211) (Tr.node (17179869184, 29734901353) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30051207637) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37714633271)`. -/
def tailBranch38476 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37714633271) (Tr.node (17179869184, 33008108202) (Tr.node (17179869184,
    30948119170) (Tr.node (17179869184, 30127235631) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29781677423) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30342404646) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001371594) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31133191629) (Tr.node (17179869184, 30185143650) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29949646138) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30593997237) (Tr.node (17179869184, 29734203672) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30050662423) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37642198939)`. -/
def tailBranch38489 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37642198939) (Tr.node (17179869184, 33002836309) (Tr.node (17179869184,
    30947432225) (Tr.node (17179869184, 30126691119) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29781601014) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30341862246) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001371498) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31132426328) (Tr.node (17179869184, 30184722205) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29949334564) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30593987194) (Tr.node (17179869184, 29733506204) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30050217811) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37570118810)`. -/
def tailBranch38502 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37570118810) (Tr.node (17179869184, 32997575865) (Tr.node (17179869184,
    30946745985) (Tr.node (17179869184, 30126146880) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29781524632) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30341320212) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001371403) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31131662095) (Tr.node (17179869184, 30184301002) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29949023102) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30593977158) (Tr.node (17179869184, 29732808948) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30049773396) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37535624757)`. -/
def tailBranch38515 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37535624757) (Tr.node (17179869184, 32988203348) (Tr.node (17179869184,
    30945581141) (Tr.node (17179869184, 30125721697) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29781420772) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30340778542) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001366435) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31131435188) (Tr.node (17179869184, 30183732751) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29948650445) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30593971244) (Tr.node (17179869184, 29732042347) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30049229002) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37524855622)`. -/
def tailBranch38528 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37524855622) (Tr.node (17179869184, 32982958025) (Tr.node (17179869184,
    30943813175) (Tr.node (17179869184, 30125296727) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29781344431) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30340023557) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001366339) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31131428852) (Tr.node (17179869184, 30182995681) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29948211158) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30593961253) (Tr.node (17179869184, 29731345497) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30048684848) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37514138387)`. -/
def tailBranch38541 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37514138387) (Tr.node (17179869184, 32973636069) (Tr.node (17179869184,
    30942047022) (Tr.node (17179869184, 30124975939) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29781240650) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30339482484) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001366243) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31131203099) (Tr.node (17179869184, 30182068099) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29947699819) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30593955371) (Tr.node (17179869184, 29730579385) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30048240941) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37503472554)`. -/
def tailBranch38554 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37503472554) (Tr.node (17179869184, 32964334182) (Tr.node (17179869184,
    30940282677) (Tr.node (17179869184, 30124655312) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29781136903) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30338941774) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001366147) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31130977659) (Tr.node (17179869184, 30181141049) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29947188664) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30593949493) (Tr.node (17179869184, 29729813506) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30047797230) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37502930838)`. -/
def tailBranch38567 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37502930838) (Tr.node (17179869184, 32949840297) (Tr.node (17179869184,
    30939120941) (Tr.node (17179869184, 30124424072) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29781033190) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30338578984) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001361198) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31130971174) (Tr.node (17179869184, 30180405040) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29946600102) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30593943620) (Tr.node (17179869184, 29728975175) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30047253893) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37499798650)`. -/
def tailBranch38580 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37499798650) (Tr.node (17179869184, 32940568365) (Tr.node (17179869184,
    30938435519) (Tr.node (17179869184, 30124103813) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29780897898) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30338358564) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001361101) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31130964698) (Tr.node (17179869184, 30179669453) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29945928740) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30593933748) (Tr.node (17179869184, 29728209741) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30046600950) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37499279262)`. -/
def tailBranch38593 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37499279262) (Tr.node (17179869184, 32926148803) (Tr.node (17179869184,
    30937276704) (Tr.node (17179869184, 30123872763) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29780794244) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30338245105) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001356159) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31130867420) (Tr.node (17179869184, 30178744224) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29945340574) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30593927906) (Tr.node (17179869184, 29727444541) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30045948297) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37498762318)`. -/
def tailBranch38606 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37498762318) (Tr.node (17179869184, 32911760019) (Tr.node (17179869184,
    30936119070) (Tr.node (17179869184, 30123641829) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29780690624) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30338131722) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001351219) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31130770276) (Tr.node (17179869184, 30177819525) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29944752620) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30593922069) (Tr.node (17179869184, 29726679574) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30045295932) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37495755268)`. -/
def tailBranch38619 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37495755268) (Tr.node (17179869184, 32902527804) (Tr.node (17179869184,
    30934962616) (Tr.node (17179869184, 30123322145) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29780614401) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30338089950) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001334141) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31130673266) (Tr.node (17179869184, 30176683962) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29944242252) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30593858719) (Tr.node (17179869184, 29725914839) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30044753417) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37478414075)`. -/
def tailBranch38632 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37478414075) (Tr.node (17179869184, 32888212262) (Tr.node (17179869184,
    30933213076) (Tr.node (17179869184, 30123091400) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29780561363) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30338048207) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001297647) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31130576390) (Tr.node (17179869184, 30175549048) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29943654750) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30593852870) (Tr.node (17179869184, 29725219520) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30044101680) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37435224331)`. -/
def tailBranch38645 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37435224331) (Tr.node (17179869184, 32879009580) (Tr.node (17179869184,
    30932058432) (Tr.node (17179869184, 30122860770) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29780527306) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30338042982) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001234477) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31130570299) (Tr.node (17179869184, 30174625704) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29943067461) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30593789692) (Tr.node (17179869184, 29724455272) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30043330820) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37392234079)`. -/
def tailBranch38658 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37392234079) (Tr.node (17179869184, 32869826376) (Tr.node (17179869184,
    30930904961) (Tr.node (17179869184, 30122630255) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29780493261) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30338037761) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001171332) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31130564217) (Tr.node (17179869184, 30173702887) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29942480383) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30593726566) (Tr.node (17179869184, 29723691257) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30042560300) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37312568161)`. -/
def tailBranch38671 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37312568161) (Tr.node (17179869184, 32864600940) (Tr.node (17179869184,
    30929162073) (Tr.node (17179869184, 30122399855) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29780459226) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30337996173) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001134863) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31130558143) (Tr.node (17179869184, 30172570167) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29941810928) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30593720688) (Tr.node (17179869184, 29722996531) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30041909325) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37185493764)`. -/
def tailBranch38684 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37185493764) (Tr.node (17179869184, 32855465888) (Tr.node (17179869184,
    30928010403) (Tr.node (17179869184, 30122081156) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29780406279) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30337990946) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001117781) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31130342318) (Tr.node (17179869184, 30171648288) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29941053755) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30593714815) (Tr.node (17179869184, 29722233001) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30041367731) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37000576351)`. -/
def tailBranch38697 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37000576351) (Tr.node (17179869184, 32846350048) (Tr.node (17179869184,
    30927327082) (Tr.node (17179869184, 30121850944) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29780372261) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30337987445) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001100706) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31130336178) (Tr.node (17179869184, 30170726934) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29940384751) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30593705318) (Tr.node (17179869184, 29721397465) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30040925381) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 36816497568)`. -/
def tailBranch38710 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 36816497568) (Tr.node (17179869184, 32837253338) (Tr.node (17179869184,
    30926644452) (Tr.node (17179869184, 30121620847) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29780338255) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30337983948) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001083638) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31130330046) (Tr.node (17179869184, 30169806104) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29939715988) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30593695829) (Tr.node (17179869184, 29720562182) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30040483227) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 36565069206)`. -/
def tailBranch38723 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 36565069206) (Tr.node (17179869184, 32828175679) (Tr.node (17179869184,
    30925497339) (Tr.node (17179869184, 30121464742) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29780285374) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30337978756) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001066576) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31130116079) (Tr.node (17179869184, 30169073802) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29939047465) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30593690012) (Tr.node (17179869184, 29719651741) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30040130131) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 36382363349)`. -/
def tailBranch38736 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 36382363349) (Tr.node (17179869184, 32822976804) (Tr.node (17179869184,
    30924351384) (Tr.node (17179869184, 30121368268) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29780232510) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30337937520) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001061605) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31130109882) (Tr.node (17179869184, 30168154133) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29938291479) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30593627679) (Tr.node (17179869184, 29718741577) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30039856023) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 36256965421)`. -/
def tailBranch38749 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 36256965421) (Tr.node (17179869184, 32813946156) (Tr.node (17179869184,
    30923670003) (Tr.node (17179869184, 30121317107) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29780198526) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30337896311) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001056636) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31130103693) (Tr.node (17179869184, 30167026027) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29937535764) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30593621851) (Tr.node (17179869184, 29717753113) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30039503274) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 36132126061)`. -/
def tailBranch38762 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 36132126061) (Tr.node (17179869184, 32804934303) (Tr.node (17179869184,
    30922989309) (Tr.node (17179869184, 30121265972) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29780164553) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30337855129) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001051669) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31130097512) (Tr.node (17179869184, 30165898562) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29936780320) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30593616027) (Tr.node (17179869184, 29716764950) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30039150681) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 36007840313)`. -/
def tailBranch38775 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 36007840313) (Tr.node (17179869184, 32799754090) (Tr.node (17179869184,
    30921847866) (Tr.node (17179869184, 30121245847) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29780111755) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30337849914) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001046704) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31130005929) (Tr.node (17179869184, 30164980234) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29936112666) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30593553982) (Tr.node (17179869184, 29715855567) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30038876870) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35829168689)`. -/
def tailBranch38788 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35829168689) (Tr.node (17179869184, 32797342132) (Tr.node (17179869184,
    30921168136) (Tr.node (17179869184, 30121194781) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29780058975) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30337846512) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001029700) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31129914470) (Tr.node (17179869184, 30164249407) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29935357797) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30593491986) (Tr.node (17179869184, 29715021647) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30038671836) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35705756599)`. -/
def tailBranch38801 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35705756599) (Tr.node (17179869184, 32792190115) (Tr.node (17179869184,
    30920029508) (Tr.node (17179869184, 30121098675) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29780025025) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30337841316) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001024736) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31129908475) (Tr.node (17179869184, 30163684518) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29934690591) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30593430040) (Tr.node (17179869184, 29714259880) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30038466893) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35582884607)`. -/
def tailBranch38814 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35582884607) (Tr.node (17179869184, 32787048732) (Tr.node (17179869184,
    30918892023) (Tr.node (17179869184, 30121002617) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779991086) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30337836124) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001019773) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31129902488) (Tr.node (17179869184, 30163119949) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29934023625) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30593368144) (Tr.node (17179869184, 29713498344) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30038262040) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35504360313)`. -/
def tailBranch38827 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35504360313) (Tr.node (17179869184, 32784642515) (Tr.node (17179869184,
    30918213536) (Tr.node (17179869184, 30120847523) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779971822) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30337795254) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001002803) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31129695072) (Tr.node (17179869184, 30162699669) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29933269632) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30593362259) (Tr.node (17179869184, 29712805614) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30038057277) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35460041032)`. -/
def tailBranch38840 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35460041032) (Tr.node (17179869184, 32782241245) (Tr.node (17179869184,
    30917078845) (Tr.node (17179869184, 30120751535) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779963100) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30337790056) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000997841) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31129002071) (Tr.node (17179869184, 30162402297) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29932515910) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30593353216) (Tr.node (17179869184, 29712178394) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30037911166) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35440040791)`. -/
def tailBranch38853 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35440040791) (Tr.node (17179869184, 32777144720) (Tr.node (17179869184,
    30915945290) (Tr.node (17179869184, 30120655593) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779960794) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30337786715) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000992881) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31127541622) (Tr.node (17179869184, 30161982568) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29931669961) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30593282128) (Tr.node (17179869184, 29711551365) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30037706610) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35420126572)`. -/
def tailBranch38866 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35420126572) (Tr.node (17179869184, 32772058629) (Tr.node (17179869184,
    30914812869) (Tr.node (17179869184, 30120559699) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779958489) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30337783376) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000987923) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31126083136) (Tr.node (17179869184, 30161563077) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29930824316) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30593211097) (Tr.node (17179869184, 29710924525) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30037502144) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35414789905)`. -/
def tailBranch38879 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35414789905) (Tr.node (17179869184, 32769663118) (Tr.node (17179869184,
    30914135901) (Tr.node (17179869184, 30120463852) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779949781) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30337778214) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000970997) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31125391244) (Tr.node (17179869184, 30161266082) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29929978973) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30593019629) (Tr.node (17179869184, 29710232694) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30037356179) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35409475997)`. -/
def tailBranch38892 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35409475997) (Tr.node (17179869184, 32767272492) (Tr.node (17179869184,
    30913797305) (Tr.node (17179869184, 30120309272) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779941076) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30337737686) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000954078) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31125182461) (Tr.node (17179869184, 30161070384) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29929036295) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30592948638) (Tr.node (17179869184, 29709472709) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30037258840) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35389976171)`. -/
def tailBranch38905 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35389976171) (Tr.node (17179869184, 32762230327) (Tr.node (17179869184,
    30913122080) (Tr.node (17179869184, 30120213494) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779932374) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30337732518) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000949119) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31124973956) (Tr.node (17179869184, 30160773788) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29927991057) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30592939502) (Tr.node (17179869184, 29708781276) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30037113025) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35370558798)`. -/
def tailBranch38918 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35370558798) (Tr.node (17179869184, 32757198399) (Tr.node (17179869184,
    30912447528) (Tr.node (17179869184, 30120117763) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779923675) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30337727353) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000944162) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31124765731) (Tr.node (17179869184, 30160477359) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29926946192) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30592930373) (Tr.node (17179869184, 29708090053) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30036967274) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35328489401)`. -/
def tailBranch38931 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35328489401) (Tr.node (17179869184, 32754813550) (Tr.node (17179869184,
    30912109387) (Tr.node (17179869184, 30120066750) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779921368) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30337686974) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000939207) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31124758684) (Tr.node (17179869184, 30160181097) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29925793627) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30592859695) (Tr.node (17179869184, 29707330799) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30036763394) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35309157917)`. -/
def tailBranch38944 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35309157917) (Tr.node (17179869184, 32749808279) (Tr.node (17179869184,
    30911436565) (Tr.node (17179869184, 30119971140) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779912677) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30337578168) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000939090) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31124751646) (Tr.node (17179869184, 30159985687) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29924749471) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30592669693) (Tr.node (17179869184, 29706639973) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30036559603) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35303752979)`. -/
def tailBranch38957 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35303752979) (Tr.node (17179869184, 32744813111) (Tr.node (17179869184,
    30910316054) (Tr.node (17179869184, 30119817101) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779893526) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30337469435) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000936724) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31124545152) (Tr.node (17179869184, 30159790387) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29923705688) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30592302869) (Tr.node (17179869184, 29706014305) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30036413996) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35298370515)`. -/
def tailBranch38970 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35298370515) (Tr.node (17179869184, 32739828003) (Tr.node (17179869184,
    30909196653) (Tr.node (17179869184, 30119663138) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779874381) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30337360772) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000934360) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31124338933) (Tr.node (17179869184, 30159595197) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29922662278) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30591936334) (Tr.node (17179869184, 29705388825) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30036268454) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35298293179)`. -/
def tailBranch38983 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35298293179) (Tr.node (17179869184, 32737449453) (Tr.node (17179869184,
    30908525056) (Tr.node (17179869184, 30119437033) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779865693) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30337252182) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000934243) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31124331758) (Tr.node (17179869184, 30159299789) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29921511478) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30591746549) (Tr.node (17179869184, 29704825204) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30036171260) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35298216161)`. -/
def tailBranch38996 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35298216161) (Tr.node (17179869184, 32732490496) (Tr.node (17179869184,
    30908186943) (Tr.node (17179869184, 30119211040) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779846565) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30337042517) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000931883) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31124126528) (Tr.node (17179869184, 30158883621) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29920248110) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30591675722) (Tr.node (17179869184, 29704200121) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30036112659) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35298139460)`. -/
def tailBranch39009 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35298139460) (Tr.node (17179869184, 32724029700) (Tr.node (17179869184,
    30907517058) (Tr.node (17179869184, 30119057240) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779812939) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30336934013) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000929524) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31124119289) (Tr.node (17179869184, 30158588483) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29918867011) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30591486353) (Tr.node (17179869184, 29703510437) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30036015569) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35298063073)`. -/
def tailBranch39022 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35298063073) (Tr.node (17179869184, 32715585808) (Tr.node (17179869184,
    30906847835) (Tr.node (17179869184, 30118903515) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779779324) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30336825581) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000927165) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31124112060) (Tr.node (17179869184, 30158293511) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29917486403) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30591297133) (Tr.node (17179869184, 29702820961) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30035918522) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35297986997)`. -/
def tailBranch39035 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35297986997) (Tr.node (17179869184, 32710644406) (Tr.node (17179869184,
    30906510179) (Tr.node (17179869184, 30118808031) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779727176) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30336717219) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000915537) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31123908520) (Tr.node (17179869184, 30158098617) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29916224305) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30591108062) (Tr.node (17179869184, 29702063790) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30035859967) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35295096646)`. -/
def tailBranch39048 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35295096646) (Tr.node (17179869184, 32708264387) (Tr.node (17179869184,
    30906172856) (Tr.node (17179869184, 30118654489) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779693577) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30336676774) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000903914) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31123901227) (Tr.node (17179869184, 30157903832) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29914844725) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30591037246) (Tr.node (17179869184, 29701235799) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30035830212) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35295025506)`. -/
def tailBranch39061 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35295025506) (Tr.node (17179869184, 32703348586) (Tr.node (17179869184,
    30906054084) (Tr.node (17179869184, 30118559074) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779674460) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30336568609) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000876026) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31123698656) (Tr.node (17179869184, 30157609479) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29913583484) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30590848587) (Tr.node (17179869184, 29700479064) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30035800470) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35294954652)`. -/
def tailBranch39074 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35294954652) (Tr.node (17179869184, 32698442530) (Tr.node (17179869184,
    30905935429) (Tr.node (17179869184, 30118463705) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779655349) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30336460515) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000848148) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31123496351) (Tr.node (17179869184, 30157315292) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29912322692) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30590660077) (Tr.node (17179869184, 29699722556) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30035770741) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35290090666)`. -/
def tailBranch39087 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35290090666) (Tr.node (17179869184, 32696068409) (Tr.node (17179869184,
    30905816890) (Tr.node (17179869184, 30118310452) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779646651) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30336252346) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000797040) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31122835720) (Tr.node (17179869184, 30157120734) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29911062350) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30590297733) (Tr.node (17179869184, 29698966276) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30035760114) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35285246096)`. -/
def tailBranch39100 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35285246096) (Tr.node (17179869184, 32691187588) (Tr.node (17179869184,
    30905481696) (Tr.node (17179869184, 30118085729) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779644317) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30336044312) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000769177) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31121455452) (Tr.node (17179869184, 30156826937) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29909684861) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30589935674) (Tr.node (17179869184, 29698277925) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30035758970) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35285167704)`. -/
def tailBranch39113 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35285167704) (Tr.node (17179869184, 32686316385) (Tr.node (17179869184,
    30905363231) (Tr.node (17179869184, 30117861116) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779635627) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30335936321) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000718119) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31120795780) (Tr.node (17179869184, 30156413668) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29908425374) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30589573898) (Tr.node (17179869184, 29697654270) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30035757827) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35285089622)`. -/
def tailBranch39126 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35285089622) (Tr.node (17179869184, 32681454761) (Tr.node (17179869184,
    30905244883) (Tr.node (17179869184, 30117636612) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779626940) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30335828400) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000667081) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31120136971) (Tr.node (17179869184, 30156000630) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29907166335) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30589212406) (Tr.node (17179869184, 29697030802) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30035756685) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35280368197)`. -/
def tailBranch39139 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35280368197) (Tr.node (17179869184, 32673236257) (Tr.node (17179869184,
    30905232772) (Tr.node (17179869184, 30117327263) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779618256) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30335787871) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000585930) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31119479023) (Tr.node (17179869184, 30155448115) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29906019857) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30589024178) (Tr.node (17179869184, 29696407521) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30035755437) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35263953968)`. -/
def tailBranch39152 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35263953968) (Tr.node (17179869184, 32668387953) (Tr.node (17179869184,
    30905217529) (Tr.node (17179869184, 30116919601) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779599207) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30335782352) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000534921) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31119275751) (Tr.node (17179869184, 30154736060) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29904980595) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30588836097) (Tr.node (17179869184, 29695720058) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30035754298) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch39165 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35259237548) (Tr.node (17179869184, 31119267377) (Tr.node
    (17179869184, 30154024402) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29904043217) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30588764942) (Tr.node (17179869184,
    29694965308) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30035753159) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 32666017655) (Tr.node (17179869184,
    30335741910) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000507074) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30905090426) (Tr.node (17179869184, 29779590526) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30116400198) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch39178 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35254539516) (Tr.node (17179869184, 31119259013) (Tr.node
    (17179869184, 30153313142) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29903106172) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30588693842) (Tr.node (17179869184,
    29694210785) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30035752020) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 32663651982) (Tr.node (17179869184,
    30335701493) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000479238) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30904963446) (Tr.node (17179869184, 29779581848) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30115881048) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch39191 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35254441362) (Tr.node (17179869184, 31119057372) (Tr.node
    (17179869184, 30152761609) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29902169460) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30588683808) (Tr.node (17179869184,
    29693523901) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30035741479) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 32661290916) (Tr.node (17179869184,
    30335594194) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000467585) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30904836590) (Tr.node (17179869184, 29779579509) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30115236893) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch39204 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35252110978) (Tr.node (17179869184, 31119048945) (Tr.node
    (17179869184, 30152349376) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29901329174) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30588612888) (Tr.node (17179869184,
    29692837224) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30035712054) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 32660515291) (Tr.node (17179869184,
    30335388143) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000465174) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30904709858) (Tr.node (17179869184, 29779570839) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30114593052) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch39217 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35252017954) (Tr.node (17179869184, 31118978974) (Tr.node
    (17179869184, 30152056080) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29900393162) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30588602844) (Tr.node (17179869184,
    29692214934) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30035654288) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 32660463599) (Tr.node (17179869184,
    30335182226) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000465080) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30904694465) (Tr.node (17179869184, 29779562172) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30113811014) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch39230 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35251925288) (Tr.node (17179869184, 31118909093) (Tr.node
    (17179869184, 30151762947) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29899457480) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30588592807) (Tr.node (17179869184,
    29691592831) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30035596548) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 32660412007) (Tr.node (17179869184,
    30334976442) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000464986) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30904679087) (Tr.node (17179869184, 29779553508) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30113029358) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch39243 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35251832976) (Tr.node (17179869184, 31118900866) (Tr.node
    (17179869184, 30151568355) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29898421055) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30588522190) (Tr.node (17179869184,
    29691031874) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30035567140) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 32660234107) (Tr.node (17179869184,
    30334640521) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000464892) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30904663725) (Tr.node (17179869184, 29779551168) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30112386329) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch39256 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35247420600) (Tr.node (17179869184, 31118892650) (Tr.node
    (17179869184, 30151275608) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29897278812) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30588336395) (Tr.node (17179869184,
    29690410163) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30035556585) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 32660183280) (Tr.node (17179869184,
    30334434930) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000460215) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30904537963) (Tr.node (17179869184, 29779548829) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30111868293) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch39269 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35247324813) (Tr.node (17179869184, 31118884445) (Tr.node
    (17179869184, 30151081183) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29896243084) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30588150745) (Tr.node (17179869184,
    29689849525) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30035555426) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 32660007112) (Tr.node (17179869184,
    30334327727) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000444079) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30904195896) (Tr.node (17179869184, 29779540179) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30111461651) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch39282 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35247229388) (Tr.node (17179869184, 31118876251) (Tr.node
    (17179869184, 30150886866) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29895207723) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30587965238) (Tr.node (17179869184,
    29689289055) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30035554267) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 32659831283) (Tr.node (17179869184,
    30334220593) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000427949) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30903854160) (Tr.node (17179869184, 29779531532) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30111055207) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch39295 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35242922819) (Tr.node (17179869184, 31118680348) (Tr.node
    (17179869184, 30150594727) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29894172728) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30587894636) (Tr.node (17179869184,
    29688667941) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30035553109) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 32659781853) (Tr.node (17179869184,
    30334179952) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000393514) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30903191503) (Tr.node (17179869184, 29779512602) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30110648960) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch39308 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35242823985) (Tr.node (17179869184, 31118672092) (Tr.node
    (17179869184, 30150185034) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29893138100) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30587709527) (Tr.node (17179869184,
    29687983105) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30035551918) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 32659732517) (Tr.node (17179869184,
    30334073010) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000377391) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30902103550) (Tr.node (17179869184, 29779479423) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30110242911) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch39321 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35238576729) (Tr.node (17179869184, 31118604500) (Tr.node
    (17179869184, 30149893160) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29892204491) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30587638966) (Tr.node (17179869184,
    29687298475) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30035550763) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 32658993817) (Tr.node (17179869184,
    30334032388) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000342992) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30901016647) (Tr.node (17179869184, 29779428037) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30109726360) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch39334 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35234345292) (Tr.node (17179869184, 31118536994) (Tr.node
    (17179869184, 30149601447) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29891271214) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30587568460) (Tr.node (17179869184,
    29686614049) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30035549608) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 32658256525) (Tr.node (17179869184,
    30333991793) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000308606) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30899930794) (Tr.node (17179869184, 29779376668) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30109210060) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch39347 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35234239300) (Tr.node (17179869184, 31118165998) (Tr.node
    (17179869184, 30149309896) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29890237755) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30587383999) (Tr.node (17179869184,
    29685862914) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30035539128) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 32657520636) (Tr.node (17179869184,
    30333985973) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000249144) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30899269614) (Tr.node (17179869184, 29779343511) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30108694011) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch39360 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35234133699) (Tr.node (17179869184, 31118098433) (Tr.node
    (17179869184, 30149115932) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29889099085) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30587032118) (Tr.node (17179869184,
    29685178879) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30035537972) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 32657470058) (Tr.node (17179869184,
    30333980156) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000189704) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30898186309) (Tr.node (17179869184, 29779324588) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30108054550) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch39373 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35232217635) (Tr.node (17179869184, 31118030954) (Tr.node
    (17179869184, 30148999664) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29888066320) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30586847832) (Tr.node (17179869184,
    29684558767) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30035527506) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 32657305508) (Tr.node (17179869184,
    30333977790) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000130288) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30896578306) (Tr.node (17179869184, 29779305671) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30107538944) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch39386 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35230308601) (Tr.node (17179869184, 31117963561) (Tr.node
    (17179869184, 30148883460) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29887033919) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30586663690) (Tr.node (17179869184,
    29683938840) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30035517045) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 32657141270) (Tr.node (17179869184,
    30333975426) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000070895) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30894971849) (Tr.node (17179869184, 29779286761) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30107023588) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch39399 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35220889824) (Tr.node (17179869184, 31117596070) (Tr.node
    (17179869184, 30148767320) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29885896532) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30586593120) (Tr.node (17179869184,
    29683379631) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30035487982) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 32656977342) (Tr.node (17179869184,
    30333945411) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29999979706) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30893890756) (Tr.node (17179869184, 29779253662) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30106618563) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch39412 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35218977712) (Tr.node (17179869184, 31117528619) (Tr.node
    (17179869184, 30148573930) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29884649153) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30586582628) (Tr.node (17179869184,
    29682877976) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30035458931) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 32656928727) (Tr.node (17179869184,
    30333943042) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29999849965) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30893230619) (Tr.node (17179869184, 29779234760) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30106103762) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch39425 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35217072541) (Tr.node (17179869184, 31117521239) (Tr.node
    (17179869184, 30148283817) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29883402215) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30586512233) (Tr.node (17179869184,
    29682430720) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30035402028) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 32656880203) (Tr.node (17179869184,
    30333937305) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29999758833) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30892887627) (Tr.node (17179869184, 29779226098) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30105699079) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch39438 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35215174261) (Tr.node (17179869184, 31117513869) (Tr.node
    (17179869184, 30147993864) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29882155716) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30586441893) (Tr.node (17179869184,
    29681983598) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30035345151) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 32656831770) (Tr.node (17179869184,
    30333931571) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29999667737) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30892544963) (Tr.node (17179869184, 29779217438) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30105294592) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch39451 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35206001234) (Tr.node (17179869184, 31117447127) (Tr.node
    (17179869184, 30147704071) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29880794398) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30586431373) (Tr.node (17179869184,
    29681482426) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30035288297) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 32656671888) (Tr.node (17179869184,
    30333925841) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29999538179) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30891887422) (Tr.node (17179869184, 29779215067) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30104986810) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch39464 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35204100250) (Tr.node (17179869184, 31117439850) (Tr.node
    (17179869184, 30147510963) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29879548738) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30586361207) (Tr.node (17179869184,
    29680981403) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30035194422) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 32656624145) (Tr.node (17179869184,
    30333923502) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29999363441) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30891545161) (Tr.node (17179869184, 29779215048) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30104679176) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch39477 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35202206068) (Tr.node (17179869184, 31117373501) (Tr.node
    (17179869184, 30147317962) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29878413526) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30586350678) (Tr.node (17179869184,
    29680423318) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30035054333) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 32656465780) (Tr.node (17179869184,
    30333893822) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29999188770) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30891415846) (Tr.node (17179869184, 29779213452) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30104275374) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch39490 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35200318638) (Tr.node (17179869184, 31117307235) (Tr.node
    (17179869184, 30147125066) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29877278714) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30586340158) (Tr.node (17179869184,
    29679865399) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30034914304) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 32656307711) (Tr.node (17179869184,
    30333864161) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29999014166) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30891286653) (Tr.node (17179869184, 29779211857) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30103871767) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch39503 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35191380678) (Tr.node (17179869184, 31116948674) (Tr.node
    (17179869184, 30147009067) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29876249078) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30586329645) (Tr.node (17179869184,
    29679247413) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30034718944) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 32655287570) (Tr.node (17179869184,
    30333861811) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29998884760) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30890945871) (Tr.node (17179869184, 29779204767) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30103359151) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch39516 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35170275862) (Tr.node (17179869184, 31116066353) (Tr.node
    (17179869184, 30146893132) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29875219804) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30586259890) (Tr.node (17179869184,
    29678566329) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30034579014) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 32652662568) (Tr.node (17179869184,
    30333832216) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29998793767) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30890605414) (Tr.node (17179869184, 29779188274) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30102955884) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch39529 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35131996631) (Tr.node (17179869184, 31115708181) (Tr.node
    (17179869184, 30146834534) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29874086265) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30586249368) (Tr.node (17179869184,
    29677948693) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30034439143) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 32650042432) (Tr.node (17179869184,
    30333829860) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29998664477) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30889954046) (Tr.node (17179869184, 29779158473) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30102552811) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch39542 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35093851950) (Tr.node (17179869184, 31115350458) (Tr.node
    (17179869184, 30146775969) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29872953124) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30586238854) (Tr.node (17179869184,
    29677331241) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30034299333) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 32647427143) (Tr.node (17179869184,
    30333827507) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29998535237) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30889303298) (Tr.node (17179869184, 29779128683) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30102149931) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch39555 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35033795181) (Tr.node (17179869184, 31115283506) (Tr.node
    (17179869184, 30146755299) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29871924864) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30586235425) (Tr.node (17179869184,
    29676713973) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30034205615) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 32646407725) (Tr.node (17179869184,
    30333821925) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29998361064) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30888653167) (Tr.node (17179869184, 29779081702) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30101638470) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch39568 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34947079704) (Tr.node (17179869184, 31114927186) (Tr.node
    (17179869184, 30146753215) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29870996324) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30586187279) (Tr.node (17179869184,
    29676156946) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30034148773) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 32643805683) (Tr.node (17179869184,
    30333816347) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29998135310) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30887594671) (Tr.node (17179869184, 29779013649) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30101005609) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch39581 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34887356024) (Tr.node (17179869184, 31114054355) (Tr.node
    (17179869184, 30146732584) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29869968822) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30586042853) (Tr.node (17179869184,
    29675657035) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30034055152) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 32638902624) (Tr.node (17179869184,
    30333814013) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29997961254) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30886945432) (Tr.node (17179869184, 29778920646) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30100373053) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch39594 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34827839359) (Tr.node (17179869184, 31113182615) (Tr.node
    (17179869184, 30146711963) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29868941680) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30585898538) (Tr.node (17179869184,
    29675157272) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033961572) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 32634008570) (Tr.node (17179869184,
    30333811680) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29997787264) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30886296807) (Tr.node (17179869184, 29778827673) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30099740801) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch39607 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34768528279) (Tr.node (17179869184, 31112311962) (Tr.node
    (17179869184, 30146691354) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29867810715) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30585850394) (Tr.node (17179869184,
    29674711473) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033904775) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 32626114751) (Tr.node (17179869184,
    30333806136) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29997658193) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30885956881) (Tr.node (17179869184, 29778734730) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30099230157) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch39620 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34683304980) (Tr.node (17179869184, 31110703336) (Tr.node
    (17179869184, 30146633137) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29866680147) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30585802288) (Tr.node (17179869184,
    29674265806) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033875606) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 32614522438) (Tr.node (17179869184,
    30333803814) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29997484356) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30885617277) (Tr.node (17179869184, 29778613007) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30098828046) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch39633 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34624319530) (Tr.node (17179869184, 31108134659) (Tr.node
    (17179869184, 30146574951) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29865440912) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30585798773) (Tr.node (17179869184,
    29673870962) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033864932) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 32606651331) (Tr.node (17179869184,
    30333774683) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29997355368) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30885486848) (Tr.node (17179869184, 29778458652) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30098521432) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch39646 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34565535739) (Tr.node (17179869184, 31105569175) (Tr.node
    (17179869184, 30146516797) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29864202112) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30585795261) (Tr.node (17179869184,
    29673476236) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033854263) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 32598794574) (Tr.node (17179869184,
    30333745571) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29997226430) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30885356543) (Tr.node (17179869184, 29778304346) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30098214965) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch39659 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34481375321) (Tr.node (17179869184, 31103964435) (Tr.node
    (17179869184, 30146496187) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29862963746) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30585785189) (Tr.node (17179869184,
    29673030998) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033852972) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 32590952115) (Tr.node (17179869184,
    30333716477) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29997097542) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30885018383) (Tr.node (17179869184, 29778182721) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30097990919) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch39672 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34397500677) (Tr.node (17179869184, 31103094534) (Tr.node
    (17179869184, 30146494063) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29861834650) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30585717726) (Tr.node (17179869184,
    29672585892) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033842318) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 32583123902) (Tr.node (17179869184,
    30333714139) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29997006741) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30884680542) (Tr.node (17179869184, 29778089876) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30097836351) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch39685 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34339156900) (Tr.node (17179869184, 31101494812) (Tr.node
    (17179869184, 30146473491) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29860809707) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30585707646) (Tr.node (17179869184,
    29672191488) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033841027) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 32571665895) (Tr.node (17179869184,
    30333711802) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29996877967) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30884038858) (Tr.node (17179869184, 29778021916) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30097738353) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch39698 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34281009897) (Tr.node (17179869184, 31099897069) (Tr.node
    (17179869184, 30146452930) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29859785122) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30585697573) (Tr.node (17179869184,
    29671797201) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033839736) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 32560228626) (Tr.node (17179869184,
    30333709466) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29996749244) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30883397777) (Tr.node (17179869184, 29777953977) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30097640403) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch39711 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34223058347) (Tr.node (17179869184, 31099028862) (Tr.node
    (17179869184, 30146395063) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29858657286) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30585694145) (Tr.node (17179869184,
    29671352522) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033838759) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 32544505313) (Tr.node (17179869184,
    30333704065) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29996620569) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30882357859) (Tr.node (17179869184, 29777861239) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30097586114) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch39724 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34185628575) (Tr.node (17179869184, 31098161726) (Tr.node
    (17179869184, 30146281078) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29857633383) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30585684112) (Tr.node (17179869184,
    29670958454) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033837471) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 32523834505) (Tr.node (17179869184,
    30333701740) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29996447414) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30880824122) (Tr.node (17179869184, 29777768530) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30097488281) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch39737 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34164160668) (Tr.node (17179869184, 31097801257) (Tr.node
    (17179869184, 30146223248) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29856708323) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30585674086) (Tr.node (17179869184,
    29670611914) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033836497) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 32508159466) (Tr.node (17179869184,
    30333672914) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29996223229) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30879785734) (Tr.node (17179869184, 29777700642) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30097434027) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch39750 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34142764203) (Tr.node (17179869184, 31097441232) (Tr.node
    (17179869184, 30146165449) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29855783586) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30585664067) (Tr.node (17179869184,
    29670265476) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033835523) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 32492512595) (Tr.node (17179869184,
    30333644106) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29995999129) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30878748318) (Tr.node (17179869184, 29777632776) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30097379798) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch39751 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch38086 tailBranch39750

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch39763 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34132789985) (Tr.node (17179869184, 31096578801) (Tr.node
    (17179869184, 30146144869) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29854760827) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30585654057) (Tr.node (17179869184,
    29669963461) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033834549) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 32481142545) (Tr.node (17179869184,
    30333559414) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29995717511) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30877219895) (Tr.node (17179869184, 29777540174) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30097356344) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch39764 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch38099 tailBranch39763

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch39776 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34129898425) (Tr.node (17179869184, 31096219176) (Tr.node
    (17179869184, 30146142696) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29853738425) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30585587496) (Tr.node (17179869184,
    29669702798) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033833576) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 32469792853) (Tr.node (17179869184,
    30333389540) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29995371862) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30875106814) (Tr.node (17179869184, 29777419018) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30097350942) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch39777 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch38112 tailBranch39776

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch39789 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34129834759) (Tr.node (17179869184, 31095359607) (Tr.node
    (17179869184, 30146140183) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29852814591) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30585577477) (Tr.node (17179869184,
    29669442212) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033823950) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 32454246221) (Tr.node (17179869184,
    30333105298) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29995090436) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30872995704) (Tr.node (17179869184, 29777326466) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30097327522) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch39790 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch38125 tailBranch39789

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch39802 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34129771302) (Tr.node (17179869184, 31094501092) (Tr.node
    (17179869184, 30146137671) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29851891078) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30585567465) (Tr.node (17179869184,
    29669181704) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033814328) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 32438727327) (Tr.node (17179869184,
    30332821236) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29994809118) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30870886563) (Tr.node (17179869184, 29777233944) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30097304114) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch39803 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch38138 tailBranch39802

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch39815 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34128379716) (Tr.node (17179869184, 31092932085) (Tr.node
    (17179869184, 30146116158) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29850869817) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30585501177) (Tr.node (17179869184,
    29668880084) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033813352) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 32427424472) (Tr.node (17179869184,
    30332651557) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29994585344) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30869362333) (Tr.node (17179869184, 29777166150) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30097280716) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch39816 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch38151 tailBranch39815

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch39828 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34126992671) (Tr.node (17179869184, 31090442499) (Tr.node
    (17179869184, 30146113644) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29849946916) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30585329257) (Tr.node (17179869184,
    29668619718) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033803744) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 32411968779) (Tr.node (17179869184,
    30332367934) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29994361656) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30867257704) (Tr.node (17179869184, 29777119236) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30097226749) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch39829 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch38164 tailBranch39828

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch39841 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34126934406) (Tr.node (17179869184, 31087955951) (Tr.node
    (17179869184, 30146092170) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29849117331) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30585157466) (Tr.node (17179869184,
    29668318290) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033776601) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 32400699222) (Tr.node (17179869184,
    30332084490) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29994080708) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30865155031) (Tr.node (17179869184, 29777072336) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30097203362) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch39842 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch38177 tailBranch39841

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch39854 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34126876329) (Tr.node (17179869184, 31085472433) (Tr.node
    (17179869184, 30146070707) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29848288036) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30584985804) (Tr.node (17179869184,
    29668016951) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033749470) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 32389449628) (Tr.node (17179869184,
    30331801223) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29993799867) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30863054312) (Tr.node (17179869184, 29777025451) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30097179986) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch39855 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch38190 tailBranch39854

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch39867 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34125524077) (Tr.node (17179869184, 31083908093) (Tr.node
    (17179869184, 30146049256) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29847546965) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30584659877) (Tr.node (17179869184,
    29667715701) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033695949) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 32374091743) (Tr.node (17179869184,
    30331631785) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29993576394) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30861534255) (Tr.node (17179869184, 29776978582) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30097126131) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch39868 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch38203 tailBranch39867

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch39880 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34125468526) (Tr.node (17179869184, 31083049979) (Tr.node
    (17179869184, 30146046732) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29846889101) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30584488376) (Tr.node (17179869184,
    29667455607) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033642450) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 32354005313) (Tr.node (17179869184,
    30331546997) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29993295792) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30860015607) (Tr.node (17179869184, 29776948718) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30097029304) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch39881 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch38216 tailBranch39880

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch39893 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34122827026) (Tr.node (17179869184, 31082686683) (Tr.node
    (17179869184, 30146044628) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29846231466) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30584422023) (Tr.node (17179869184,
    29667154548) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033615334) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 32333954277) (Tr.node (17179869184,
    30331517794) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29992951614) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30858982221) (Tr.node (17179869184, 29776901885) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30096877051) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch39894 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch38229 tailBranch39893

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch39906 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34120193979) (Tr.node (17179869184, 31082323828) (Tr.node
    (17179869184, 30146042525) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29845574060) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30584355719) (Tr.node (17179869184,
    29666853578) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033588230) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 32313938511) (Tr.node (17179869184,
    30331488609) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29992607568) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30857949792) (Tr.node (17179869184, 29776855066) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30096724870) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch39907 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch38242 tailBranch39906

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch39919 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34111213540) (Tr.node (17179869184, 31081961413) (Tr.node
    (17179869184, 30146040423) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29844916883) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30584184795) (Tr.node (17179869184,
    29666508699) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033578606) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 32298665227) (Tr.node (17179869184,
    30331459443) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29992327241) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30857308183) (Tr.node (17179869184, 29776825222) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30096504910) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch39920 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch38255 tailBranch39919

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch39932 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34108583058) (Tr.node (17179869184, 31081882810) (Tr.node
    (17179869184, 30146038322) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29844177219) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30584118531) (Tr.node (17179869184,
    29666116954) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033577606) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 32278728426) (Tr.node (17179869184,
    30331456856) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29991983484) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30856964410) (Tr.node (17179869184, 29776808539) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30096285055) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch39933 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch38268 tailBranch39932

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch39945 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34105960913) (Tr.node (17179869184, 31081881169) (Tr.node
    (17179869184, 30146035825) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29843437813) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30583947958) (Tr.node (17179869184,
    29665675386) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033576396) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 32263500940) (Tr.node (17179869184,
    30331427752) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29991639857) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30856620954) (Tr.node (17179869184, 29776778718) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30096065304) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch39946 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch38281 tailBranch39945

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch39958 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34103347053) (Tr.node (17179869184, 31081879530) (Tr.node
    (17179869184, 30146033330) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29842698664) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30583777513) (Tr.node (17179869184,
    29665233949) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033575186) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 32248300052) (Tr.node (17179869184,
    30331398666) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29991296362) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30856277815) (Tr.node (17179869184, 29776748907) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30095845657) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch39959 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch38294 tailBranch39958

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch39971 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34094556443) (Tr.node (17179869184, 31081749929) (Tr.node
    (17179869184, 30146012138) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29841872338) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30583607195) (Tr.node (17179869184,
    29664842522) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033574190) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 32228484883) (Tr.node (17179869184,
    30331314555) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29991016394) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30855639516) (Tr.node (17179869184, 29776702194) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30095693720) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch39972 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch38307 tailBranch39971

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch39984 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34076027069) (Tr.node (17179869184, 31081289229) (Tr.node
    (17179869184, 30145990957) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29841133673) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30583540949) (Tr.node (17179869184,
    29664401360) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033573195) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 32213329380) (Tr.node (17179869184,
    30331146993) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29990673186) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30854615982) (Tr.node (17179869184, 29776634811) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30095597004) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch39985 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch38320 tailBranch39984

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch39997 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34067266596) (Tr.node (17179869184, 31081159664) (Tr.node
    (17179869184, 30145988455) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29840307953) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30583370980) (Tr.node (17179869184,
    29664010149) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033572201) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 32198200211) (Tr.node (17179869184,
    30330867663) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29990260361) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30853117635) (Tr.node (17179869184, 29776543002) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30095543057) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 56167791775)`. -/
def tailBranch39998 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 56167791775) tailBranch38333 tailBranch39997

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch40010 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34058533458) (Tr.node (17179869184, 31081030254) (Tr.node
    (17179869184, 30145985955) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29839482519) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30583201137) (Tr.node (17179869184,
    29663619053) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033571207) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 32183097286) (Tr.node (17179869184,
    30330588507) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29989847692) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30851620665) (Tr.node (17179869184, 29776451222) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30095489135) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 55937245030)`. -/
def tailBranch40011 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 55937245030) tailBranch38346 tailBranch40010

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch40023 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34055892693) (Tr.node (17179869184, 31080901000) (Tr.node
    (17179869184, 30145964838) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29838744564) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30582880091) (Tr.node (17179869184,
    29663228073) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033570007) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 32171990666) (Tr.node (17179869184,
    30330169553) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29989435181) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30850125069) (Tr.node (17179869184, 29776383890) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30095465537) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 55062831137)`. -/
def tailBranch40024 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 55062831137) tailBranch38359 tailBranch40023

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch40036 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34047237914) (Tr.node (17179869184, 31080444055) (Tr.node
    (17179869184, 30145906985) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29837919735) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30582360442) (Tr.node (17179869184,
    29662787477) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033559857) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 32160903245) (Tr.node (17179869184,
    30329750861) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29989092420) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30848067728) (Tr.node (17179869184, 29776337214) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30095459898) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54832648480)`. -/
def tailBranch40037 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54832648480) tailBranch38372 tailBranch40036

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch40049 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34044600244) (Tr.node (17179869184, 31080314837) (Tr.node
    (17179869184, 30145849164) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29837095191) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30581594997) (Tr.node (17179869184,
    29662396712) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033558656) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 32145893210) (Tr.node (17179869184,
    30329472071) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29988680251) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30845360541) (Tr.node (17179869184, 29776269932) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30095454261) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54831211280)`. -/
def tailBranch40050 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54831211280) tailBranch38385 tailBranch40049

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch40062 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34041970703) (Tr.node (17179869184, 31080185775) (Tr.node
    (17179869184, 30145791373) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29836270933) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30580830120) (Tr.node (17179869184,
    29662006063) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033557456) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 32130909033) (Tr.node (17179869184,
    30329193454) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29988268238) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30842655831) (Tr.node (17179869184, 29776202671) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30095448627) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54829795061)`. -/
def tailBranch40063 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54829795061) tailBranch38398 tailBranch40062

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch40075 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34039349240) (Tr.node (17179869184, 31080056866) (Tr.node
    (17179869184, 30145770257) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29835533913) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30579772920) (Tr.node (17179869184,
    29661565886) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033556473) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 32111441859) (Tr.node (17179869184,
    30328775736) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29987780541) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30839215049) (Tr.node (17179869184, 29776135432) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30095425107) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54621143406)`. -/
def tailBranch40076 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54621143406) tailBranch38411 tailBranch40075

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch40088 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34039245923) (Tr.node (17179869184, 31080054893) (Tr.node
    (17179869184, 30145749153) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29834879197) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30578716502) (Tr.node (17179869184,
    29661073257) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033555276) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 32096501904) (Tr.node (17179869184,
    30328191071) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29987368815) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30836514648) (Tr.node (17179869184, 29776043877) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30095419473) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54619290608)`. -/
def tailBranch40089 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54619290608) tailBranch38424 tailBranch40088

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch40101 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34038308297) (Tr.node (17179869184, 31079926560) (Tr.node
    (17179869184, 30145728059) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29834142717) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30577321613) (Tr.node (17179869184,
    29660633323) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033554079) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 32077109655) (Tr.node (17179869184,
    30327411721) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29986881518) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30833080861) (Tr.node (17179869184, 29775924281) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30095395987) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54490319955)`. -/
def tailBranch40102 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54490319955) tailBranch38437 tailBranch40101

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch40114 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34037373526) (Tr.node (17179869184, 31079798379) (Tr.node
    (17179869184, 30145706977) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29833406491) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30575927756) (Tr.node (17179869184,
    29660193519) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033552883) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 32057750584) (Tr.node (17179869184,
    30326632854) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29986394407) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30829650206) (Tr.node (17179869184, 29775804723) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30095372513) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54363128265)`. -/
def tailBranch40115 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54363128265) tailBranch38450 tailBranch40114

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch40127 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34032342995) (Tr.node (17179869184, 31079670351) (Tr.node
    (17179869184, 30145649439) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29832670521) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30574873213) (Tr.node (17179869184,
    29659701356) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033551907) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 32038424577) (Tr.node (17179869184,
    30325631950) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29985983094) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30825401281) (Tr.node (17179869184, 29775713239) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30095366875) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53815961573)`. -/
def tailBranch40128 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53815961573) tailBranch38463 tailBranch40127

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch40140 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34020014428) (Tr.node (17179869184, 31079668288) (Tr.node
    (17179869184, 30145628365) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29831934805) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30573481681) (Tr.node (17179869184,
    29659209338) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033542493) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 32014119823) (Tr.node (17179869184,
    30324853922) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29985641123) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30821156224) (Tr.node (17179869184, 29775621784) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30095343434) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53688516837)`. -/
def tailBranch40141 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53688516837) tailBranch38476 tailBranch40140

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch40153 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34014997076) (Tr.node (17179869184, 31079597417) (Tr.node
    (17179869184, 30145625808) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29831199343) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30571707111) (Tr.node (17179869184,
    29658662083) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033516005) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31994851574) (Tr.node (17179869184,
    30324076376) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29985362051) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30817733517) (Tr.node (17179869184, 29775502358) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30095290047) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53562760162)`. -/
def tailBranch40154 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53562760162) tailBranch38489 tailBranch40153

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch40166 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34009994814) (Tr.node (17179869184, 31079526630) (Tr.node
    (17179869184, 30145623252) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29830464136) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30569933848) (Tr.node (17179869184,
    29658114989) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033489529) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31975616067) (Tr.node (17179869184,
    30323299312) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29985083085) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30814313920) (Tr.node (17179869184, 29775382971) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30095236686) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53438647411)`. -/
def tailBranch40167 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53438647411) tailBranch38502 tailBranch40166

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch40179 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34005007551) (Tr.node (17179869184, 31079455926) (Tr.node
    (17179869184, 30145621328) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29829810840) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30567732354) (Tr.node (17179869184,
    29657623373) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033437389) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31951452875) (Tr.node (17179869184,
    30322301328) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29984804225) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30811625680) (Tr.node (17179869184, 29775231929) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30095183350) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53438612564)`. -/
def tailBranch40180 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53438612564) tailBranch38515 tailBranch40179

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch40192 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33992905298) (Tr.node (17179869184, 31079385306) (Tr.node
    (17179869184, 30145618780) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29829234566) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30565961404) (Tr.node (17179869184,
    29657184238) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033351004) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31932274605) (Tr.node (17179869184,
    30321055145) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29984462847) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30808212986) (Tr.node (17179869184, 29775080935) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30095088046) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53320795053)`. -/
def tailBranch40193 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53320795053) tailBranch38528 tailBranch40192

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch40205 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33970655140) (Tr.node (17179869184, 31079314770) (Tr.node
    (17179869184, 30145616862) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29828581748) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30564191756) (Tr.node (17179869184,
    29656794597) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033221815) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31908201944) (Tr.node (17179869184,
    30319533588) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29984184176) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30803991057) (Tr.node (17179869184, 29774894614) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094938737) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 52853490187)`. -/
def tailBranch40206 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 52853490187) tailBranch38541 tailBranch40205

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch40218 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33948471104) (Tr.node (17179869184, 31079244316) (Tr.node
    (17179869184, 30145614945) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29827929155) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30562423409) (Tr.node (17179869184,
    29656405069) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033092679) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31884169911) (Tr.node (17179869184,
    30318012972) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29983905610) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30799772950) (Tr.node (17179869184, 29774708353) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094789498) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 52391990500)`. -/
def tailBranch40219 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 52391990500) tailBranch38554 tailBranch40218

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch40231 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33936425413) (Tr.node (17179869184, 31078915306) (Tr.node
    (17179869184, 30145595935) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29827195361) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30561037183) (Tr.node (17179869184,
    29655966351) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30032963598) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31865072966) (Tr.node (17179869184,
    30316493296) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29983564670) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30794662946) (Tr.node (17179869184, 29774483107) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094694284) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 51936153529)`. -/
def tailBranch40232 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 51936153529) tailBranch38567 tailBranch40231

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch40244 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33924415307) (Tr.node (17179869184, 31078586684) (Tr.node
    (17179869184, 30145594015) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29826461821) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30559986162) (Tr.node (17179869184,
    29655475550) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30032877310) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31846008144) (Tr.node (17179869184,
    30315249707) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29983155113) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30788577417) (Tr.node (17179869184, 29774296952) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094545213) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 51815659838)`. -/
def tailBranch40245 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 51815659838) tailBranch38580 tailBranch40244

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch40257 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33902495230) (Tr.node (17179869184, 31077812014) (Tr.node
    (17179869184, 30145592097) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29825809849) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30558602232) (Tr.node (17179869184,
    29654984893) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30032748356) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31831283967) (Tr.node (17179869184,
    30313732086) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29982670712) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30782497383) (Tr.node (17179869184, 29774071862) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094450065) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 51375901540)`. -/
def tailBranch40258 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 51375901540) tailBranch38593 tailBranch40257

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch40270 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33880639530) (Tr.node (17179869184, 31077038254) (Tr.node
    (17179869184, 30145590180) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29825158102) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30557219315) (Tr.node (17179869184,
    29654494379) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30032619457) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31816584474) (Tr.node (17179869184,
    30312215402) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29982186494) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30776422834) (Tr.node (17179869184, 29773846843) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094354962) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50941347603)`. -/
def tailBranch40271 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50941347603) tailBranch38606 tailBranch40270

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch40283 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33846078427) (Tr.node (17179869184, 31076709962) (Tr.node
    (17179869184, 30145571251) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29824583013) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30555458918) (Tr.node (17179869184,
    29654056131) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30032439442) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31797630679) (Tr.node (17179869184,
    30310398190) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29981702458) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30769293482) (Tr.node (17179869184, 29773660841) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094259904) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50819982877)`. -/
def tailBranch40284 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50819982877) tailBranch38619 tailBranch40283

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch40296 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33811618233) (Tr.node (17179869184, 31076638665) (Tr.node
    (17179869184, 30145517762) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29824079742) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30553276197) (Tr.node (17179869184,
    29653667176) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30032199848) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31782973620) (Tr.node (17179869184,
    30308883198) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29981218606) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30763228957) (Tr.node (17179869184, 29773435978) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094206608) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50817983282)`. -/
def tailBranch40297 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50817983282) tailBranch38632 tailBranch40296

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch40309 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33777258359) (Tr.node (17179869184, 31076567450) (Tr.node
    (17179869184, 30145412220) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29823505075) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30551518082) (Tr.node (17179869184,
    29653229199) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30032019961) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31772050188) (Tr.node (17179869184,
    30307642637) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29980809714) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30758141499) (Tr.node (17179869184, 29773211185) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094183053) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50754478517)`. -/
def tailBranch40310 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50754478517) tailBranch38645 tailBranch40309

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch40322 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33742998224) (Tr.node (17179869184, 31076496319) (Tr.node
    (17179869184, 30145306734) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29822930606) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30549761251) (Tr.node (17179869184,
    29652791350) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30031840148) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31761144947) (Tr.node (17179869184,
    30306402839) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29980400977) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30753058615) (Tr.node (17179869184, 29772986464) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094159509) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50691691336)`. -/
def tailBranch40323 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50691691336) tailBranch38658 tailBranch40322

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch40335 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33721329082) (Tr.node (17179869184, 31076494916) (Tr.node
    (17179869184, 30145201303) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29822280116) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30548005703) (Tr.node (17179869184,
    29652402709) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30031600908) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31753405657) (Tr.node (17179869184,
    30305163805) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29979917731) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30747012248) (Tr.node (17179869184, 29772719280) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094153705) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50690294537)`. -/
def tailBranch40336 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50690294537) tailBranch38671 tailBranch40335

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch40348 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33687306763) (Tr.node (17179869184, 31076424139) (Tr.node
    (17179869184, 30145147859) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29821706017) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30546627289) (Tr.node (17179869184,
    29651965131) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30031361768) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31748282981) (Tr.node (17179869184,
    30303653067) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29979434668) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30741937654) (Tr.node (17179869184, 29772405991) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094130194) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50688913173)`. -/
def tailBranch40349 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50688913173) tailBranch38684 tailBranch40348

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch40361 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33665730679) (Tr.node (17179869184, 31076422765) (Tr.node
    (17179869184, 30145128881) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29821132116) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30544874592) (Tr.node (17179869184,
    29651475747) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30031182135) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31743168793) (Tr.node (17179869184,
    30301844097) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29978870988) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30737748243) (Tr.node (17179869184, 29772138961) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094124390) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50631215612)`. -/
def tailBranch40362 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50631215612) tailBranch38697 tailBranch40361

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch40374 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33644216506) (Tr.node (17179869184, 31076421392) (Tr.node
    (17179869184, 30145109913) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29820558412) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30543123171) (Tr.node (17179869184,
    29650986506) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30031002576) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31738063066) (Tr.node (17179869184,
    30300036239) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29978307520) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30733562585) (Tr.node (17179869184, 29771872016) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094118589) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50574141820)`. -/
def tailBranch40375 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50574141820) tailBranch38710 tailBranch40374

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch40387 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33632228599) (Tr.node (17179869184, 31076306525) (Tr.node
    (17179869184, 30145056600) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29819908897) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30541747255) (Tr.node (17179869184,
    29650442626) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30030763788) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31732965770) (Tr.node (17179869184,
    30298229489) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29977657351) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30728503263) (Tr.node (17179869184, 29771647586) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094118588) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50318197363)`. -/
def tailBranch40388 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50318197363) tailBranch38723 tailBranch40387

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch40400 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33620274894) (Tr.node (17179869184, 31076305129) (Tr.node
    (17179869184, 30144951642) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29819335562) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30540701143) (Tr.node (17179869184,
    29649953655) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30030457403) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31729921989) (Tr.node (17179869184,
    30296098890) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29976914352) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30722489317) (Tr.node (17179869184, 29771380824) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094118587) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 49729520818)`. -/
def tailBranch40401 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 49729520818) tailBranch38736 tailBranch40400

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch40413 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33608355197) (Tr.node (17179869184, 31076190764) (Tr.node
    (17179869184, 30144777795) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29818833608) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30539655792) (Tr.node (17179869184,
    29649516642) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30030075072) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31728401067) (Tr.node (17179869184,
    30294294165) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29976171634) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30717438214) (Tr.node (17179869184, 29771156522) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094112542) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 48682784597)`. -/
def tailBranch40414 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 48682784597) tailBranch38749 tailBranch40413

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch40426 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33596469314) (Tr.node (17179869184, 31076076530) (Tr.node
    (17179869184, 30144604040) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29818331828) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30538611201) (Tr.node (17179869184,
    29649079758) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30029692901) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31726882645) (Tr.node (17179869184,
    30292490545) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29975429194) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30712391619) (Tr.node (17179869184, 29770932291) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094106500) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 47646895579)`. -/
def tailBranch40427 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 47646895579) tailBranch38762 tailBranch40426

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch40439 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33591210641) (Tr.node (17179869184, 31076075088) (Tr.node
    (17179869184, 30144344304) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29817896596) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30537567368) (Tr.node (17179869184,
    29648643000) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30029310889) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31726358774) (Tr.node (17179869184,
    30290985061) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29974779903) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30708220907) (Tr.node (17179869184, 29770746796) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094106499) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 47068293000)`. -/
def tailBranch40440 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 47068293000) tailBranch38775 tailBranch40439

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch40452 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33589898982) (Tr.node (17179869184, 31076006797) (Tr.node
    (17179869184, 30144084705) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29817395183) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30536806652) (Tr.node (17179869184,
    29648255200) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30029004924) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31726311684) (Tr.node (17179869184,
    30289183838) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29974217455) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30704841319) (Tr.node (17179869184, 29770596344) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094100468) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 46495564660)`. -/
def tailBranch40453 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 46495564660) tailBranch38788 tailBranch40452

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch40465 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33584684609) (Tr.node (17179869184, 31075938584) (Tr.node
    (17179869184, 30143911144) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29816822957) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30535764553) (Tr.node (17179869184,
    29647818712) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30028699086) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31725790721) (Tr.node (17179869184,
    30287060783) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29973735560) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30700678768) (Tr.node (17179869184, 29770477252) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094100467) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45928592482)`. -/
def tailBranch40466 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45928592482) tailBranch38801 tailBranch40465

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch40478 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33579484863) (Tr.node (17179869184, 31075870450) (Tr.node
    (17179869184, 30143737674) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29816250927) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30534723209) (Tr.node (17179869184,
    29647382351) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30028393375) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31725270609) (Tr.node (17179869184,
    30284939026) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29973253847) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30696519919) (Tr.node (17179869184, 29770358198) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094100466) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45367261911)`. -/
def tailBranch40479 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45367261911) tailBranch38814 tailBranch40478

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch40491 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33578169645) (Tr.node (17179869184, 31075558401) (Tr.node
    (17179869184, 30143632850) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29815603515) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30533963769) (Tr.node (17179869184,
    29646946118) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30028012098) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31725223034) (Tr.node (17179869184,
    30282469874) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29972692096) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30692364764) (Tr.node (17179869184, 29770207909) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094094749) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45108774239)`. -/
def tailBranch40492 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45108774239) tailBranch38827 tailBranch40491

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch40504 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33573013236) (Tr.node (17179869184, 31074826490) (Tr.node
    (17179869184, 30143579427) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29815031852) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30532924150) (Tr.node (17179869184,
    29646510012) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30027546990) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31724705792) (Tr.node (17179869184,
    30280002230) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29972130556) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30688995197) (Tr.node (17179869184, 29770057668) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094089034) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45034626924)`. -/
def tailBranch40505 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45034626924) tailBranch38840 tailBranch40504

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch40517 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33571698165) (Tr.node (17179869184, 31073499982) (Tr.node
    (17179869184, 30143560218) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29814384910) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30531560952) (Tr.node (17179869184,
    29646022463) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30027165996) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31724658016) (Tr.node (17179869184,
    30277883946) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29971649327) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30685628619) (Tr.node (17179869184, 29769907474) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094083322) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45032967219)`. -/
def tailBranch40518 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45032967219) tailBranch38853 tailBranch40517

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch40530 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33570386742) (Tr.node (17179869184, 31072174994) (Tr.node
    (17179869184, 30143541018) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29813738189) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30530198738) (Tr.node (17179869184,
    29645535056) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30026785161) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31724610319) (Tr.node (17179869184,
    30275766953) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29971168279) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30682265024) (Tr.node (17179869184, 29769757328) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094077612) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45031323397)`. -/
def tailBranch40531 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45031323397) tailBranch38866 tailBranch40530

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch40543 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33569078946) (Tr.node (17179869184, 31070851523) (Tr.node
    (17179869184, 30143538884) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29813167063) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30528470277) (Tr.node (17179869184,
    29645099302) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30026320705) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31724532263) (Tr.node (17179869184,
    30273971907) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29970761240) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30678126765) (Tr.node (17179869184, 29769607228) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094077612) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44997704789)`. -/
def tailBranch40544 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44997704789) tailBranch38879 tailBranch40543

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch40556 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33564021128) (Tr.node (17179869184, 31070121223) (Tr.node
    (17179869184, 30143519718) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29812520811) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30526743062) (Tr.node (17179869184,
    29644712281) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30025764416) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31723930770) (Tr.node (17179869184,
    30272471924) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29970421984) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30673135217) (Tr.node (17179869184, 29769488353) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094071663) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44996256144)`. -/
def tailBranch40557 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44996256144) tailBranch38892 tailBranch40556

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch40569 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33558977224) (Tr.node (17179869184, 31069391757) (Tr.node
    (17179869184, 30143500563) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29811950051) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30524607275) (Tr.node (17179869184,
    29644371078) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30025108102) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31722317537) (Tr.node (17179869184,
    30271240218) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29970144297) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30667212179) (Tr.node (17179869184, 29769369514) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094071663) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44964004112)`. -/
def tailBranch40570 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44964004112) tailBranch38905 tailBranch40569

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch40582 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33553947157) (Tr.node (17179869184, 31068663123) (Tr.node
    (17179869184, 30143481417) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29811379486) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30522473026) (Tr.node (17179869184,
    29644029974) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30024452060) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31720706904) (Tr.node (17179869184,
    30270009261) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29969866714) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30661294371) (Tr.node (17179869184, 29769250713) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094071662) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44932049338)`. -/
def tailBranch40583 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44932049338) tailBranch38918 tailBranch40582

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 61919658134)`. -/
def tailBranch40584 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 61919658134) tailBranch40583 tailBranch39751

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch40595 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33542837956) (Tr.node (17179869184, 31068350151) (Tr.node
    (17179869184, 30143428348) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29810809116) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30519888217) (Tr.node (17179869184,
    29643643318) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30023896383) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31719098863) (Tr.node (17179869184,
    30268512353) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29969527887) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30656314456) (Tr.node (17179869184, 29769159449) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094065992) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44780367088)`. -/
def tailBranch40596 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44780367088) tailBranch38931 tailBranch40595

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 61356934621)`. -/
def tailBranch40597 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 61356934621) tailBranch40596 tailBranch39764

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch40608 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33537821986) (Tr.node (17179869184, 31067623746) (Tr.node
    (17179869184, 30143324489) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29810309409) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30517756728) (Tr.node (17179869184,
    29643256774) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30023240928) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31718497546) (Tr.node (17179869184,
    30267282737) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29969121769) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30651338930) (Tr.node (17179869184, 29769092083) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094065992) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44424736831)`. -/
def tailBranch40609 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44424736831) tailBranch38944 tailBranch40608

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 61356199286)`. -/
def tailBranch40610 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 61356199286) tailBranch40609 tailBranch39777

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch40621 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33536494485) (Tr.node (17179869184, 31066313905) (Tr.node
    (17179869184, 30143271454) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29809739453) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30515175975) (Tr.node (17179869184,
    29642821882) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30022685672) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31718416670) (Tr.node (17179869184,
    30266053867) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29968783172) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30647217520) (Tr.node (17179869184, 29769000884) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094060333) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44274327414)`. -/
def tailBranch40622 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44274327414) tailBranch38957 tailBranch40621

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 60840684598)`. -/
def tailBranch40623 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 60840684598) tailBranch40622 tailBranch39790

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch40634 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33535170587) (Tr.node (17179869184, 31065005551) (Tr.node
    (17179869184, 30143218446) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29809169693) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30512597074) (Tr.node (17179869184,
    29642387116) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30022130645) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31718335924) (Tr.node (17179869184,
    30264825743) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29968444701) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30643099737) (Tr.node (17179869184, 29768909714) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094054676) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44125254987)`. -/
def tailBranch40635 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44125254987) tailBranch38970 tailBranch40634

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 60335799840)`. -/
def tailBranch40636 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 60335799840) tailBranch40635 tailBranch39803

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch40647 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33533850271) (Tr.node (17179869184, 31064280489) (Tr.node
    (17179869184, 30143114813) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29808670450) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30509527437) (Tr.node (17179869184,
    29642000882) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30021476089) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31718255307) (Tr.node (17179869184,
    30263837800) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29968106357) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30639753085) (Tr.node (17179869184, 29768818573) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094054676) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 43783261201)`. -/
def tailBranch40648 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 43783261201) tailBranch38983 tailBranch40647

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 59841115476)`. -/
def tailBranch40649 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 59841115476) tailBranch40648 tailBranch39816

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch40660 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33533844459) (Tr.node (17179869184, 31063556248) (Tr.node
    (17179869184, 30143061838) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29808101103) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30506951898) (Tr.node (17179869184,
    29641566383) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30020921482) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31718214012) (Tr.node (17179869184,
    30262850455) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29967829266) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30637096546) (Tr.node (17179869184, 29768727460) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094048803) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 43174824277)`. -/
def tailBranch40661 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 43174824277) tailBranch38996 tailBranch40660

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 59356227488)`. -/
def tailBranch40662 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 59356227488) tailBranch40661 tailBranch39829

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch40673 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33532537852) (Tr.node (17179869184, 31063242811) (Tr.node
    (17179869184, 30142958345) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29807602178) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30504378204) (Tr.node (17179869184,
    29641080809) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30020458475) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31718134091) (Tr.node (17179869184,
    30262076688) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29967552279) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30635049519) (Tr.node (17179869184, 29768660172) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094025564) .nil .nil) .nil)))

end TernaryGoldbach.MinorArcs.G2TailNum
