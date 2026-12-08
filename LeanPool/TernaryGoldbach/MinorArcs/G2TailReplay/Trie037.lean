/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Trie033
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Trie034
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Trie035
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Trie036
public import LeanPool.TernaryGoldbach.MinorArcs.T2Kernel

/-! # Shared branches of the rounded tail weights -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.G2TailNum

open TernaryGoldbach.MinorArcs.T2K (Tr)

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 60335799840)`. -/
def tailBranch125472 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 60335799840) tailBranch125471 tailBranch124511

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125483 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30591746549) (Tr.node (17179869184, 29704825204) (Tr.node
    (17179869184, 29455753642) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29523921404) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29406986017) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30036171260) (Tr.node (17179869184, 29495308569) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557918522) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29434220331) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125484 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117803 tailBranch125483

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35298293179)`. -/
def tailBranch125485 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35298293179) tailBranch121644 tailBranch125484

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 43783261201)`. -/
def tailBranch125486 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 43783261201) tailBranch125485 tailBranch123565

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 59841115476)`. -/
def tailBranch125487 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 59841115476) tailBranch125486 tailBranch124526

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125498 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30591675722) (Tr.node (17179869184, 29704200121) (Tr.node
    (17179869184, 29455721687) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29523891120) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29406975378) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30036112659) (Tr.node (17179869184, 29495215186) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557897032) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29434158944) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125499 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117818 tailBranch125498

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35298216161)`. -/
def tailBranch125500 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35298216161) tailBranch121659 tailBranch125499

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 43174824277)`. -/
def tailBranch125501 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 43174824277) tailBranch125500 tailBranch123580

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 59356227488)`. -/
def tailBranch125502 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 59356227488) tailBranch125501 tailBranch124541

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125513 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30591486353) (Tr.node (17179869184, 29703510437) (Tr.node
    (17179869184, 29455693869) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29523853704) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29406964740) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30036015569) (Tr.node (17179869184, 29495130728) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557867009) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29434102347) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125514 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117833 tailBranch125513

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35298139460)`. -/
def tailBranch125515 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35298139460) tailBranch121674 tailBranch125514

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 42836764224)`. -/
def tailBranch125516 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 42836764224) tailBranch125515 tailBranch123595

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 59355307223)`. -/
def tailBranch125517 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 59355307223) tailBranch125516 tailBranch124556

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125528 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30591297133) (Tr.node (17179869184, 29702820961) (Tr.node
    (17179869184, 29455666054) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29523816295) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29406954103) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30035918522) (Tr.node (17179869184, 29495046283) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557836994) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29434045757) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125529 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117848 tailBranch125528

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35298063073)`. -/
def tailBranch125530 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35298063073) tailBranch121689 tailBranch125529

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 42501606009)`. -/
def tailBranch125531 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 42501606009) tailBranch125530 tailBranch123610

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 59354404487)`. -/
def tailBranch125532 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 59354404487) tailBranch125531 tailBranch124571

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125543 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30591108062) (Tr.node (17179869184, 29702063790) (Tr.node
    (17179869184, 29455642087) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29523786026) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29406941688) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30035859967) (Tr.node (17179869184, 29494952947) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557815515) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29433993760) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125544 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117863 tailBranch125543

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35297986997)`. -/
def tailBranch125545 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35297986997) tailBranch121704 tailBranch125544

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 42169300240)`. -/
def tailBranch125546 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 42169300240) tailBranch125545 tailBranch123625

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 58929135870)`. -/
def tailBranch125547 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 58929135870) tailBranch125546 tailBranch124586

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125558 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30591037246) (Tr.node (17179869184, 29701235799) (Tr.node
    (17179869184, 29455621681) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29523748632) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29406931053) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30035830212) (Tr.node (17179869184, 29494859625) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557785515) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29433937184) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125559 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117878 tailBranch125558

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35295096646)`. -/
def tailBranch125560 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35295096646) tailBranch121719 tailBranch125559

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 42020150900)`. -/
def tailBranch125561 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 42020150900) tailBranch125560 tailBranch123640

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 58511670788)`. -/
def tailBranch125562 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 58511670788) tailBranch125561 tailBranch124601

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125573 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30590848587) (Tr.node (17179869184, 29700479064) (Tr.node
    (17179869184, 29455597721) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29523703366) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29406918642) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30035800470) (Tr.node (17179869184, 29494756972) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557764044) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29433885198) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125574 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117893 tailBranch125573

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35295025506)`. -/
def tailBranch125575 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35295025506) tailBranch121734 tailBranch125574

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41980504147)`. -/
def tailBranch125576 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41980504147) tailBranch125575 tailBranch123655

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 58509024506)`. -/
def tailBranch125577 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 58509024506) tailBranch125576 tailBranch124616

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125588 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30590660077) (Tr.node (17179869184, 29699722556) (Tr.node
    (17179869184, 29455573764) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29523658108) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29406906231) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30035770741) (Tr.node (17179869184, 29494654336) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557742578) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29433833219) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125589 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117908 tailBranch125588

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35294954652)`. -/
def tailBranch125590 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35294954652) tailBranch121749 tailBranch125589

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41941186417)`. -/
def tailBranch125591 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41941186417) tailBranch125590 tailBranch123670

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 58506425063)`. -/
def tailBranch125592 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 58506425063) tailBranch125591 tailBranch124631

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125603 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30590297733) (Tr.node (17179869184, 29698966276) (Tr.node
    (17179869184, 29455553365) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29523620733) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29406891908) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30035760114) (Tr.node (17179869184, 29494561055) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557712603) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29433776664) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125604 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117923 tailBranch125603

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35290090666)`. -/
def tailBranch125605 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35290090666) tailBranch121764 tailBranch125604

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41902192292)`. -/
def tailBranch125606 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41902192292) tailBranch125605 tailBranch123685

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 58248709796)`. -/
def tailBranch125607 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 58248709796) tailBranch125606 tailBranch124646

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125618 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30589935674) (Tr.node (17179869184, 29698277925) (Tr.node
    (17179869184, 29455529415) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29523575493) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29406879500) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30035758970) (Tr.node (17179869184, 29494458452) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557672707) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29433720116) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125619 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117938 tailBranch125618

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35285246096)`. -/
def tailBranch125620 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35285246096) tailBranch121779 tailBranch125619

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41901868767)`. -/
def tailBranch125621 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41901868767) tailBranch125620 tailBranch123700

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 57152162210)`. -/
def tailBranch125622 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 57152162210) tailBranch125621 tailBranch124661

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125633 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30589573898) (Tr.node (17179869184, 29697654270) (Tr.node
    (17179869184, 29455501631) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29523521643) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29406865179) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30035757827) (Tr.node (17179869184, 29494365199) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557632821) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29433668154) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125634 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117953 tailBranch125633

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35285167704)`. -/
def tailBranch125635 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35285167704) tailBranch121794 tailBranch125634

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41876718170)`. -/
def tailBranch125636 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41876718170) tailBranch125635 tailBranch123715

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 56893903635)`. -/
def tailBranch125637 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 56893903635) tailBranch125636 tailBranch124676

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125648 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30589212406) (Tr.node (17179869184, 29697030802) (Tr.node
    (17179869184, 29455473851) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29523467802) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29406850860) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30035756685) (Tr.node (17179869184, 29494271960) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557592943) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29433616199) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125649 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117968 tailBranch125648

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35285089622)`. -/
def tailBranch125650 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35285089622) tailBranch121809 tailBranch125649

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41851769587)`. -/
def tailBranch125651 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41851769587) tailBranch125650 tailBranch123730

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 56639913992)`. -/
def tailBranch125652 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 56639913992) tailBranch125651 tailBranch124691

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 46233147546)`. -/
def tailBranch125653 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 46233147546) tailBranch125652 tailBranch125172

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125663 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30589024178) (Tr.node (17179869184, 29696407521) (Tr.node
    (17179869184, 29455441954) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29523413972) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29406838456) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30035755437) (Tr.node (17179869184, 29494169408) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557541744) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29433568634) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125664 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117983 tailBranch125663

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35280368197)`. -/
def tailBranch125665 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35280368197) tailBranch121824 tailBranch125664

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41827019801)`. -/
def tailBranch125666 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41827019801) tailBranch125665 tailBranch123745

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 56639893876)`. -/
def tailBranch125667 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 56639893876) tailBranch125666 tailBranch124706

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 46225086814)`. -/
def tailBranch125668 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 46225086814) tailBranch125667 tailBranch125187

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125678 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30588836097) (Tr.node (17179869184, 29695720058) (Tr.node
    (17179869184, 29455414181) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29523350791) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29406824140) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30035754298) (Tr.node (17179869184, 29494057103) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557490558) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29433525265) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125679 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117998 tailBranch125678

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35263953968)`. -/
def tailBranch125680 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35263953968) tailBranch121839 tailBranch125679

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41802465666)`. -/
def tailBranch125681 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41802465666) tailBranch125680 tailBranch123760

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 56401969326)`. -/
def tailBranch125682 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 56401969326) tailBranch125681 tailBranch124721

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 45338791172)`. -/
def tailBranch125683 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 45338791172) tailBranch125682 tailBranch125202

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125693 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30588764942) (Tr.node (17179869184, 29694965308) (Tr.node
    (17179869184, 29455382293) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29523287622) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29406811738) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30035753159) (Tr.node (17179869184, 29493944816) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557450703) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29433485898) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35259237548)`. -/
def tailBranch125694 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35259237548) tailBranch118013 tailBranch125693

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125695 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch125694 tailBranch121854

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125696 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch123775 tailBranch125695

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125697 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch124736 tailBranch125696

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125698 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch125217 tailBranch125697

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125708 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30588693842) (Tr.node (17179869184, 29694210785) (Tr.node
    (17179869184, 29455350410) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29523224464) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29406799338) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30035752020) (Tr.node (17179869184, 29493832545) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557410857) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29433446535) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35254539516)`. -/
def tailBranch125709 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35254539516) tailBranch118028 tailBranch125708

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125710 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch125709 tailBranch121869

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125711 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch123790 tailBranch125710

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125712 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch124751 tailBranch125711

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125713 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch125232 tailBranch125712

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125723 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30588683808) (Tr.node (17179869184, 29693523901) (Tr.node
    (17179869184, 29455318531) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29523151220) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29406785027) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30035741479) (Tr.node (17179869184, 29493730053) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557380918) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29433410978) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35254441362)`. -/
def tailBranch125724 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35254441362) tailBranch118043 tailBranch125723

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125725 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch125724 tailBranch121884

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125726 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch123805 tailBranch125725

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125727 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch124766 tailBranch125726

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125728 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch125247 tailBranch125727

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125738 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30588612888) (Tr.node (17179869184, 29692837224) (Tr.node
    (17179869184, 29455290771) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29523067146) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29406768670) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30035712054) (Tr.node (17179869184, 29493636891) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557341093) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29433375426) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35252110978)`. -/
def tailBranch125739 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35252110978) tailBranch118058 tailBranch125738

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125740 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch125739 tailBranch121899

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125741 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch123820 tailBranch125740

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125742 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch124781 tailBranch125741

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125743 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch125262 tailBranch125742

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125753 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30588602844) (Tr.node (17179869184, 29692214934) (Tr.node
    (17179869184, 29455258901) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29522993927) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29406752315) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30035654288) (Tr.node (17179869184, 29493552610) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557289979) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29433339877) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35252017954)`. -/
def tailBranch125754 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35252017954) tailBranch118073 tailBranch125753

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125755 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch125754 tailBranch121914

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125756 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch123835 tailBranch125755

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125757 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch124796 tailBranch125756

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125758 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch125277 tailBranch125757

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125768 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30588592807) (Tr.node (17179869184, 29691592831) (Tr.node
    (17179869184, 29455227035) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29522920721) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29406735961) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30035596548) (Tr.node (17179869184, 29493468342) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557238876) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29433304333) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35251925288)`. -/
def tailBranch125769 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35251925288) tailBranch118088 tailBranch125768

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125770 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch125769 tailBranch121929

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125771 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch123850 tailBranch125770

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125772 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch124811 tailBranch125771

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125773 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch125292 tailBranch125772

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125783 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30588522190) (Tr.node (17179869184, 29691031874) (Tr.node
    (17179869184, 29455199285) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29522857614) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29406719610) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30035567140) (Tr.node (17179869184, 29493392506) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557175090) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29433264995) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35251832976)`. -/
def tailBranch125784 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35251832976) tailBranch118103 tailBranch125783

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125785 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch125784 tailBranch121944

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125786 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch123865 tailBranch125785

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125787 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch124826 tailBranch125786

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125788 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch125307 tailBranch125787

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125798 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30588336395) (Tr.node (17179869184, 29690410163) (Tr.node
    (17179869184, 29455175366) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29522794518) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29406701077) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30035556585) (Tr.node (17179869184, 29493324655) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557124008) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29433229459) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35247420600)`. -/
def tailBranch125799 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35247420600) tailBranch118118 tailBranch125798

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125800 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch125799 tailBranch121959

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125801 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch123880 tailBranch125800

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125802 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch124841 tailBranch125801

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125803 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch125322 tailBranch125802

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125813 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30588150745) (Tr.node (17179869184, 29689849525) (Tr.node
    (17179869184, 29455147624) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29522721357) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29406680227) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30035555426) (Tr.node (17179869184, 29493264343) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557084217) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29433197530) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35247324813)`. -/
def tailBranch125814 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35247324813) tailBranch118133 tailBranch125813

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125815 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch125814 tailBranch121974

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125816 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch123895 tailBranch125815

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125817 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch124856 tailBranch125816

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125818 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch125337 tailBranch125817

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125828 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30587965238) (Tr.node (17179869184, 29689289055) (Tr.node
    (17179869184, 29455119886) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29522648210) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29406659379) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30035554267) (Tr.node (17179869184, 29493204040) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557044434) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29433165605) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35247229388)`. -/
def tailBranch125829 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35247229388) tailBranch118148 tailBranch125828

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125830 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch125829 tailBranch121989

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125831 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch123910 tailBranch125830

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125832 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch124871 tailBranch125831

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125833 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch125352 tailBranch125832

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125843 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30587894636) (Tr.node (17179869184, 29688667941) (Tr.node
    (17179869184, 29455095975) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29522585145) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29406640852) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30035553109) (Tr.node (17179869184, 29493136224) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557004661) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29433130082) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35242922819)`. -/
def tailBranch125844 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35242922819) tailBranch118163 tailBranch125843

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125845 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch125844 tailBranch122004

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125846 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch123925 tailBranch125845

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125847 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch124886 tailBranch125846

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125848 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch125367 tailBranch125847

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125858 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30587709527) (Tr.node (17179869184, 29687983105) (Tr.node
    (17179869184, 29455072067) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29522512027) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29406620009) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30035551918) (Tr.node (17179869184, 29493060455) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29556953634) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29433090771) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35242823985)`. -/
def tailBranch125859 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35242823985) tailBranch118178 tailBranch125858

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125860 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch125859 tailBranch122019

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125861 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch123940 tailBranch125860

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125862 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch124901 tailBranch125861

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125863 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch125382 tailBranch125862

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125873 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30587638966) (Tr.node (17179869184, 29687298475) (Tr.node
    (17179869184, 29455044341) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29522448984) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29406596714) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30035550763) (Tr.node (17179869184, 29492992658) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29556889960) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29433047479) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35238576729)`. -/
def tailBranch125874 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35238576729) tailBranch118193 tailBranch125873

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125875 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch125874 tailBranch122034

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125876 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch123955 tailBranch125875

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125877 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch124916 tailBranch125876

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125878 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch125397 tailBranch125877

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125888 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30587568460) (Tr.node (17179869184, 29686614049) (Tr.node
    (17179869184, 29455016619) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29522385953) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29406573422) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30035549608) (Tr.node (17179869184, 29492924872) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29556826301) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29433004193) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35234345292)`. -/
def tailBranch125889 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35234345292) tailBranch118208 tailBranch125888

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125890 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch125889 tailBranch122049

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125891 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch123970 tailBranch125890

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125892 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch124931 tailBranch125891

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125893 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch125412 tailBranch125892

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 86922939503)`. -/
def tailBranch125894 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 86922939503) tailBranch125653 tailBranch125893

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125903 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30587383999) (Tr.node (17179869184, 29685862914) (Tr.node
    (17179869184, 29454992720) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29522312880) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29406547544) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30035539128) (Tr.node (17179869184, 29492857096) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29556762656) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29432964894) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35234239300)`. -/
def tailBranch125904 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35234239300) tailBranch118223 tailBranch125903

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125905 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch125904 tailBranch122064

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125906 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch123985 tailBranch125905

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125907 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch124946 tailBranch125906

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125908 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch125427 tailBranch125907

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 74016607389)`. -/
def tailBranch125909 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 74016607389) tailBranch125668 tailBranch125908

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125918 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30587032118) (Tr.node (17179869184, 29685178879) (Tr.node
    (17179869184, 29454965006) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29522239820) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29406521668) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30035537972) (Tr.node (17179869184, 29492781378) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29556684985) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29432921619) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35234133699)`. -/
def tailBranch125919 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35234133699) tailBranch118238 tailBranch125918

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125920 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch125919 tailBranch122079

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125921 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch124000 tailBranch125920

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125922 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch124961 tailBranch125921

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125923 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch125442 tailBranch125922

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 73946059550)`. -/
def tailBranch125924 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 73946059550) tailBranch125683 tailBranch125923

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125933 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30586847832) (Tr.node (17179869184, 29684558767) (Tr.node
    (17179869184, 29454933196) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29522166774) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29406498383) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30035527506) (Tr.node (17179869184, 29492713623) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29556621366) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29432874175) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35232217635)`. -/
def tailBranch125934 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35232217635) tailBranch118253 tailBranch125933

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125935 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch125934 tailBranch122094

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125936 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch124015 tailBranch125935

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125937 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch124976 tailBranch125936

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 67016459577)`. -/
def tailBranch125938 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 67016459577) tailBranch125457 tailBranch125937

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125939 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch125938 tailBranch125698

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125948 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30586663690) (Tr.node (17179869184, 29683938840) (Tr.node
    (17179869184, 29454901389) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29522093741) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29406475100) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30035517045) (Tr.node (17179869184, 29492645878) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29556557762) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29432826738) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35230308601)`. -/
def tailBranch125949 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35230308601) tailBranch118268 tailBranch125948

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125950 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch125949 tailBranch122109

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125951 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch124030 tailBranch125950

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125952 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch124991 tailBranch125951

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 60507100976)`. -/
def tailBranch125953 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 60507100976) tailBranch125472 tailBranch125952

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125954 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch125953 tailBranch125713

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125963 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30586593120) (Tr.node (17179869184, 29683379631) (Tr.node
    (17179869184, 29454865207) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29522030761) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29406454271) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30035487982) (Tr.node (17179869184, 29492578143) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29556506798) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29432774943) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35220889824)`. -/
def tailBranch125964 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35220889824) tailBranch118283 tailBranch125963

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125965 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch125964 tailBranch122124

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125966 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch124045 tailBranch125965

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125967 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch125006 tailBranch125966

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 60500995781)`. -/
def tailBranch125968 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 60500995781) tailBranch125487 tailBranch125967

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125969 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch125968 tailBranch125728

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125978 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30586582628) (Tr.node (17179869184, 29682877976) (Tr.node
    (17179869184, 29454829029) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29521957757) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29406435757) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30035458931) (Tr.node (17179869184, 29492517922) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29556467070) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29432718600) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35218977712)`. -/
def tailBranch125979 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35218977712) tailBranch118298 tailBranch125978

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125980 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch125979 tailBranch122139

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125981 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch124060 tailBranch125980

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125982 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch125021 tailBranch125981

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 60495220763)`. -/
def tailBranch125983 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 60495220763) tailBranch125502 tailBranch125982

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125984 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch125983 tailBranch125743

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125993 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30586512233) (Tr.node (17179869184, 29682430720) (Tr.node
    (17179869184, 29454792857) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29521894799) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29406414932) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30035402028) (Tr.node (17179869184, 29492457710) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29556416132) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29432666817) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35217072541)`. -/
def tailBranch125994 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35217072541) tailBranch118313 tailBranch125993

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125995 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch125994 tailBranch122154

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125996 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch124075 tailBranch125995

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125997 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch125036 tailBranch125996

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 56655513447)`. -/
def tailBranch125998 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 56655513447) tailBranch125517 tailBranch125997

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125999 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch125998 tailBranch125758

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126008 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30586441893) (Tr.node (17179869184, 29681983598) (Tr.node
    (17179869184, 29454756689) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29521831852) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29406394109) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30035345151) (Tr.node (17179869184, 29492397507) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29556365206) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29432615040) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35215174261)`. -/
def tailBranch126009 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35215174261) tailBranch118328 tailBranch126008

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126010 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch126009 tailBranch122169

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126011 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch124090 tailBranch126010

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126012 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch125051 tailBranch126011

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 53003185156)`. -/
def tailBranch126013 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 53003185156) tailBranch125532 tailBranch126012

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126014 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch126013 tailBranch125773

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(68719476736, 98112967458)`. -/
def tailBranch126015 : Tr (ℕ × ℕ) :=
  Tr.node (68719476736, 98112967458) tailBranch125894 tailBranch126014

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126023 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30586431373) (Tr.node (17179869184, 29681482426) (Tr.node
    (17179869184, 29454715868) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29521778201) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29406375601) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30035288297) (Tr.node (17179869184, 29492329818) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29556301690) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29432563269) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35206001234)`. -/
def tailBranch126024 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35206001234) tailBranch118343 tailBranch126023

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126025 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch126024 tailBranch122184

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126026 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch124105 tailBranch126025

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126027 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch125066 tailBranch126026

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 52990200922)`. -/
def tailBranch126028 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 52990200922) tailBranch125547 tailBranch126027

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126029 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch126028 tailBranch125788

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(68719476736, 95165047638)`. -/
def tailBranch126030 : Tr (ℕ × ℕ) :=
  Tr.node (68719476736, 95165047638) tailBranch125909 tailBranch126029

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126038 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30586361207) (Tr.node (17179869184, 29680981403) (Tr.node
    (17179869184, 29454670114) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29521715280) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29406354783) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30035194422) (Tr.node (17179869184, 29492262140) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29556238188) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29432511504) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35204100250)`. -/
def tailBranch126039 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35204100250) tailBranch118358 tailBranch126038

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126040 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch126039 tailBranch122199

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126041 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch124120 tailBranch126040

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126042 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch125081 tailBranch126041

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 50669042356)`. -/
def tailBranch126043 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 50669042356) tailBranch125562 tailBranch126042

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126044 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch126043 tailBranch125803

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 110572313052)`. -/
def tailBranch126045 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 110572313052) tailBranch125924 tailBranch126044

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126053 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30586350678) (Tr.node (17179869184, 29680423318) (Tr.node
    (17179869184, 29454619146) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29521661647) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29406333967) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30035054333) (Tr.node (17179869184, 29492201963) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29556174701) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29432455197) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35202206068)`. -/
def tailBranch126054 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35202206068) tailBranch118373 tailBranch126053

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126055 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch126054 tailBranch122214

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126056 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch124135 tailBranch126055

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126057 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch125096 tailBranch126056

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 50667487166)`. -/
def tailBranch126058 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 50667487166) tailBranch125577 tailBranch126057

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 110219816452)`. -/
def tailBranch126059 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 110219816452) tailBranch126058 tailBranch125818

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126060 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch126059 tailBranch125939

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126068 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30586340158) (Tr.node (17179869184, 29679865399) (Tr.node
    (17179869184, 29454568186) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29521608024) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29406313153) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30034914304) (Tr.node (17179869184, 29492141796) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29556111228) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29432398897) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35200318638)`. -/
def tailBranch126069 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35200318638) tailBranch118388 tailBranch126068

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126070 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch126069 tailBranch122229

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126071 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch124150 tailBranch126070

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126072 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch125111 tailBranch126071

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 50665995471)`. -/
def tailBranch126073 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 50665995471) tailBranch125592 tailBranch126072

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 109908892417)`. -/
def tailBranch126074 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 109908892417) tailBranch126073 tailBranch125833

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126075 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch126074 tailBranch125954

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126076 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch126015 tailBranch126075

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126083 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30586329645) (Tr.node (17179869184, 29679247413) (Tr.node
    (17179869184, 29454522449) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29521545141) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29406289895) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30034718944) (Tr.node (17179869184, 29492081638) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29556060349) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29432337866) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35191380678)`. -/
def tailBranch126084 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35191380678) tailBranch118403 tailBranch126083

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126085 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch126084 tailBranch122244

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126086 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch124165 tailBranch126085

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126087 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch125126 tailBranch126086

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 50664562289)`. -/
def tailBranch126088 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 50664562289) tailBranch125607 tailBranch126087

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 109630761389)`. -/
def tailBranch126089 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 109630761389) tailBranch126088 tailBranch125848

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126090 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch126089 tailBranch125969

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(274877906944, 444918075802)`. -/
def tailBranch126091 : Tr (ℕ × ℕ) :=
  Tr.node (274877906944, 444918075802) tailBranch126030 tailBranch126090

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126098 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30586259890) (Tr.node (17179869184, 29678566329) (Tr.node
    (17179869184, 29454476718) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29521491536) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29406264058) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30034579014) (Tr.node (17179869184, 29492021489) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29555996908) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29432281578) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35170275862)`. -/
def tailBranch126099 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35170275862) tailBranch118418 tailBranch126098

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126100 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch126099 tailBranch122259

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126101 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch124180 tailBranch126100

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126102 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch125141 tailBranch126101

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 49133022635)`. -/
def tailBranch126103 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 49133022635) tailBranch125622 tailBranch126102

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 86923850639)`. -/
def tailBranch126104 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 86923850639) tailBranch126103 tailBranch125863

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126105 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch126104 tailBranch125984

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(137438953472, 152299416690)`. -/
def tailBranch126106 : Tr (ℕ × ℕ) :=
  Tr.node (137438953472, 152299416690) tailBranch126045 tailBranch126105

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(549755813888, 1483286220167)`. -/
def tailBranch126107 : Tr (ℕ × ℕ) :=
  Tr.node (549755813888, 1483286220167) tailBranch126106 tailBranch126076

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126113 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30586249368) (Tr.node (17179869184, 29677948693) (Tr.node
    (17179869184, 29454435925) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29521428679) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29406235507) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30034439143) (Tr.node (17179869184, 29491953869) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29555946050) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29432225298) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35131996631)`. -/
def tailBranch126114 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35131996631) tailBranch118433 tailBranch126113

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126115 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch126114 tailBranch122274

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126116 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch124195 tailBranch126115

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126117 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch125156 tailBranch126116

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 47657187841)`. -/
def tailBranch126118 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 47657187841) tailBranch125637 tailBranch126117

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 86923376067)`. -/
def tailBranch126119 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 86923376067) tailBranch126118 tailBranch125878

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(68719476736, 188312024189)`. -/
def tailBranch126120 : Tr (ℕ × ℕ) :=
  Tr.node (68719476736, 188312024189) tailBranch126119 tailBranch125999

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126121 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch126120 tailBranch126060

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126122 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch126091 tailBranch126121

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126123 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch126107 tailBranch126122

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126128 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30586238854) (Tr.node (17179869184, 29677331241) (Tr.node
    (17179869184, 29454395138) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29521365832) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29406206958) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30034299333) (Tr.node (17179869184, 29491886258) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29555895203) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29432169023) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35093851950)`. -/
def tailBranch126129 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35093851950) tailBranch118448 tailBranch126128

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126143 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30586235425) (Tr.node (17179869184, 29676713973) (Tr.node
    (17179869184, 29454349427) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29521312254) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29406181129) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30034205615) (Tr.node (17179869184, 29491826136) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29555855539) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29432112756) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35033795181)`. -/
def tailBranch126144 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35033795181) tailBranch118463 tailBranch126143

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126158 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30586187279) (Tr.node (17179869184, 29676156946) (Tr.node
    (17179869184, 29454298513) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29521249433) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29406157881) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30034148773) (Tr.node (17179869184, 29491758548) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29555804718) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29432056495) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34947079704)`. -/
def tailBranch126159 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34947079704) tailBranch118478 tailBranch126158

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126173 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30586042853) (Tr.node (17179869184, 29675657035) (Tr.node
    (17179869184, 29454242116) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29521195873) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29406132057) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30034055152) (Tr.node (17179869184, 29491698442) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29555753908) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29431995510) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34887356024)`. -/
def tailBranch126174 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34887356024) tailBranch118493 tailBranch126173

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126188 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30585898538) (Tr.node (17179869184, 29675157272) (Tr.node
    (17179869184, 29454185727) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29521142323) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29406106236) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30033961572) (Tr.node (17179869184, 29491638346) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29555703110) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29431934532) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34827839359)`. -/
def tailBranch126189 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34827839359) tailBranch118508 tailBranch126188

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126203 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30585850394) (Tr.node (17179869184, 29674711473) (Tr.node
    (17179869184, 29454134832) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29521088783) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29406082996) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30033904775) (Tr.node (17179869184, 29491585290) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29555663476) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29431878290) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34768528279)`. -/
def tailBranch126204 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34768528279) tailBranch118523 tailBranch126203

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126218 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30585802288) (Tr.node (17179869184, 29674265806) (Tr.node
    (17179869184, 29454078459) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29521043756) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29406059758) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30033875606) (Tr.node (17179869184, 29491538833) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29555633616) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29431817327) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34683304980)`. -/
def tailBranch126219 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34683304980) tailBranch118538 tailBranch126218

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126233 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30585798773) (Tr.node (17179869184, 29673870962) (Tr.node
    (17179869184, 29454027577) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29520990238) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29406038963) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30033864932) (Tr.node (17179869184, 29491492383) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29555612147) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29431751454) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34624319530)`. -/
def tailBranch126234 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34624319530) tailBranch118553 tailBranch126233

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126248 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30585795261) (Tr.node (17179869184, 29673476236) (Tr.node
    (17179869184, 29453976701) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29520936729) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29406018171) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30033854263) (Tr.node (17179869184, 29491445940) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29555590683) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29431685589) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34565535739)`. -/
def tailBranch126249 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34565535739) tailBranch118568 tailBranch126248

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126263 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30585785189) (Tr.node (17179869184, 29673030998) (Tr.node
    (17179869184, 29453925832) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29520891724) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29405999687) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30033852972) (Tr.node (17179869184, 29491405653) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29555576222) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29431614627) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34481375321)`. -/
def tailBranch126264 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34481375321) tailBranch118583 tailBranch126263

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126278 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30585717726) (Tr.node (17179869184, 29672585892) (Tr.node
    (17179869184, 29453869492) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29520838237) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29405983373) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30033842318) (Tr.node (17179869184, 29491371083) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29555554770) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29431538379) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34397500677)`. -/
def tailBranch126279 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34397500677) tailBranch118598 tailBranch126278

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126293 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30585707646) (Tr.node (17179869184, 29672191488) (Tr.node
    (17179869184, 29453807402) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29520784759) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29405964892) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30033841027) (Tr.node (17179869184, 29491341789) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29555524955) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29431462139) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34339156900)`. -/
def tailBranch126294 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34339156900) tailBranch118613 tailBranch126293

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126308 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30585697573) (Tr.node (17179869184, 29671797201) (Tr.node
    (17179869184, 29453745320) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29520731292) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29405946413) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30033839736) (Tr.node (17179869184, 29491312501) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29555495147) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29431385909) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34281009897)`. -/
def tailBranch126309 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34281009897) tailBranch118628 tailBranch126308

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126323 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30585694145) (Tr.node (17179869184, 29671352522) (Tr.node
    (17179869184, 29453677212) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29520686316) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29405927936) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30033838759) (Tr.node (17179869184, 29491277948) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29555473705) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29431304206) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34223058347)`. -/
def tailBranch126324 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34223058347) tailBranch118643 tailBranch126323

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126338 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30585684112) (Tr.node (17179869184, 29670958454) (Tr.node
    (17179869184, 29453602802) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29520641349) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29405907159) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30033837471) (Tr.node (17179869184, 29491248668) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29555452268) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29431216843) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34185628575)`. -/
def tailBranch126339 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34185628575) tailBranch118658 tailBranch126338

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126353 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30585674086) (Tr.node (17179869184, 29670611914) (Tr.node
    (17179869184, 29453534712) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29520604134) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29405883946) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30033836497) (Tr.node (17179869184, 29491224223) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29555422485) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29431123632) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34164160668)`. -/
def tailBranch126354 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34164160668) tailBranch118673 tailBranch126353

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126368 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30585664067) (Tr.node (17179869184, 29670265476) (Tr.node
    (17179869184, 29453466631) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29520566927) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29405860736) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30033835523) (Tr.node (17179869184, 29491199781) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29555392708) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29431030431) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34142764203)`. -/
def tailBranch126369 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34142764203) tailBranch118688 tailBranch126368

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126383 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30585654057) (Tr.node (17179869184, 29669963461) (Tr.node
    (17179869184, 29453404586) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29520536734) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29405839965) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30033834549) (Tr.node (17179869184, 29491179736) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29555353224) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29430943097) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34132789985)`. -/
def tailBranch126384 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34132789985) tailBranch118703 tailBranch126383

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126398 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30585587496) (Tr.node (17179869184, 29669702798) (Tr.node
    (17179869184, 29453342551) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29520499541) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29405821497) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30033833576) (Tr.node (17179869184, 29491155303) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29555302671) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29430861439) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34129898425)`. -/
def tailBranch126399 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34129898425) tailBranch118718 tailBranch126398

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126413 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30585577477) (Tr.node (17179869184, 29669442212) (Tr.node
    (17179869184, 29453274499) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29520469358) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29405800730) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30033823950) (Tr.node (17179869184, 29491126049) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29555263202) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29430774127) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34129834759)`. -/
def tailBranch126414 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34129834759) tailBranch118733 tailBranch126413

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126428 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30585567465) (Tr.node (17179869184, 29669181704) (Tr.node
    (17179869184, 29453206456) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29520439181) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29405779965) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30033814328) (Tr.node (17179869184, 29491096800) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29555223743) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29430686825) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34129771302)`. -/
def tailBranch126429 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34129771302) tailBranch118748 tailBranch126428

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126443 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30585501177) (Tr.node (17179869184, 29668880084) (Tr.node
    (17179869184, 29453144443) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29520409009) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29405756769) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30033813352) (Tr.node (17179869184, 29491062300) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29555184292) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29430593683) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34128379716)`. -/
def tailBranch126444 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34128379716) tailBranch118763 tailBranch126443

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126458 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30585329257) (Tr.node (17179869184, 29668619718) (Tr.node
    (17179869184, 29453088179) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29520371848) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29405733575) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30033803744) (Tr.node (17179869184, 29491027806) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29555133793) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29430506400) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34126992671)`. -/
def tailBranch126459 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34126992671) tailBranch118778 tailBranch126458

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126473 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30585157466) (Tr.node (17179869184, 29668318290) (Tr.node
    (17179869184, 29453031923) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29520334694) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29405712816) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30033776601) (Tr.node (17179869184, 29490987631) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29555070889) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29430413281) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34126934406)`. -/
def tailBranch126474 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34126934406) tailBranch118793 tailBranch126473

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126488 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30584985804) (Tr.node (17179869184, 29668016951) (Tr.node
    (17179869184, 29452975675) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29520297546) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29405692060) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30033749470) (Tr.node (17179869184, 29490947462) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29555008000) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29430320172) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34126876329)`. -/
def tailBranch126489 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34126876329) tailBranch118808 tailBranch126488

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126503 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30584659877) (Tr.node (17179869184, 29667715701) (Tr.node
    (17179869184, 29452924891) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29520252691) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29405671306) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30033695949) (Tr.node (17179869184, 29490907300) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554957530) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29430232920) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34125524077)`. -/
def tailBranch126504 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34125524077) tailBranch118823 tailBranch126503

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126518 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30584488376) (Tr.node (17179869184, 29667455607) (Tr.node
    (17179869184, 29452868659) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29520199405) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29405648122) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30033642450) (Tr.node (17179869184, 29490861030) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554918110) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29430139833) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34125468526)`. -/
def tailBranch126519 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34125468526) tailBranch118838 tailBranch126518

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126533 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30584422023) (Tr.node (17179869184, 29667154548) (Tr.node
    (17179869184, 29452812433) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29520154565) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29405627372) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30033615334) (Tr.node (17179869184, 29490820879) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554867666) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29430040727) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34122827026)`. -/
def tailBranch126534 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34122827026) tailBranch118853 tailBranch126533

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126548 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30584355719) (Tr.node (17179869184, 29666853578) (Tr.node
    (17179869184, 29452756216) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29520109733) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29405606624) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30033588230) (Tr.node (17179869184, 29490780734) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554817233) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29429941632) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34120193979)`. -/
def tailBranch126549 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34120193979) tailBranch118868 tailBranch126548

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126563 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30584184795) (Tr.node (17179869184, 29666508699) (Tr.node
    (17179869184, 29452705457) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29520056479) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29405588174) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30033578606) (Tr.node (17179869184, 29490746271) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554754429) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29429842548) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34111213540)`. -/
def tailBranch126564 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34111213540) tailBranch118883 tailBranch126563

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126578 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30584118531) (Tr.node (17179869184, 29666116954) (Tr.node
    (17179869184, 29452649255) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29519994084) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29405567431) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30033577606) (Tr.node (17179869184, 29490717055) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554691640) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29429737260) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34108583058)`. -/
def tailBranch126579 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34108583058) tailBranch118898 tailBranch126578

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126593 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30583947958) (Tr.node (17179869184, 29665675386) (Tr.node
    (17179869184, 29452587334) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29519921826) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29405546690) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30033576396) (Tr.node (17179869184, 29490692651) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554641236) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29429625579) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34105960913)`. -/
def tailBranch126594 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34105960913) tailBranch118913 tailBranch126593

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126608 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30583777513) (Tr.node (17179869184, 29665233949) (Tr.node
    (17179869184, 29452525421) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29519849581) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29405525951) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30033575186) (Tr.node (17179869184, 29490668251) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554590843) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29429513912) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34103347053)`. -/
def tailBranch126609 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34103347053) tailBranch118928 tailBranch126608

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126623 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30583607195) (Tr.node (17179869184, 29664842522) (Tr.node
    (17179869184, 29452469241) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29519787217) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29405502786) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30033574190) (Tr.node (17179869184, 29490639050) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554551467) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29429395668) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34094556443)`. -/
def tailBranch126624 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34094556443) tailBranch118943 tailBranch126623

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126638 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30583540949) (Tr.node (17179869184, 29664401360) (Tr.node
    (17179869184, 29452418512) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29519715001) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29405482051) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30033573195) (Tr.node (17179869184, 29490609853) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554521746) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29429270660) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34076027069)`. -/
def tailBranch126639 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34076027069) tailBranch118958 tailBranch126638

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126653 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30583370980) (Tr.node (17179869184, 29664010149) (Tr.node
    (17179869184, 29452372956) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29519642798) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29405463611) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30033572201) (Tr.node (17179869184, 29490585463) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554500322) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29429138702) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34067266596)`. -/
def tailBranch126654 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34067266596) tailBranch118973 tailBranch126653

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126668 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30583201137) (Tr.node (17179869184, 29663619053) (Tr.node
    (17179869184, 29452327405) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29519570608) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29405445173) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30033571207) (Tr.node (17179869184, 29490561076) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554478902) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29429006760) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34058533458)`. -/
def tailBranch126669 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34058533458) tailBranch118988 tailBranch126668

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126683 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30582880091) (Tr.node (17179869184, 29663228073) (Tr.node
    (17179869184, 29452286747) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29519508284) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29405426737) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30033570007) (Tr.node (17179869184, 29490531895) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554464418) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29428881795) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34055892693)`. -/
def tailBranch126684 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34055892693) tailBranch119003 tailBranch126683

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126698 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30582360442) (Tr.node (17179869184, 29662787477) (Tr.node
    (17179869184, 29452241210) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29519455098) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29405406011) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30033559857) (Tr.node (17179869184, 29490497490) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554449937) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29428756844) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34047237914)`. -/
def tailBranch126699 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34047237914) tailBranch119018 tailBranch126698

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126713 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30581594997) (Tr.node (17179869184, 29662396712) (Tr.node
    (17179869184, 29452200562) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29519410323) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29405382863) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30033558656) (Tr.node (17179869184, 29490468316) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554435459) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29428638677) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34044600244)`. -/
def tailBranch126714 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34044600244) tailBranch119033 tailBranch126713

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126728 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30580830120) (Tr.node (17179869184, 29662006063) (Tr.node
    (17179869184, 29452159919) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29519365555) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29405359718) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30033557456) (Tr.node (17179869184, 29490439148) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554420985) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29428520525) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34041970703)`. -/
def tailBranch126729 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34041970703) tailBranch119048 tailBranch126728

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126743 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30579772920) (Tr.node (17179869184, 29661565886) (Tr.node
    (17179869184, 29452114402) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29519320796) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29405334017) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30033556473) (Tr.node (17179869184, 29490404760) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554399596) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29428408964) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34039349240)`. -/
def tailBranch126744 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34039349240) tailBranch119063 tailBranch126743

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126758 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30578716502) (Tr.node (17179869184, 29661073257) (Tr.node
    (17179869184, 29452073769) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29519283717) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29405305628) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30033555276) (Tr.node (17179869184, 29490364727) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554385127) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29428290840) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34039245923)`. -/
def tailBranch126759 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34039245923) tailBranch119078 tailBranch126758

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126773 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30577321613) (Tr.node (17179869184, 29660633323) (Tr.node
    (17179869184, 29452028264) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29519238976) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29405279932) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30033554079) (Tr.node (17179869184, 29490324700) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554363749) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29428165967) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34038308297)`. -/
def tailBranch126774 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34038308297) tailBranch119093 tailBranch126773

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126788 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30575927756) (Tr.node (17179869184, 29660193519) (Tr.node
    (17179869184, 29451982766) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29519194243) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29405254239) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30033552883) (Tr.node (17179869184, 29490284679) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554342377) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29428041108) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34037373526)`. -/
def tailBranch126789 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34037373526) tailBranch119108 tailBranch126788

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126803 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30574873213) (Tr.node (17179869184, 29659701356) (Tr.node
    (17179869184, 29451937273) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29519157181) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29405225859) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30033551907) (Tr.node (17179869184, 29490238589) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554321009) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29427923024) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34032342995)`. -/
def tailBranch126804 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34032342995) tailBranch119123 tailBranch126803

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126818 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30573481681) (Tr.node (17179869184, 29659209338) (Tr.node
    (17179869184, 29451896660) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29519120125) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29405200171) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30033542493) (Tr.node (17179869184, 29490198579) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554306549) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29427798196) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34020014428)`. -/
def tailBranch126819 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34020014428) tailBranch119138 tailBranch126818

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126833 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30571707111) (Tr.node (17179869184, 29658662083) (Tr.node
    (17179869184, 29451860650) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29519090015) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29405171797) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30033516005) (Tr.node (17179869184, 29490158576) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554297649) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29427673382) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34014997076)`. -/
def tailBranch126834 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34014997076) tailBranch119153 tailBranch126833

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126848 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30569933848) (Tr.node (17179869184, 29658114989) (Tr.node
    (17179869184, 29451824644) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29519059910) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29405143427) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30033489529) (Tr.node (17179869184, 29490118579) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554288752) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29427548582) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34009994814)`. -/
def tailBranch126849 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34009994814) tailBranch119168 tailBranch126848

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126863 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30567732354) (Tr.node (17179869184, 29657623373) (Tr.node
    (17179869184, 29451784049) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29519036026) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29405115059) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30033437389) (Tr.node (17179869184, 29490072520) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554284068) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29427423798) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34005007551)`. -/
def tailBranch126864 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34005007551) tailBranch119183 tailBranch126863

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126878 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30565961404) (Tr.node (17179869184, 29657184238) (Tr.node
    (17179869184, 29451743460) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29519012146) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29405086694) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30033351004) (Tr.node (17179869184, 29490019974) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554275176) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29427299028) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33992905298)`. -/
def tailBranch126879 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33992905298) tailBranch119198 tailBranch126878

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126893 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30564191756) (Tr.node (17179869184, 29656794597) (Tr.node
    (17179869184, 29451707467) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29518982060) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29405055513) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30033221815) (Tr.node (17179869184, 29489960516) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554260739) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29427181023) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33970655140)`. -/
def tailBranch126894 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33970655140) tailBranch119213 tailBranch126893

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126908 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30562423409) (Tr.node (17179869184, 29656405069) (Tr.node
    (17179869184, 29451671480) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29518951979) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29405024334) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30033092679) (Tr.node (17179869184, 29489901067) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554246305) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29427063032) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33948471104)`. -/
def tailBranch126909 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33948471104) tailBranch119228 tailBranch126908

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126923 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30561037183) (Tr.node (17179869184, 29655966351) (Tr.node
    (17179869184, 29451639811) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29518928110) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29404995978) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30032963598) (Tr.node (17179869184, 29489834284) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554224996) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29426938307) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33936425413)`. -/
def tailBranch126924 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33936425413) tailBranch119243 tailBranch126923

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126938 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30559986162) (Tr.node (17179869184, 29655475550) (Tr.node
    (17179869184, 29451608146) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29518898042) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29404964807) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30032877310) (Tr.node (17179869184, 29489759742) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554195482) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29426820343) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33924415307)`. -/
def tailBranch126939 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33924415307) tailBranch119258 tailBranch126938

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126953 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30558602232) (Tr.node (17179869184, 29654984893) (Tr.node
    (17179869184, 29451580523) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29518861063) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29404933638) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30032748356) (Tr.node (17179869184, 29489692978) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554174181) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29426695649) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33902495230)`. -/
def tailBranch126954 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33902495230) tailBranch119273 tailBranch126953

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126968 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30557219315) (Tr.node (17179869184, 29654494379) (Tr.node
    (17179869184, 29451552903) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29518824090) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29404902473) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30032619457) (Tr.node (17179869184, 29489626225) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554152885) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29426570969) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33880639530)`. -/
def tailBranch126969 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33880639530) tailBranch119288 tailBranch126968

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126983 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30555458918) (Tr.node (17179869184, 29654056131) (Tr.node
    (17179869184, 29451521252) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29518779497) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29404874128) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30032439442) (Tr.node (17179869184, 29489566817) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554131594) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29426453045) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33846078427)`. -/
def tailBranch126984 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33846078427) tailBranch119303 tailBranch126983

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch126998 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30553276197) (Tr.node (17179869184, 29653667176) (Tr.node
    (17179869184, 29451493639) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29518726575) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29404845786) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30032199848) (Tr.node (17179869184, 29489514323) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554102113) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29426341687) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33811618233)`. -/
def tailBranch126999 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33811618233) tailBranch119318 tailBranch126998

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch127013 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30551518082) (Tr.node (17179869184, 29653229199) (Tr.node
    (17179869184, 29451469786) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29518673661) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29404817446) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30032019961) (Tr.node (17179869184, 29489468315) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554080829) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29426236705) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33777258359)`. -/
def tailBranch127014 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33777258359) tailBranch119333 tailBranch127013

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch127028 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30549761251) (Tr.node (17179869184, 29652791350) (Tr.node
    (17179869184, 29451445937) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29518620758) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29404789110) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30031840148) (Tr.node (17179869184, 29489422314) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554059551) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29426131736) .nil .nil) .nil)))

end TernaryGoldbach.MinorArcs.G2TailNum
