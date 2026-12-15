/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Trie004
public import LeanPool.TernaryGoldbach.MinorArcs.T2Kernel

/-! # Shared branches of the rounded tail weights -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.G2TailNum

open TernaryGoldbach.MinorArcs.T2K (Tr)

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 42836764224)`. -/
def tailBranch40674 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 42836764224) tailBranch39009 tailBranch40673

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 59355307223)`. -/
def tailBranch40675 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 59355307223) tailBranch40674 tailBranch39842

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch40686 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33531234753) (Tr.node (17179869184, 31062929728) (Tr.node
    (17179869184, 30142854906) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29807103424) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30501806354) (Tr.node (17179869184,
    29640595376) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30019995659) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31718054298) (Tr.node (17179869184,
    30261303390) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29967275395) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30633004288) (Tr.node (17179869184, 29768592904) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094002335) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 42501606009)`. -/
def tailBranch40687 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 42501606009) tailBranch39022 tailBranch40686

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 59354404487)`. -/
def tailBranch40688 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 59354404487) tailBranch40687 tailBranch39855

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch40699 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33531228088) (Tr.node (17179869184, 31062857087) (Tr.node
    (17179869184, 30142801971) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29806670357) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30498746603) (Tr.node (17179869184,
    29640161227) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30019533035) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31718013822) (Tr.node (17179869184,
    30260318109) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29967053534) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30631487499) (Tr.node (17179869184, 29768501893) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30093996460) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 42169300240)`. -/
def tailBranch40700 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 42169300240) tailBranch39035 tailBranch40699

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 58929135870)`. -/
def tailBranch40701 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 58929135870) tailBranch40700 tailBranch39868

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch40712 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33530282143) (Tr.node (17179869184, 31062545076) (Tr.node
    (17179869184, 30142698671) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29806237437) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30496178095) (Tr.node (17179869184,
    29639676091) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30018979462) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31717973411) (Tr.node (17179869184,
    30259545625) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29966880573) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30630419601) (Tr.node (17179869184, 29768383575) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30093990588) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 42020150900)`. -/
def tailBranch40713 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 42020150900) tailBranch39048 tailBranch40712

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 58511670788)`. -/
def tailBranch40714 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 58511670788) tailBranch40713 tailBranch39881

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch40725 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33529338717) (Tr.node (17179869184, 31062472424) (Tr.node
    (17179869184, 30142595424) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29805865488) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30494057263) (Tr.node (17179869184,
    29639191095) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30018326868) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31717894856) (Tr.node (17179869184,
    30258959871) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29966750402) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30629352638) (Tr.node (17179869184, 29768292613) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30093990587) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41980504147)`. -/
def tailBranch40726 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41980504147) tailBranch39061 tailBranch40725

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 58509024506)`. -/
def tailBranch40727 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 58509024506) tailBranch40726 tailBranch39894

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch40738 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33528397797) (Tr.node (17179869184, 31062399853) (Tr.node
    (17179869184, 30142492232) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29805493666) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30491937945) (Tr.node (17179869184,
    29638706241) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30017674544) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31717816426) (Tr.node (17179869184,
    30258374470) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29966620279) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30628286606) (Tr.node (17179869184, 29768201679) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30093990586) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41941186417)`. -/
def tailBranch40739 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41941186417) tailBranch39074 tailBranch40738

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 58506425063)`. -/
def tailBranch40740 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 58506425063) tailBranch40739 tailBranch39907

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch40751 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33528392490) (Tr.node (17179869184, 31062089617) (Tr.node
    (17179869184, 30142322222) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29805061231) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30489375601) (Tr.node (17179869184,
    29638272552) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30017022489) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31717776812) (Tr.node (17179869184,
    30257603624) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29966447545) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30627589108) (Tr.node (17179869184, 29768083490) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30093990585) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41902192292)`. -/
def tailBranch40752 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41902192292) tailBranch39087 tailBranch40751

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 58248709796)`. -/
def tailBranch40753 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 58248709796) tailBranch40752 tailBranch39920

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch40764 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33528387197) (Tr.node (17179869184, 31062017036) (Tr.node
    (17179869184, 30142219107) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29804563656) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30486328936) (Tr.node (17179869184,
    29637838988) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30016469710) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31717319015) (Tr.node (17179869184,
    30257018825) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29966274876) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30626525290) (Tr.node (17179869184, 29767934497) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30093985039) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41901868767)`. -/
def tailBranch40765 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41901868767) tailBranch39100 tailBranch40764

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 57152162210)`. -/
def tailBranch40766 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 57152162210) tailBranch40765 tailBranch39933

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch40777 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33527464277) (Tr.node (17179869184, 31061944535) (Tr.node
    (17179869184, 30142166206) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29803996421) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30482756833) (Tr.node (17179869184,
    29637453683) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30016007943) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31715990344) (Tr.node (17179869184,
    30256249027) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29966144869) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30625828721) (Tr.node (17179869184, 29767785551) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30093962577) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41876718170)`. -/
def tailBranch40778 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41876718170) tailBranch39113 tailBranch40777

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 56893903635)`. -/
def tailBranch40779 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 56893903635) tailBranch40778 tailBranch39946

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch40790 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33526543783) (Tr.node (17179869184, 31061872116) (Tr.node
    (17179869184, 30142113333) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29803429379) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30479187272) (Tr.node (17179869184,
    29637068490) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30015546366) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31714663761) (Tr.node (17179869184,
    30255479693) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29966014911) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30625132759) (Tr.node (17179869184, 29767636652) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30093940125) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41851769587)`. -/
def tailBranch40791 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41851769587) tailBranch39126 tailBranch40790

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 56639913992)`. -/
def tailBranch40792 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 56639913992) tailBranch40791 tailBranch39959

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch40803 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33526539287) (Tr.node (17179869184, 31061564339) (Tr.node
    (17179869184, 30142060487) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29802932266) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30475052154) (Tr.node (17179869184,
    29636635332) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30015167488) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31713339258) (Tr.node (17179869184,
    30254895742) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29965921520) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30624725672) (Tr.node (17179869184, 29767453453) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30093889449) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41827019801)`. -/
def tailBranch40804 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41827019801) tailBranch39139 tailBranch40803

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 56639893876)`. -/
def tailBranch40805 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 56639893876) tailBranch40804 tailBranch39972

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch40816 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33525355174) (Tr.node (17179869184, 31061491910) (Tr.node
    (17179869184, 30141957679) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29802500438) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30471487280) (Tr.node (17179869184,
    29636250348) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30014788766) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31712881308) (Tr.node (17179869184,
    30254127453) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29965858650) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30624318938) (Tr.node (17179869184, 29767232428) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30093799257) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41802465666)`. -/
def tailBranch40817 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41802465666) tailBranch39152 tailBranch40816

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 56401969326)`. -/
def tailBranch40818 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 56401969326) tailBranch40817 tailBranch39985

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41802317817)`. -/
def tailBranch40829 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41802317817) (Tr.node (17179869184, 33525350338) (Tr.node (17179869184,
    31061185174) (Tr.node (17179869184, 30141904866) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29802068757) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30468449644) (Tr.node (17179869184, 29635817455) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30014327829) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31712424074) (Tr.node (17179869184, 30253149844) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29965820264) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30623625355) (Tr.node (17179869184, 29766970055) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30093709107) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch40830 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch40829 tailBranch39165

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch40831 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch39998 tailBranch40830

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41802171118)`. -/
def tailBranch40842 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41802171118) (Tr.node (17179869184, 33525345514) (Tr.node (17179869184,
    31060878780) (Tr.node (17179869184, 30141852081) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29801637222) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30465414163) (Tr.node (17179869184, 29635384687) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30013867082) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31711967553) (Tr.node (17179869184, 30252172824) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29965781892) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30622932374) (Tr.node (17179869184, 29766707765) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30093618997) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch40843 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch40842 tailBranch39178

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch40844 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch40011 tailBranch40843

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41778980782)`. -/
def tailBranch40855 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41778980782) (Tr.node (17179869184, 33524462047) (Tr.node (17179869184,
    31060806251) (Tr.node (17179869184, 30141832736) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29801140852) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30462862419) (Tr.node (17179869184, 29635000010) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30013488763) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31711925444) (Tr.node (17179869184, 30251196389) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29965761972) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30621877805) (Tr.node (17179869184, 29766486922) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30093478211) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch40856 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch40855 tailBranch39191

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch40857 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch40024 tailBranch40856

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41778865018)`. -/
def tailBranch40868 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41778865018) (Tr.node (17179869184, 33524457603) (Tr.node (17179869184,
    31060500888) (Tr.node (17179869184, 30141813401) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29800575160) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30459831599) (Tr.node (17179869184, 29634567507) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30013184696) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31711855860) (Tr.node (17179869184, 30250220541) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29965754501) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30621185744) (Tr.node (17179869184, 29766224809) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30093337490) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch40869 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch40868 tailBranch39204

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch40870 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch40037 tailBranch40869

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41749513580)`. -/
def tailBranch40881 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41749513580) (Tr.node (17179869184, 33524453171) (Tr.node (17179869184,
    31059803242) (Tr.node (17179869184, 30141811044) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29800079104) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30456281281) (Tr.node (17179869184, 29634084405) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30012946727) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31711321027) (Tr.node (17179869184, 30249011350) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29965747033) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30620779695) (Tr.node (17179869184, 29766004091) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30093247463) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch40882 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch40881 tailBranch39217

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch40883 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch40050 tailBranch40882

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41720383665)`. -/
def tailBranch40894 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41720383665) (Tr.node (17179869184, 33524448750) (Tr.node (17179869184,
    31059106370) (Tr.node (17179869184, 30141808687) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29799583217) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30452733477) (Tr.node (17179869184, 29633601444) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30012708856) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31710787025) (Tr.node (17179869184, 30247802883) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29965739567) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30620373998) (Tr.node (17179869184, 29765783442) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30093157478) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch40895 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch40894 tailBranch39230

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch40896 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch40063 tailBranch40895

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41720213760)`. -/
def tailBranch40907 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41720213760) (Tr.node (17179869184, 33523588741) (Tr.node (17179869184,
    31057860139) (Tr.node (17179869184, 30141806333) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29799152308) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30449188182) (Tr.node (17179869184, 29633169287) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30012405220) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31709357193) (Tr.node (17179869184, 30246336724) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29965738556) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30620177882) (Tr.node (17179869184, 29765521601) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30093017002) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch40908 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch40907 tailBranch39243

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch40909 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch40076 tailBranch40908

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41699975431)`. -/
def tailBranch40920 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41699975431) (Tr.node (17179869184, 33523584673) (Tr.node (17179869184,
    31057164290) (Tr.node (17179869184, 30141803979) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29798721544) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30446164872) (Tr.node (17179869184, 29632785085) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30012027869) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31706603859) (Tr.node (17179869184, 30244588341) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29965738038) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30619773097) (Tr.node (17179869184, 29765301078) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30092814897) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch40921 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch40920 tailBranch39256

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch40922 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch40089 tailBranch40921

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41679886464)`. -/
def tailBranch40933 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41679886464) (Tr.node (17179869184, 33522482480) (Tr.node (17179869184,
    31056858892) (Tr.node (17179869184, 30141802242) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29798351119) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30442624968) (Tr.node (17179869184, 29632445993) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30011650671) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31702103325) (Tr.node (17179869184, 30243123774) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29965737520) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30619577172) (Tr.node (17179869184, 29765039413) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30092540059) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch40934 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch40933 tailBranch39269

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch40935 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch40102 tailBranch40934

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41659944670)`. -/
def tailBranch40946 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41659944670) (Tr.node (17179869184, 33521383094) (Tr.node (17179869184,
    31056553832) (Tr.node (17179869184, 30141800506) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29797980818) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30439087563) (Tr.node (17179869184, 29632107000) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30011273629) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31697609731) (Tr.node (17179869184, 30241660084) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29965737002) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30619381415) (Tr.node (17179869184, 29764777831) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30092265347) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch40947 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch40946 tailBranch39282

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch40948 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch40115 tailBranch40947

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41659854772)`. -/
def tailBranch40959 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41659854772) (Tr.node (17179869184, 33517279116) (Tr.node (17179869184,
    31055861322) (Tr.node (17179869184, 30141783162) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29797550535) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30434994455) (Tr.node (17179869184, 29631768104) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30010815074) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31694864391) (Tr.node (17179869184, 30240454494) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29965731040) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30619185827) (Tr.node (17179869184, 29764557489) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30092063458) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch40960 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch40959 tailBranch39295

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch40961 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch40128 tailBranch40960

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41634890113)`. -/
def tailBranch40972 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41634890113) (Tr.node (17179869184, 33508290021) (Tr.node (17179869184,
    31055556593) (Tr.node (17179869184, 30141781424) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29797055813) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30430305992) (Tr.node (17179869184, 29631384386) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30010438308) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31692123272) (Tr.node (17179869184, 30239249625) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29965713711) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30618783069) (Tr.node (17179869184, 29764296082) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30091789033) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch40973 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch40972 tailBranch39308

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch40974 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch40141 tailBranch40973

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41542236021)`. -/
def tailBranch40985 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41542236021) (Tr.node (17179869184, 33492563925) (Tr.node (17179869184,
    31055482342) (Tr.node (17179869184, 30141779099) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29796492207) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30426218245) (Tr.node (17179869184, 29631045673) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30010135247) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31687656353) (Tr.node (17179869184, 30238045474) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29965679107) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30618099667) (Tr.node (17179869184, 29764034757) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30091514733) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch40986 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch40985 tailBranch39321

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch40987 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch40154 tailBranch40986

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41450241394)`. -/
def tailBranch40998 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41450241394) (Tr.node (17179869184, 33476877491) (Tr.node (17179869184,
    31055408174) (Tr.node (17179869184, 30141776775) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29795928791) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30422133375) (Tr.node (17179869184, 29630707058) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30009832310) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31683196280) (Tr.node (17179869184, 30236842042) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29965644516) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30617416852) (Tr.node (17179869184, 29763773513) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30091240558) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch40999 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch40998 tailBranch39334

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch41000 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch40167 tailBranch40999

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch41001 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch40584 tailBranch41000

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41425154676)`. -/
def tailBranch41011 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41425154676) (Tr.node (17179869184, 33467927060) (Tr.node (17179869184,
    31055334086) (Tr.node (17179869184, 30141757743) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29795292103) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30418051379) (Tr.node (17179869184, 29630410595) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30009456070) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31676605189) (Tr.node (17179869184, 30235383356) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29965627196) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30617014712) (Tr.node (17179869184, 29763512351) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30090882975) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch41012 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch41011 tailBranch39347

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch41013 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch40180 tailBranch41012

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch41014 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch40597 tailBranch41013

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41424914378)`. -/
def tailBranch41024 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41424914378) (Tr.node (17179869184, 33452338459) (Tr.node (17179869184,
    31055031708) (Tr.node (17179869184, 30141755418) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29794729044) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30413972253) (Tr.node (17179869184, 29630153461) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30009153353) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31667476680) (Tr.node (17179869184, 30234181213) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29965592639) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30616333340) (Tr.node (17179869184, 29763206730) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30090431013) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch41025 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch41024 tailBranch39360

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch41026 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch40193 tailBranch41025

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch41027 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch40610 tailBranch41026

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41409190848)`. -/
def tailBranch41037 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41409190848) (Tr.node (17179869184, 33443418484) (Tr.node (17179869184,
    31054957617) (Tr.node (17179869184, 30141753093) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29794235046) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30410449608) (Tr.node (17179869184, 29629932838) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30008777451) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31660902133) (Tr.node (17179869184, 30233210559) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29965534968) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30615931680) (Tr.node (17179869184, 29762853189) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30089873735) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch41038 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch41037 tailBranch39373

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch41039 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch40206 tailBranch41038

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 67016459577)`. -/
def tailBranch41040 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 67016459577) tailBranch40623 tailBranch41039

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41393576131)`. -/
def tailBranch41050 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41393576131) (Tr.node (17179869184, 33434520781) (Tr.node (17179869184,
    31054883608) (Tr.node (17179869184, 30141750769) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29793741214) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30406929435) (Tr.node (17179869184, 29629712279) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30008401704) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31654337600) (Tr.node (17179869184, 30232240483) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29965477318) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30615530365) (Tr.node (17179869184, 29762499759) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30089316710) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch41051 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch41050 tailBranch39386

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch41052 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch40219 tailBranch41051

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 60507100976)`. -/
def tailBranch41053 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 60507100976) tailBranch40636 tailBranch41052

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41324686109)`. -/
def tailBranch41063 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41324686109) (Tr.node (17179869184, 33430401233) (Tr.node (17179869184,
    31054582889) (Tr.node (17179869184, 30141749064) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29793247549) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30403411732) (Tr.node (17179869184, 29629455388) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30008099300) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31647783051) (Tr.node (17179869184, 30231270984) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29965442784) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30615334664) (Tr.node (17179869184, 29762194394) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30088865276) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch41064 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch41063 tailBranch39399

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch41065 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch40232 tailBranch41064

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 60500995781)`. -/
def tailBranch41066 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 60500995781) tailBranch40649 tailBranch41065

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41166203321)`. -/
def tailBranch41076 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41166203321) (Tr.node (17179869184, 33429232313) (Tr.node (17179869184,
    31053903738) (Tr.node (17179869184, 30141731983) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29792818300) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30400407609) (Tr.node (17179869184, 29629198572) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30007797020) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31638722455) (Tr.node (17179869184, 30230302062) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29965425464) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30615139130) (Tr.node (17179869184, 29761841199) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30088308810) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch41077 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch41076 tailBranch39412

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch41078 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch40245 tailBranch41077

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 60495220763)`. -/
def tailBranch41079 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 60495220763) tailBranch40662 tailBranch41078

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41008795001)`. -/
def tailBranch41089 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41008795001) (Tr.node (17179869184, 33425142671) (Tr.node (17179869184,
    31053603345) (Tr.node (17179869184, 30141683581) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29792324990) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30397875926) (Tr.node (17179869184, 29628941829) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30007421796) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31626760449) (Tr.node (17179869184, 30229333715) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29965390963) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30614739254) (Tr.node (17179869184, 29761536010) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30087636448) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch41090 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch41089 tailBranch39425

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch41091 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch40258 tailBranch41090

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 56655513447)`. -/
def tailBranch41092 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 56655513447) tailBranch40675 tailBranch41091

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40852446677)`. -/
def tailBranch41102 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40852446677) (Tr.node (17179869184, 33421063140) (Tr.node (17179869184,
    31053303281) (Tr.node (17179869184, 30141635204) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29791831847) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30395346015) (Tr.node (17179869184, 29628685161) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30007046724) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31614816553) (Tr.node (17179869184, 30228365942) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29965356474) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30614339719) (Tr.node (17179869184, 29761230915) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30086964391) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch41103 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch41102 tailBranch39438

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch41104 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch40271 tailBranch41103

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 53003185156)`. -/
def tailBranch41105 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 53003185156) tailBranch40688 tailBranch41104

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40783983280)`. -/
def tailBranch41115 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40783983280) (Tr.node (17179869184, 33416993669) (Tr.node (17179869184,
    31052627338) (Tr.node (17179869184, 30141539662) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29791402990) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30393246985) (Tr.node (17179869184, 29628464878) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30006744757) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31599589773) (Tr.node (17179869184, 30227603508) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29965321999) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30613664552) (Tr.node (17179869184, 29760970269) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30086292641) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch41116 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch41115 tailBranch39451

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch41117 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch40284 tailBranch41116

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 52990200922)`. -/
def tailBranch41118 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 52990200922) tailBranch40701 tailBranch41117

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40715974792)`. -/
def tailBranch41128 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40715974792) (Tr.node (17179869184, 33415821275) (Tr.node (17179869184,
    31051952131) (Tr.node (17179869184, 30141381134) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29791033894) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30390720925) (Tr.node (17179869184, 29628278184) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30006370022) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31587677259) (Tr.node (17179869184, 30226637012) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29965264534) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30613265493) (Tr.node (17179869184, 29760709703) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30085737036) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch41129 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch41128 tailBranch39464

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch41130 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch40297 tailBranch41129

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 50669042356)`. -/
def tailBranch41131 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 50669042356) tailBranch40714 tailBranch41130

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40699045548)`. -/
def tailBranch41141 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40699045548) (Tr.node (17179869184, 33411780977) (Tr.node (17179869184,
    31051652392) (Tr.node (17179869184, 30141143846) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29790605347) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30388196630) (Tr.node (17179869184, 29628091543) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30006068273) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31572501634) (Tr.node (17179869184, 30225875367) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29965178264) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30612866774) (Tr.node (17179869184, 29760404921) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30085065952) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch41142 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch41141 tailBranch39477

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch41143 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch40310 tailBranch41142

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 50667487166)`. -/
def tailBranch41144 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 50667487166) tailBranch40727 tailBranch41143

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40682227316)`. -/
def tailBranch41154 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40682227316) (Tr.node (17179869184, 33407750569) (Tr.node (17179869184,
    31051352979) (Tr.node (17179869184, 30140906680) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29790176944) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30385674096) (Tr.node (17179869184, 29627904955) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30005766647) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31557348848) (Tr.node (17179869184, 30225114173) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29965092025) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30612468394) (Tr.node (17179869184, 29760100234) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30084395172) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch41155 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch41154 tailBranch39490

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch41156 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch40323 tailBranch41155

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 50665995471)`. -/
def tailBranch41157 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 50665995471) tailBranch40740 tailBranch41156

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40665518650)`. -/
def tailBranch41167 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40665518650) (Tr.node (17179869184, 33406576970) (Tr.node (17179869184,
    31050680944) (Tr.node (17179869184, 30140575131) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29789684743) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30383580070) (Tr.node (17179869184, 29627718421) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30005465144) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31538561302) (Tr.node (17179869184, 30224533056) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29964971203) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30612273025) (Tr.node (17179869184, 29759795641) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30083598254) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch41168 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch41167 tailBranch39503

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch41169 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch40336 tailBranch41168

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 50664562289)`. -/
def tailBranch41170 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 50664562289) tailBranch40753 tailBranch41169

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40665510789)`. -/
def tailBranch41180 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40665510789) (Tr.node (17179869184, 33406550215) (Tr.node (17179869184,
    31049488970) (Tr.node (17179869184, 30140338164) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29789192708) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30381874177) (Tr.node (17179869184, 29627498495) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30005228577) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31519801944) (Tr.node (17179869184, 30223952283) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29964810011) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30611875523) (Tr.node (17179869184, 29759443460) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30082928029) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch41181 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch41180 tailBranch39516

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch41182 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch40349 tailBranch41181

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 49133022635)`. -/
def tailBranch41183 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 49133022635) tailBranch40766 tailBranch41182

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40649224561)`. -/
def tailBranch41193 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40649224561) (Tr.node (17179869184, 33405387139) (Tr.node (17179869184,
    31047630696) (Tr.node (17179869184, 30140179861) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29788632541) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30380516212) (Tr.node (17179869184, 29627278632) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30004927347) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31504706915) (Tr.node (17179869184, 30223526973) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29964602678) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30611478358) (Tr.node (17179869184, 29759040269) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30082373435) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch41194 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch41193 tailBranch39529

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch41195 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch40362 tailBranch41194

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 47657187841)`. -/
def tailBranch41196 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 47657187841) tailBranch40779 tailBranch41195

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40633042400)`. -/
def tailBranch41206 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40633042400) (Tr.node (17179869184, 33404226882) (Tr.node (17179869184,
    31045774432) (Tr.node (17179869184, 30140021639) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29788072563) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30379159191) (Tr.node (17179869184, 29627058832) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30004626239) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31489634466) (Tr.node (17179869184, 30223101914) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29964395422) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30611081529) (Tr.node (17179869184, 29758637204) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30081819093) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch41207 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch41206 tailBranch39542

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch41208 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch40375 tailBranch41207

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 46233147546)`. -/
def tailBranch41209 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 46233147546) tailBranch40792 tailBranch41208

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 86922939503)`. -/
def tailBranch41210 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 86922939503) tailBranch41209 tailBranch41001

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40633023417)`. -/
def tailBranch41219 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40633023417) (Tr.node (17179869184, 33400289430) (Tr.node (17179869184,
    31043920174) (Tr.node (17179869184, 30139926151) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29787580979) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30377457368) (Tr.node (17179869184, 29626872485) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30004389911) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31477809958) (Tr.node (17179869184, 30222522367) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29964136303) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30610413030) (Tr.node (17179869184, 29758285319) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30081265003) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch41220 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch41219 tailBranch39555

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch41221 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch40388 tailBranch41220

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 46225086814)`. -/
def tailBranch41222 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 46225086814) tailBranch40805 tailBranch41221

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 74016607389)`. -/
def tailBranch41223 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 74016607389) tailBranch41222 tailBranch41014

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40617240155)`. -/
def tailBranch41232 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40617240155) (Tr.node (17179869184, 33396361476) (Tr.node (17179869184,
    31041257871) (Tr.node (17179869184, 30139830712) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29787153296) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30375372311) (Tr.node (17179869184, 29626652821) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30004210483) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31462787564) (Tr.node (17179869184, 30221943162) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29963877280) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30609403053) (Tr.node (17179869184, 29757882519) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30080596156) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch41233 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch41232 tailBranch39568

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch41234 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch40401 tailBranch41233

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 45338791172)`. -/
def tailBranch41235 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 45338791172) tailBranch40818 tailBranch41234

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 73946059550)`. -/
def tailBranch41236 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 73946059550) tailBranch41235 tailBranch41027

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40557026794)`. -/
def tailBranch41245 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40557026794) (Tr.node (17179869184, 33388058916) (Tr.node (17179869184,
    31038598438) (Tr.node (17179869184, 30139782166) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29786725756) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30373672598) (Tr.node (17179869184, 29626397124) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30004080093) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31450993776) (Tr.node (17179869184, 30221186012) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29963560698) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30608393929) (Tr.node (17179869184, 29757479844) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30080042518) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch41246 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch41245 tailBranch39581

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 41702404677)`. -/
def tailBranch41247 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 41702404677) tailBranch40414 tailBranch41246

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch41248 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch41247 tailBranch40831

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch41249 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch41040 tailBranch41248

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40497188596)`. -/
def tailBranch41258 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40497188596) (Tr.node (17179869184, 33379776290) (Tr.node (17179869184,
    31035941870) (Tr.node (17179869184, 30139733645) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29786298360) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30371974066) (Tr.node (17179869184, 29626141500) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30003949757) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31439217526) (Tr.node (17179869184, 30220429309) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29963244232) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30607385658) (Tr.node (17179869184, 29757077294) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30079489130) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch41259 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch41258 tailBranch39594

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 38177924936)`. -/
def tailBranch41260 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 38177924936) tailBranch40427 tailBranch41259

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch41261 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch41260 tailBranch40844

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch41262 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch41053 tailBranch41261

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40366305594)`. -/
def tailBranch41271 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40366305594) (Tr.node (17179869184, 33365563958) (Tr.node (17179869184,
    31034093219) (Tr.node (17179869184, 30139685149) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29785930301) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30369893907) (Tr.node (17179869184, 29625847152) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30003770590) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31424272116) (Tr.node (17179869184, 30219471356) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29962985454) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30605967904) (Tr.node (17179869184, 29756620493) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30078935993) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch41272 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch41271 tailBranch39607

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 37264160492)`. -/
def tailBranch41273 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 37264160492) tailBranch40440 tailBranch41272

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch41274 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch41273 tailBranch40857

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch41275 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch41066 tailBranch41274

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40236228031)`. -/
def tailBranch41284 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40236228031) (Tr.node (17179869184, 33357308624) (Tr.node (17179869184,
    31031443303) (Tr.node (17179869184, 30139589989) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29785617109) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30368197478) (Tr.node (17179869184, 29625591664) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30003591495) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31412526345) (Tr.node (17179869184, 30218288731) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29962778528) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30604961016) (Tr.node (17179869184, 29756163833) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30078268520) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch41285 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch41284 tailBranch39620

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 37256474546)`. -/
def tailBranch41286 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 37256474546) tailBranch40453 tailBranch41285

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch41287 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch41286 tailBranch40870

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch41288 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch41079 tailBranch41287

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40176788700)`. -/
def tailBranch41297 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40176788700) (Tr.node (17179869184, 33353385190) (Tr.node (17179869184,
    31028796232) (Tr.node (17179869184, 30139541523) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29785304023) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30366845237) (Tr.node (17179869184, 29625372265) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30003355914) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31400797962) (Tr.node (17179869184, 30216858093) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29962617631) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30603546024) (Tr.node (17179869184, 29755649568) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30077715834) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch41298 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch41297 tailBranch39633

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 36721125082)`. -/
def tailBranch41299 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 36721125082) tailBranch40466 tailBranch41298

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch41300 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch41299 tailBranch40883

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch41301 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch41092 tailBranch41300

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40117710704)`. -/
def tailBranch41310 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40117710704) (Tr.node (17179869184, 33349471087) (Tr.node (17179869184,
    31026152000) (Tr.node (17179869184, 30139493081) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29784991042) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30365493933) (Tr.node (17179869184, 29625152929) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30003120427) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31389086916) (Tr.node (17179869184, 30215428296) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29962456794) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30602132222) (Tr.node (17179869184, 29755135461) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30077163397) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch41311 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch41310 tailBranch39646

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 36200444588)`. -/
def tailBranch41312 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 36200444588) tailBranch40479 tailBranch41311

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch41313 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch41312 tailBranch40896

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch41314 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch41105 tailBranch41313

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(68719476736, 98112967458)`. -/
def tailBranch41315 : Tr (ℕ × ℕ) :=
  Tr.node (68719476736, 98112967458) tailBranch41210 tailBranch41314

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40101156232)`. -/
def tailBranch41323 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40101156232) (Tr.node (17179869184, 33348275632) (Tr.node (17179869184,
    31022569011) (Tr.node (17179869184, 30139398123) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29784728405) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30364143563) (Tr.node (17179869184, 29624897681) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30002941508) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31374244597) (Tr.node (17179869184, 30213999339) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29962296015) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30601127245) (Tr.node (17179869184, 29754679190) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30076714744) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch41324 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch41323 tailBranch39659

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 36198758414)`. -/
def tailBranch41325 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 36198758414) tailBranch40492 tailBranch41324

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch41326 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch41325 tailBranch40909

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch41327 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch41118 tailBranch41326

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(68719476736, 95165047638)`. -/
def tailBranch41328 : Tr (ℕ × ℕ) :=
  Tr.node (68719476736, 95165047638) tailBranch41223 tailBranch41327

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40043117265)`. -/
def tailBranch41336 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40043117265) (Tr.node (17179869184, 33344388300) (Tr.node (17179869184,
    31017907401) (Tr.node (17179869184, 30139349711) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29784511670) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30363097187) (Tr.node (17179869184, 29624603824) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30002811361) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31355911345) (Tr.node (17179869184, 30212299763) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29962089447) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30600460980) (Tr.node (17179869184, 29754165420) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30076266294) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch41337 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch41336 tailBranch39672

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 35732226025)`. -/
def tailBranch41338 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 35732226025) tailBranch40505 tailBranch41337

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch41339 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch41338 tailBranch40922

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch41340 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch41131 tailBranch41339

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 110572313052)`. -/
def tailBranch41341 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 110572313052) tailBranch41236 tailBranch41340

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40026588004)`. -/
def tailBranch41349 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40026588004) (Tr.node (17179869184, 33340510147) (Tr.node (17179869184,
    31014330992) (Tr.node (17179869184, 30139254877) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29784336407) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30362315753) (Tr.node (17179869184, 29624348712) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30002722211) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31341107820) (Tr.node (17179869184, 30210872332) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29961882954) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30600063667) (Tr.node (17179869184, 29753590777) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30075714704) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch41350 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch41349 tailBranch39685

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 67708721175)`. -/
def tailBranch41351 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 67708721175) tailBranch40518 tailBranch41350

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch41352 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch41351 tailBranch40935

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 110219816452)`. -/
def tailBranch41353 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 110219816452) tailBranch41144 tailBranch41352

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch41354 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch41353 tailBranch41249

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40010156840)`. -/
def tailBranch41362 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40010156840) (Tr.node (17179869184, 33336641130) (Tr.node (17179869184,
    31010758401) (Tr.node (17179869184, 30139160091) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29784161202) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30361534858) (Tr.node (17179869184, 29624093673) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30002633097) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31326326049) (Tr.node (17179869184, 30209445738) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29961676537) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30599666687) (Tr.node (17179869184, 29753016311) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30075163362) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch41363 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch41362 tailBranch39698

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 64045733940)`. -/
def tailBranch41364 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 64045733940) tailBranch40531 tailBranch41363

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch41365 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch41364 tailBranch40948

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 109908892417)`. -/
def tailBranch41366 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 109908892417) tailBranch41157 tailBranch41365

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch41367 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch41366 tailBranch41262

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch41368 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch41315 tailBranch41367

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39993822616)`. -/
def tailBranch41375 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39993822616) (Tr.node (17179869184, 33332781206) (Tr.node (17179869184,
    31008123646) (Tr.node (17179869184, 30139003561) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29783944715) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30360754502) (Tr.node (17179869184, 29623800090) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30002503144) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31314679295) (Tr.node (17179869184, 30207749483) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29961418717) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30599002604) (Tr.node (17179869184, 29752377647) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30074498428) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch41376 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch41375 tailBranch39711

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 63090765716)`. -/
def tailBranch41377 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 63090765716) tailBranch40544 tailBranch41376

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch41378 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch41377 tailBranch40961

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 109630761389)`. -/
def tailBranch41379 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 109630761389) tailBranch41170 tailBranch41378

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch41380 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch41379 tailBranch41275

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(274877906944, 444918075802)`. -/
def tailBranch41381 : Tr (ℕ × ℕ) :=
  Tr.node (274877906944, 444918075802) tailBranch41328 tailBranch41380

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39993471332)`. -/
def tailBranch41388 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39993471332) (Tr.node (17179869184, 33331581828) (Tr.node (17179869184,
    31006282673) (Tr.node (17179869184, 30138847110) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29783769614) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30359974684) (Tr.node (17179869184, 29623465278) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30002414087) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31299945668) (Tr.node (17179869184, 30206324410) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29961103830) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30598003698) (Tr.node (17179869184, 29751671427) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30073709385) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch41389 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch41388 tailBranch39724

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 63083626260)`. -/
def tailBranch41390 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 63083626260) tailBranch40557 tailBranch41389

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch41391 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch41390 tailBranch40974

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 86923850639)`. -/
def tailBranch41392 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 86923850639) tailBranch41183 tailBranch41391

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch41393 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch41392 tailBranch41288

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(137438953472, 152299416690)`. -/
def tailBranch41394 : Tr (ℕ × ℕ) :=
  Tr.node (137438953472, 152299416690) tailBranch41341 tailBranch41393

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(549755813888, 1483286220167)`. -/
def tailBranch41395 : Tr (ℕ × ℕ) :=
  Tr.node (549755813888, 1483286220167) tailBranch41394 tailBranch41368

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39993122096)`. -/
def tailBranch41401 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39993122096) (Tr.node (17179869184, 33327747910) (Tr.node (17179869184,
    31003654443) (Tr.node (17179869184, 30138613678) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29783631490) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30359420019) (Tr.node (17179869184, 29623171852) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30002325067) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31281773356) (Tr.node (17179869184, 30205146637) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29960726222) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30597340474) (Tr.node (17179869184, 29751033137) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30072785746) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch41402 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch41401 tailBranch39737

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 62495028173)`. -/
def tailBranch41403 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 62495028173) tailBranch40570 tailBranch41402

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch41404 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch41403 tailBranch40987

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 86923376067)`. -/
def tailBranch41405 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 86923376067) tailBranch41196 tailBranch41404

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(68719476736, 188312024189)`. -/
def tailBranch41406 : Tr (ℕ × ℕ) :=
  Tr.node (68719476736, 188312024189) tailBranch41405 tailBranch41301

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch41407 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch41406 tailBranch41354

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch41408 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch41381 tailBranch41407

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch41409 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch41395 tailBranch41408

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40497188596)`. -/
def tailBranch44586 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40497188596) (Tr.node (17179869184, 33379776290) (Tr.node (17179869184,
    31035941870) (Tr.node (17179869184, 30139733645) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29786298360) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30371974066) (Tr.node (17179869184, 29626141500) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30003949757) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31439217526) (Tr.node (17179869184, 30220429309) (Tr.node (17179869184, 29607426552) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29963244232) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30607385658) (Tr.node (17179869184, 29757077294) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30079489130) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40366305594)`. -/
def tailBranch44599 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40366305594) (Tr.node (17179869184, 33365563958) (Tr.node (17179869184,
    31034093219) (Tr.node (17179869184, 30139685149) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29785930301) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30369893907) (Tr.node (17179869184, 29625847152) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30003770590) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31424272116) (Tr.node (17179869184, 30219471356) (Tr.node (17179869184, 29607369846) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29962985454) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30605967904) (Tr.node (17179869184, 29756620493) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30078935993) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40236228031)`. -/
def tailBranch44612 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40236228031) (Tr.node (17179869184, 33357308624) (Tr.node (17179869184,
    31031443303) (Tr.node (17179869184, 30139589989) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29785617109) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30368197478) (Tr.node (17179869184, 29625591664) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30003591495) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31412526345) (Tr.node (17179869184, 30218288731) (Tr.node (17179869184, 29607327894) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29962778528) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30604961016) (Tr.node (17179869184, 29756163833) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30078268520) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40176788700)`. -/
def tailBranch44625 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40176788700) (Tr.node (17179869184, 33353385190) (Tr.node (17179869184,
    31028796232) (Tr.node (17179869184, 30139541523) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29785304023) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30366845237) (Tr.node (17179869184, 29625372265) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30003355914) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31400797962) (Tr.node (17179869184, 30216858093) (Tr.node (17179869184, 29607298470) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29962617631) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30603546024) (Tr.node (17179869184, 29755649568) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30077715834) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40117710704)`. -/
def tailBranch44638 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40117710704) (Tr.node (17179869184, 33349471087) (Tr.node (17179869184,
    31026152000) (Tr.node (17179869184, 30139493081) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29784991042) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30365493933) (Tr.node (17179869184, 29625152929) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30003120427) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31389086916) (Tr.node (17179869184, 30215428296) (Tr.node (17179869184, 29607269053) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29962456794) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30602132222) (Tr.node (17179869184, 29755135461) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30077163397) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40101156232)`. -/
def tailBranch44651 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40101156232) (Tr.node (17179869184, 33348275632) (Tr.node (17179869184,
    31022569011) (Tr.node (17179869184, 30139398123) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29784728405) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30364143563) (Tr.node (17179869184, 29624897681) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30002941508) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31374244597) (Tr.node (17179869184, 30213999339) (Tr.node (17179869184, 29607249939) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29962296015) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30601127245) (Tr.node (17179869184, 29754679190) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30076714744) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40043117265)`. -/
def tailBranch44664 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40043117265) (Tr.node (17179869184, 33344388300) (Tr.node (17179869184,
    31017907401) (Tr.node (17179869184, 30139349711) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29784511670) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30363097187) (Tr.node (17179869184, 29624603824) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30002811361) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31355911345) (Tr.node (17179869184, 30212299763) (Tr.node (17179869184, 29607230830) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29962089447) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30600460980) (Tr.node (17179869184, 29754165420) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30076266294) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40026588004)`. -/
def tailBranch44677 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40026588004) (Tr.node (17179869184, 33340510147) (Tr.node (17179869184,
    31014330992) (Tr.node (17179869184, 30139254877) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29784336407) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30362315753) (Tr.node (17179869184, 29624348712) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30002722211) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31341107820) (Tr.node (17179869184, 30210872332) (Tr.node (17179869184, 29607211726) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29961882954) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30600063667) (Tr.node (17179869184, 29753590777) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30075714704) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40010156840)`. -/
def tailBranch44690 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40010156840) (Tr.node (17179869184, 33336641130) (Tr.node (17179869184,
    31010758401) (Tr.node (17179869184, 30139160091) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29784161202) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30361534858) (Tr.node (17179869184, 29624093673) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30002633097) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31326326049) (Tr.node (17179869184, 30209445738) (Tr.node (17179869184, 29607192627) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29961676537) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30599666687) (Tr.node (17179869184, 29753016311) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30075163362) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39993822616)`. -/
def tailBranch44703 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39993822616) (Tr.node (17179869184, 33332781206) (Tr.node (17179869184,
    31008123646) (Tr.node (17179869184, 30139003561) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29783944715) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30360754502) (Tr.node (17179869184, 29623800090) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30002503144) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31314679295) (Tr.node (17179869184, 30207749483) (Tr.node (17179869184, 29607173533) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29961418717) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30599002604) (Tr.node (17179869184, 29752377647) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30074498428) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39993471332)`. -/
def tailBranch44716 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39993471332) (Tr.node (17179869184, 33331581828) (Tr.node (17179869184,
    31006282673) (Tr.node (17179869184, 30138847110) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29783769614) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30359974684) (Tr.node (17179869184, 29623465278) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30002414087) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31299945668) (Tr.node (17179869184, 30206324410) (Tr.node (17179869184, 29607162509) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29961103830) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30598003698) (Tr.node (17179869184, 29751671427) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30073709385) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39993122096)`. -/
def tailBranch44729 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39993122096) (Tr.node (17179869184, 33327747910) (Tr.node (17179869184,
    31003654443) (Tr.node (17179869184, 30138613678) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29783631490) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30359420019) (Tr.node (17179869184, 29623171852) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30002325067) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31281773356) (Tr.node (17179869184, 30205146637) (Tr.node (17179869184, 29607157350) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29960726222) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30597340474) (Tr.node (17179869184, 29751033137) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30072785746) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39992774885)`. -/
def tailBranch44742 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39992774885) (Tr.node (17179869184, 33323922939) (Tr.node (17179869184,
    31001029008) (Tr.node (17179869184, 30138380364) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29783493413) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30358865737) (Tr.node (17179869184, 29622878510) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30002236082) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31263627592) (Tr.node (17179869184, 30203969553) (Tr.node (17179869184, 29607152193) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29960348752) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30596677804) (Tr.node (17179869184, 29750395043) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30071862524) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39985154378)`. -/
def tailBranch44755 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39985154378) (Tr.node (17179869184, 33322723151) (Tr.node (17179869184,
    30999192376) (Tr.node (17179869184, 30138224082) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29783355382) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30358497872) (Tr.node (17179869184, 29622585251) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30002106393) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31248948902) (Tr.node (17179869184, 30202547282) (Tr.node (17179869184, 29607147037) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29960034166) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30596015688) (Tr.node (17179869184, 29749821366) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30071074430) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39948286605)`. -/
def tailBranch44768 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39948286605) (Tr.node (17179869184, 33322666058) (Tr.node (17179869184,
    30998002771) (Tr.node (17179869184, 30137991048) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29783249885) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30357944493) (Tr.node (17179869184, 29622330585) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30002017465) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31234291593) (Tr.node (17179869184, 30201125843) (Tr.node (17179869184, 29607145540) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29959776699) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30595619531) (Tr.node (17179869184, 29749308642) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30070410670) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39911628905)`. -/
def tailBranch44781 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39911628905) (Tr.node (17179869184, 33322289677) (Tr.node (17179869184,
    30996170789) (Tr.node (17179869184, 30137666084) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29783172539) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30357577019) (Tr.node (17179869184, 29622037505) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001961608) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31222716910) (Tr.node (17179869184, 30199950549) (Tr.node (17179869184, 29607140388) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29959570597) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30595421131) (Tr.node (17179869184, 29748735338) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30069747209) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39875178899)`. -/
def tailBranch44794 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39875178899) (Tr.node (17179869184, 33321914165) (Tr.node (17179869184,
    30994340747) (Tr.node (17179869184, 30137341284) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29783095219) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30357209797) (Tr.node (17179869184, 29621744509) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001905773) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31211159038) (Tr.node (17179869184, 30198775942) (Tr.node (17179869184, 29607135237) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29959364571) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30595222896) (Tr.node (17179869184, 29748162210) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30069084046) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39867422529)`. -/
def tailBranch44807 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39867422529) (Tr.node (17179869184, 33319787380) (Tr.node (17179869184,
    30992512641) (Tr.node (17179869184, 30136909534) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29783041659) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30356657837) (Tr.node (17179869184, 29621410451) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001875317) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31202305316) (Tr.node (17179869184, 30197823596) (Tr.node (17179869184, 29607124247) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29959107425) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30594828113) (Tr.node (17179869184, 29747589258) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30068421181) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39867236843)`. -/
def tailBranch44820 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39867236843) (Tr.node (17179869184, 33314497303) (Tr.node (17179869184,
    30991326247) (Tr.node (17179869184, 30136585013) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29782964399) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30356106255) (Tr.node (17179869184, 29621032663) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001819539) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31195789645) (Tr.node (17179869184, 30197070004) (Tr.node (17179869184, 29607113260) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29958850373) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30594630072) (Tr.node (17179869184, 29747016483) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30067635089) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39859665570)`. -/
def tailBranch44833 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39859665570) (Tr.node (17179869184, 33304651422) (Tr.node (17179869184,
    30990642460) (Tr.node (17179869184, 30136260658) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29782910869) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30355739560) (Tr.node (17179869184, 29620698782) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001789100) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31186965145) (Tr.node (17179869184, 30196316851) (Tr.node (17179869184, 29607108110) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29958536629) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30594561417) (Tr.node (17179869184, 29746504475) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30066715394) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39852136244)`. -/
def tailBranch44846 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39852136244) (Tr.node (17179869184, 33294828098) (Tr.node (17179869184,
    30989959394) (Tr.node (17179869184, 30135936467) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29782857356) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30355373117) (Tr.node (17179869184, 29620364997) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001758672) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31178153388) (Tr.node (17179869184, 30195564136) (Tr.node (17179869184, 29607102963) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29958222999) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30594492818) (Tr.node (17179869184, 29745992625) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30065796113) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39817736109)`. -/
def tailBranch44859 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39817736109) (Tr.node (17179869184, 33289556689) (Tr.node (17179869184,
    30988777947) (Tr.node (17179869184, 30135703961) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29782803861) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30354822945) (Tr.node (17179869184, 29620031307) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001702985) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31169354337) (Tr.node (17179869184, 30194986355) (Tr.node (17179869184, 29607091988) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29957847127) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30594486506) (Tr.node (17179869184, 29745538067) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30064733015) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39737595750)`. -/
def tailBranch44872 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39737595750) (Tr.node (17179869184, 33279790070) (Tr.node (17179869184,
    30987597742) (Tr.node (17179869184, 30135380149) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29782769718) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30354456890) (Tr.node (17179869184, 29619697712) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001614491) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31162866971) (Tr.node (17179869184, 30194560242) (Tr.node (17179869184, 29607073010) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29957403432) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30594480199) (Tr.node (17179869184, 29745026549) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30063814495) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39703372985)`. -/
def tailBranch44885 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39703372985) (Tr.node (17179869184, 33264182941) (Tr.node (17179869184,
    30985786349) (Tr.node (17179869184, 30135056500) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29782716266) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30354237396) (Tr.node (17179869184, 29619405221) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001558837) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31158334557) (Tr.node (17179869184, 30194134377) (Tr.node (17179869184, 29607043860) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29957027810) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30594469689) (Tr.node (17179869184, 29744454749) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30062752417) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39669335710)`. -/
def tailBranch44898 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39669335710) (Tr.node (17179869184, 33248611244) (Tr.node (17179869184,
    30983976858) (Tr.node (17179869184, 30134733015) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29782662831) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30354018052) (Tr.node (17179869184, 29619112813) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001503205) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31153808650) (Tr.node (17179869184, 30193708760) (Tr.node (17179869184, 29607014717) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29956652325) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30594459188) (Tr.node (17179869184, 29743883125) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30061690815) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39661549026)`. -/
def tailBranch44911 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39661549026) (Tr.node (17179869184, 33233074816) (Tr.node (17179869184,
    30982799184) (Tr.node (17179869184, 30134303473) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29782585812) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30353652971) (Tr.node (17179869184, 29618779527) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001472796) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31150879658) (Tr.node (17179869184, 30193132604) (Tr.node (17179869184, 29606973239) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29956276976) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30594452944) (Tr.node (17179869184, 29743372042) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30060773405) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39628064923)`. -/
def tailBranch44924 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39628064923) (Tr.node (17179869184, 33210438793) (Tr.node (17179869184,
    30981622743) (Tr.node (17179869184, 30133980265) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29782480927) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30353105501) (Tr.node (17179869184, 29618487274) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001460038) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31149198404) (Tr.node (17179869184, 30192707400) (Tr.node (17179869184, 29606944109) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29955963902) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30594446705) (Tr.node (17179869184, 29742861116) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30059712819) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39620272119)`. -/
def tailBranch44937 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39620272119) (Tr.node (17179869184, 33179412200) (Tr.node (17179869184,
    30979820390) (Tr.node (17179869184, 30133748211) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29782403950) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30352558404) (Tr.node (17179869184, 29618233339) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001457379) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31148418680) (Tr.node (17179869184, 30192132006) (Tr.node (17179869184, 29606914986) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29955707418) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30594436291) (Tr.node (17179869184, 29742407276) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30058796168) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39612520656)`. -/
def tailBranch44950 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39612520656) (Tr.node (17179869184, 33148455408) (Tr.node (17179869184,
    30978019920) (Tr.node (17179869184, 30133516274) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29782326999) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30352011679) (Tr.node (17179869184, 29617979476) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001454721) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31147640070) (Tr.node (17179869184, 30191556947) (Tr.node (17179869184, 29606885871) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29955451027) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30594425886) (Tr.node (17179869184, 29741953575) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30057879927) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39604810097)`. -/
def tailBranch44963 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39604810097) (Tr.node (17179869184, 33125937026) (Tr.node (17179869184,
    30976845997) (Tr.node (17179869184, 30133193654) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29782273618) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30351246686) (Tr.node (17179869184, 29617761200) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001452064) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31145969047) (Tr.node (17179869184, 30190982220) (Tr.node (17179869184, 29606856764) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29955138337) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30594419709) (Tr.node (17179869184, 29741443155) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30057096897) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39572561351)`. -/
def tailBranch44976 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39572561351) (Tr.node (17179869184, 33110488313) (Tr.node (17179869184,
    30975050005) (Tr.node (17179869184, 30132765539) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29782220255) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30350482212) (Tr.node (17179869184, 29617507492) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001439343) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31144300402) (Tr.node (17179869184, 30190557760) (Tr.node (17179869184, 29606837808) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29954825762) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30594409351) (Tr.node (17179869184, 29740989716) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30056436515) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39499450992)`. -/
def tailBranch44989 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39499450992) (Tr.node (17179869184, 33100758570) (Tr.node (17179869184,
    30972501897) (Tr.node (17179869184, 30132217157) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29782186140) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30349936330) (Tr.node (17179869184, 29617253857) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001436685) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31143523055) (Tr.node (17179869184, 30190260704) (Tr.node (17179869184, 29606818857) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29954451396) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30594399001) (Tr.node (17179869184, 29740479627) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30055888244) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39426720428)`. -/
def tailBranch45002 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39426720428) (Tr.node (17179869184, 33091050522) (Tr.node (17179869184,
    30969956441) (Tr.node (17179869184, 30131669052) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29782152037) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30349390819) (Tr.node (17179869184, 29617000293) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001434029) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31142746812) (Tr.node (17179869184, 30189963820) (Tr.node (17179869184, 29606799911) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29954077167) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30594388660) (Tr.node (17179869184, 29739969694) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30055340218) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39297944429)`. -/
def tailBranch45015 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39297944429) (Tr.node (17179869184, 33075732997) (Tr.node (17179869184,
    30967413633) (Tr.node (17179869184, 30130986095) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29782098741) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30348628223) (Tr.node (17179869184, 29616708699) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001433937) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31141088249) (Tr.node (17179869184, 30189540256) (Tr.node (17179869184, 29606788936) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29953635680) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30594382574) (Tr.node (17179869184, 29739399853) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30054792436) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39225713605)`. -/
def tailBranch45028 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39225713605) (Tr.node (17179869184, 33060449472) (Tr.node (17179869184,
    30965622966) (Tr.node (17179869184, 30130438478) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29782064654) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30348083317) (Tr.node (17179869184, 29616455269) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001428937) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31140313188) (Tr.node (17179869184, 30188967748) (Tr.node (17179869184, 29606783767) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29953194354) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30594372280) (Tr.node (17179869184, 29738890215) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30054346082) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39098580488)`. -/
def tailBranch45041 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39098580488) (Tr.node (17179869184, 33050783892) (Tr.node (17179869184,
    30963834157) (Tr.node (17179869184, 30130011155) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29782011401) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30347538780) (Tr.node (17179869184, 29616163853) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001423939) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31140088464) (Tr.node (17179869184, 30188544593) (Tr.node (17179869184, 29606772800) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29952680323) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30594293519) (Tr.node (17179869184, 29738380732) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30053990704) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 38972094362)`. -/
def tailBranch45054 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 38972094362) (Tr.node (17179869184, 33041139671) (Tr.node (17179869184,
    30962047202) (Tr.node (17179869184, 30129584048) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29781958165) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30346994612) (Tr.node (17179869184, 29615872519) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001418944) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31139864057) (Tr.node (17179869184, 30188121683) (Tr.node (17179869184, 29606761835) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29952166479) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30594214823) (Tr.node (17179869184, 29737871406) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30053635483) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 38776825810)`. -/
def tailBranch45067 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 38776825810) (Tr.node (17179869184, 33035797925) (Tr.node (17179869184,
    30959517453) (Tr.node (17179869184, 30129157155) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29781924101) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30346234557) (Tr.node (17179869184, 29615581267) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001401610) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31139094279) (Tr.node (17179869184, 30187550351) (Tr.node (17179869184, 29606756668) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29951725582) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30594204495) (Tr.node (17179869184, 29737302319) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30053189811) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 38582540984)`. -/
def tailBranch45080 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 38582540984) (Tr.node (17179869184, 33033486242) (Tr.node (17179869184,
    30956118072) (Tr.node (17179869184, 30128835356) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29781870908) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30345222996) (Tr.node (17179869184, 29615328093) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001384283) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31137456171) (Tr.node (17179869184, 30186979347) (Tr.node (17179869184, 29606745712) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29951212138) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30594198569) (Tr.node (17179869184, 29736670197) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30052643532) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 38306383649)`. -/
def tailBranch45093 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 38306383649) (Tr.node (17179869184, 33028175929) (Tr.node (17179869184,
    30953592718) (Tr.node (17179869184, 30128408948) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29781817732) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30344463811) (Tr.node (17179869184, 29615110311) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001379286) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31135820364) (Tr.node (17179869184, 30186557010) (Tr.node (17179869184, 29606726820) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29950771535) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30594133397) (Tr.node (17179869184, 29736101439) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30052198213) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 38031603663)`. -/
def tailBranch45106 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 38031603663) (Tr.node (17179869184, 33022877248) (Tr.node (17179869184,
    30951069972) (Tr.node (17179869184, 30127982754) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29781764574) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30343705138) (Tr.node (17179869184, 29614892590) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001374291) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31134186854) (Tr.node (17179869184, 30186134916) (Tr.node (17179869184, 29606707933) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29950331092) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30594068277) (Tr.node (17179869184, 29735532855) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30051753093) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37839467127)`. -/
def tailBranch45119 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37839467127) (Tr.node (17179869184, 33013391592) (Tr.node (17179869184,
    30949288737) (Tr.node (17179869184, 30127661341) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29781730539) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30343162139) (Tr.node (17179869184, 29614707561) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001374195) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31133418427) (Tr.node (17179869184, 30185713065) (Tr.node (17179869184, 29606696981) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29949957825) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30594003211) (Tr.node (17179869184, 29734901353) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30051207637) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37714633271)`. -/
def tailBranch45132 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37714633271) (Tr.node (17179869184, 33008108202) (Tr.node (17179869184,
    30948119170) (Tr.node (17179869184, 30127235631) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29781677423) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30342404646) (Tr.node (17179869184, 29614552550) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001371594) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31133191629) (Tr.node (17179869184, 30185143650) (Tr.node (17179869184, 29606678106) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29949646138) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30593997237) (Tr.node (17179869184, 29734203672) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30050662423) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37642198939)`. -/
def tailBranch45145 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37642198939) (Tr.node (17179869184, 33002836309) (Tr.node (17179869184,
    30947432225) (Tr.node (17179869184, 30126691119) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29781601014) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30341862246) (Tr.node (17179869184, 29614424888) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001371498) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31132426328) (Tr.node (17179869184, 30184722205) (Tr.node (17179869184, 29606667159) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29949334564) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30593987194) (Tr.node (17179869184, 29733506204) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30050217811) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37570118810)`. -/
def tailBranch45158 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37570118810) (Tr.node (17179869184, 32997575865) (Tr.node (17179869184,
    30946745985) (Tr.node (17179869184, 30126146880) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29781524632) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30341320212) (Tr.node (17179869184, 29614297261) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001371403) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31131662095) (Tr.node (17179869184, 30184301002) (Tr.node (17179869184, 29606656214) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29949023102) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30593977158) (Tr.node (17179869184, 29732808948) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30049773396) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37535624757)`. -/
def tailBranch45171 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37535624757) (Tr.node (17179869184, 32988203348) (Tr.node (17179869184,
    30945581141) (Tr.node (17179869184, 30125721697) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29781420772) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30340778542) (Tr.node (17179869184, 29614194303) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001366435) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31131435188) (Tr.node (17179869184, 30183732751) (Tr.node (17179869184, 29606645272) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29948650445) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30593971244) (Tr.node (17179869184, 29732042347) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30049229002) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37524855622)`. -/
def tailBranch45184 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37524855622) (Tr.node (17179869184, 32982958025) (Tr.node (17179869184,
    30943813175) (Tr.node (17179869184, 30125296727) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29781344431) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30340023557) (Tr.node (17179869184, 29614066756) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001366339) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31131428852) (Tr.node (17179869184, 30182995681) (Tr.node (17179869184, 29606626425) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29948211158) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30593961253) (Tr.node (17179869184, 29731345497) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30048684848) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37514138387)`. -/
def tailBranch45197 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37514138387) (Tr.node (17179869184, 32973636069) (Tr.node (17179869184,
    30942047022) (Tr.node (17179869184, 30124975939) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29781240650) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30339482484) (Tr.node (17179869184, 29613963850) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001366243) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31131203099) (Tr.node (17179869184, 30182068099) (Tr.node (17179869184, 29606615487) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29947699819) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30593955371) (Tr.node (17179869184, 29730579385) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30048240941) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37503472554)`. -/
def tailBranch45210 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37503472554) (Tr.node (17179869184, 32964334182) (Tr.node (17179869184,
    30940282677) (Tr.node (17179869184, 30124655312) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29781136903) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30338941774) (Tr.node (17179869184, 29613860974) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001366147) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31130977659) (Tr.node (17179869184, 30181141049) (Tr.node (17179869184, 29606604552) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29947188664) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30593949493) (Tr.node (17179869184, 29729813506) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30047797230) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37502930838)`. -/
def tailBranch45223 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37502930838) (Tr.node (17179869184, 32949840297) (Tr.node (17179869184,
    30939120941) (Tr.node (17179869184, 30124424072) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29781033190) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30338578984) (Tr.node (17179869184, 29613758126) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001361198) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31130971174) (Tr.node (17179869184, 30180405040) (Tr.node (17179869184, 29606585724) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29946600102) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30593943620) (Tr.node (17179869184, 29728975175) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30047253893) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37499798650)`. -/
def tailBranch45236 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37499798650) (Tr.node (17179869184, 32940568365) (Tr.node (17179869184,
    30938435519) (Tr.node (17179869184, 30124103813) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29780897898) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30338358564) (Tr.node (17179869184, 29613677241) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001361101) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31130964698) (Tr.node (17179869184, 30179669453) (Tr.node (17179869184, 29606556877) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29945928740) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30593933748) (Tr.node (17179869184, 29728209741) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30046600950) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37499279262)`. -/
def tailBranch45249 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37499279262) (Tr.node (17179869184, 32926148803) (Tr.node (17179869184,
    30937276704) (Tr.node (17179869184, 30123872763) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29780794244) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30338245105) (Tr.node (17179869184, 29613615675) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001356159) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31130867420) (Tr.node (17179869184, 30178744224) (Tr.node (17179869184, 29606538057) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29945340574) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30593927906) (Tr.node (17179869184, 29727444541) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30045948297) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37498762318)`. -/
def tailBranch45262 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37498762318) (Tr.node (17179869184, 32911760019) (Tr.node (17179869184,
    30936119070) (Tr.node (17179869184, 30123641829) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29780690624) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30338131722) (Tr.node (17179869184, 29613554125) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001351219) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31130770276) (Tr.node (17179869184, 30177819525) (Tr.node (17179869184, 29606519242) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29944752620) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30593922069) (Tr.node (17179869184, 29726679574) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30045295932) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37495755268)`. -/
def tailBranch45275 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37495755268) (Tr.node (17179869184, 32902527804) (Tr.node (17179869184,
    30934962616) (Tr.node (17179869184, 30123322145) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29780614401) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30338089950) (Tr.node (17179869184, 29613509245) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001334141) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31130673266) (Tr.node (17179869184, 30176683962) (Tr.node (17179869184, 29606490424) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29944242252) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30593858719) (Tr.node (17179869184, 29725914839) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30044753417) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37478414075)`. -/
def tailBranch45288 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37478414075) (Tr.node (17179869184, 32888212262) (Tr.node (17179869184,
    30933213076) (Tr.node (17179869184, 30123091400) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29780561363) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30338048207) (Tr.node (17179869184, 29613447735) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001297647) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31130576390) (Tr.node (17179869184, 30175549048) (Tr.node (17179869184, 29606461614) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29943654750) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30593852870) (Tr.node (17179869184, 29725219520) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30044101680) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37435224331)`. -/
def tailBranch45301 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37435224331) (Tr.node (17179869184, 32879009580) (Tr.node (17179869184,
    30932058432) (Tr.node (17179869184, 30122860770) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29780527306) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30338042982) (Tr.node (17179869184, 29613366994) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001234477) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31130570299) (Tr.node (17179869184, 30174625704) (Tr.node (17179869184, 29606442809) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29943067461) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30593789692) (Tr.node (17179869184, 29724455272) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30043330820) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37392234079)`. -/
def tailBranch45314 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37392234079) (Tr.node (17179869184, 32869826376) (Tr.node (17179869184,
    30930904961) (Tr.node (17179869184, 30122630255) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29780493261) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30338037761) (Tr.node (17179869184, 29613286275) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001171332) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31130564217) (Tr.node (17179869184, 30173702887) (Tr.node (17179869184, 29606424009) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29942480383) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30593726566) (Tr.node (17179869184, 29723691257) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30042560300) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37312568161)`. -/
def tailBranch45327 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37312568161) (Tr.node (17179869184, 32864600940) (Tr.node (17179869184,
    30929162073) (Tr.node (17179869184, 30122399855) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29780459226) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30337996173) (Tr.node (17179869184, 29613183738) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001134863) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31130558143) (Tr.node (17179869184, 30172570167) (Tr.node (17179869184, 29606395227) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29941810928) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30593720688) (Tr.node (17179869184, 29722996531) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30041909325) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37185493764)`. -/
def tailBranch45340 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37185493764) (Tr.node (17179869184, 32855465888) (Tr.node (17179869184,
    30928010403) (Tr.node (17179869184, 30122081156) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29780406279) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30337990946) (Tr.node (17179869184, 29613081230) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001117781) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31130342318) (Tr.node (17179869184, 30171648288) (Tr.node (17179869184, 29606376434) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29941053755) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30593714815) (Tr.node (17179869184, 29722233001) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30041367731) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37000576351)`. -/
def tailBranch45353 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37000576351) (Tr.node (17179869184, 32846350048) (Tr.node (17179869184,
    30927327082) (Tr.node (17179869184, 30121850944) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29780372261) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30337987445) (Tr.node (17179869184, 29613000568) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001100706) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31130336178) (Tr.node (17179869184, 30170726934) (Tr.node (17179869184, 29606347671) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29940384751) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30593705318) (Tr.node (17179869184, 29721397465) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30040925381) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 36816497568)`. -/
def tailBranch45366 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 36816497568) (Tr.node (17179869184, 32837253338) (Tr.node (17179869184,
    30926644452) (Tr.node (17179869184, 30121620847) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29780338255) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30337983948) (Tr.node (17179869184, 29612919929) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001083638) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31130330046) (Tr.node (17179869184, 30169806104) (Tr.node (17179869184, 29606318915) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29939715988) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30593695829) (Tr.node (17179869184, 29720562182) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30040483227) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 36565069206)`. -/
def tailBranch45379 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 36565069206) (Tr.node (17179869184, 32828175679) (Tr.node (17179869184,
    30925497339) (Tr.node (17179869184, 30121464742) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29780285374) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30337978756) (Tr.node (17179869184, 29612839312) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001066576) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31130116079) (Tr.node (17179869184, 30169073802) (Tr.node (17179869184, 29606300133) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29939047465) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30593690012) (Tr.node (17179869184, 29719651741) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30040130131) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 36382363349)`. -/
def tailBranch45392 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 36382363349) (Tr.node (17179869184, 32822976804) (Tr.node (17179869184,
    30924351384) (Tr.node (17179869184, 30121368268) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29780232510) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30337937520) (Tr.node (17179869184, 29612758718) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001061605) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31130109882) (Tr.node (17179869184, 30168154133) (Tr.node (17179869184, 29606271395) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29938291479) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30593627679) (Tr.node (17179869184, 29718741577) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30039856023) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 36256965421)`. -/
def tailBranch45405 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 36256965421) (Tr.node (17179869184, 32813946156) (Tr.node (17179869184,
    30923670003) (Tr.node (17179869184, 30121317107) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29780198526) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30337896311) (Tr.node (17179869184, 29612656380) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001056636) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31130103693) (Tr.node (17179869184, 30167026027) (Tr.node (17179869184, 29606242665) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29937535764) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30593621851) (Tr.node (17179869184, 29717753113) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30039503274) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 36132126061)`. -/
def tailBranch45418 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 36132126061) (Tr.node (17179869184, 32804934303) (Tr.node (17179869184,
    30922989309) (Tr.node (17179869184, 30121265972) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29780164553) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30337855129) (Tr.node (17179869184, 29612554071) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001051669) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31130097512) (Tr.node (17179869184, 30165898562) (Tr.node (17179869184, 29606213942) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29936780320) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30593616027) (Tr.node (17179869184, 29716764950) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30039150681) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 36007840313)`. -/
def tailBranch45431 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 36007840313) (Tr.node (17179869184, 32799754090) (Tr.node (17179869184,
    30921847866) (Tr.node (17179869184, 30121245847) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29780111755) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30337849914) (Tr.node (17179869184, 29612473534) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001046704) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31130005929) (Tr.node (17179869184, 30164980234) (Tr.node (17179869184, 29606195172) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29936112666) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30593553982) (Tr.node (17179869184, 29715855567) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30038876870) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35829168689)`. -/
def tailBranch45444 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35829168689) (Tr.node (17179869184, 32797342132) (Tr.node (17179869184,
    30921168136) (Tr.node (17179869184, 30121194781) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29780058975) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30337846512) (Tr.node (17179869184, 29612371289) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001029700) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31129914470) (Tr.node (17179869184, 30164249407) (Tr.node (17179869184, 29606184242) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29935357797) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30593491986) (Tr.node (17179869184, 29715021647) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30038671836) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35705756599)`. -/
def tailBranch45457 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35705756599) (Tr.node (17179869184, 32792190115) (Tr.node (17179869184,
    30920029508) (Tr.node (17179869184, 30121098675) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29780025025) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30337841316) (Tr.node (17179869184, 29612269073) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001024736) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31129908475) (Tr.node (17179869184, 30163684518) (Tr.node (17179869184, 29606179043) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29934690591) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30593430040) (Tr.node (17179869184, 29714259880) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30038466893) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35582884607)`. -/
def tailBranch45470 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35582884607) (Tr.node (17179869184, 32787048732) (Tr.node (17179869184,
    30918892023) (Tr.node (17179869184, 30121002617) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779991086) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30337836124) (Tr.node (17179869184, 29612166885) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001019773) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31129902488) (Tr.node (17179869184, 30163119949) (Tr.node (17179869184, 29606173845) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29934023625) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30593368144) (Tr.node (17179869184, 29713498344) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30038262040) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35504360313)`. -/
def tailBranch45483 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35504360313) (Tr.node (17179869184, 32784642515) (Tr.node (17179869184,
    30918213536) (Tr.node (17179869184, 30120847523) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779971822) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30337795254) (Tr.node (17179869184, 29612086421) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001002803) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31129695072) (Tr.node (17179869184, 30162699669) (Tr.node (17179869184, 29606162927) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29933269632) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30593362259) (Tr.node (17179869184, 29712805614) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30038057277) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35460041032)`. -/
def tailBranch45496 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35460041032) (Tr.node (17179869184, 32782241245) (Tr.node (17179869184,
    30917078845) (Tr.node (17179869184, 30120751535) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779963100) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30337790056) (Tr.node (17179869184, 29612025078) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000997841) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31129002071) (Tr.node (17179869184, 30162402297) (Tr.node (17179869184, 29606157731) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29932515910) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30593353216) (Tr.node (17179869184, 29712178394) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30037911166) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35440040791)`. -/
def tailBranch45509 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35440040791) (Tr.node (17179869184, 32777144720) (Tr.node (17179869184,
    30915945290) (Tr.node (17179869184, 30120655593) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779960794) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30337786715) (Tr.node (17179869184, 29611980257) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000992881) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31127541622) (Tr.node (17179869184, 30161982568) (Tr.node (17179869184, 29606146821) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29931669961) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30593282128) (Tr.node (17179869184, 29711551365) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30037706610) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35420126572)`. -/
def tailBranch45522 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35420126572) (Tr.node (17179869184, 32772058629) (Tr.node (17179869184,
    30914812869) (Tr.node (17179869184, 30120559699) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779958489) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30337783376) (Tr.node (17179869184, 29611935448) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000987923) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31126083136) (Tr.node (17179869184, 30161563077) (Tr.node (17179869184, 29606135914) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29930824316) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30593211097) (Tr.node (17179869184, 29710924525) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30037502144) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35414789905)`. -/
def tailBranch45535 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35414789905) (Tr.node (17179869184, 32769663118) (Tr.node (17179869184,
    30914135901) (Tr.node (17179869184, 30120463852) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779949781) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30337778214) (Tr.node (17179869184, 29611874166) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000970997) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31125391244) (Tr.node (17179869184, 30161266082) (Tr.node (17179869184, 29606130719) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29929978973) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30593019629) (Tr.node (17179869184, 29710232694) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30037356179) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35409475997)`. -/
def tailBranch45548 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35409475997) (Tr.node (17179869184, 32767272492) (Tr.node (17179869184,
    30913797305) (Tr.node (17179869184, 30120309272) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779941076) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30337737686) (Tr.node (17179869184, 29611829379) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000954078) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31125182461) (Tr.node (17179869184, 30161070384) (Tr.node (17179869184, 29606119819) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29929036295) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30592948638) (Tr.node (17179869184, 29709472709) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30037258840) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35389976171)`. -/
def tailBranch45561 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35389976171) (Tr.node (17179869184, 32762230327) (Tr.node (17179869184,
    30913122080) (Tr.node (17179869184, 30120213494) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779932374) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30337732518) (Tr.node (17179869184, 29611768136) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000949119) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31124973956) (Tr.node (17179869184, 30160773788) (Tr.node (17179869184, 29606101128) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29927991057) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30592939502) (Tr.node (17179869184, 29708781276) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30037113025) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35370558798)`. -/
def tailBranch45574 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35370558798) (Tr.node (17179869184, 32757198399) (Tr.node (17179869184,
    30912447528) (Tr.node (17179869184, 30120117763) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779923675) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30337727353) (Tr.node (17179869184, 29611706911) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000944162) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31124765731) (Tr.node (17179869184, 30160477359) (Tr.node (17179869184, 29606082443) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29926946192) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30592930373) (Tr.node (17179869184, 29708090053) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30036967274) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35328489401)`. -/
def tailBranch45587 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35328489401) (Tr.node (17179869184, 32754813550) (Tr.node (17179869184,
    30912109387) (Tr.node (17179869184, 30120066750) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779921368) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30337686974) (Tr.node (17179869184, 29611662153) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000939207) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31124758684) (Tr.node (17179869184, 30160181097) (Tr.node (17179869184, 29606053889) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29925793627) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30592859695) (Tr.node (17179869184, 29707330799) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30036763394) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35309157917)`. -/
def tailBranch45600 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35309157917) (Tr.node (17179869184, 32749808279) (Tr.node (17179869184,
    30911436565) (Tr.node (17179869184, 30119971140) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779912677) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30337578168) (Tr.node (17179869184, 29611600967) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000939090) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31124751646) (Tr.node (17179869184, 30159985687) (Tr.node (17179869184, 29606025344) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29924749471) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30592669693) (Tr.node (17179869184, 29706639973) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30036559603) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35303752979)`. -/
def tailBranch45613 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35303752979) (Tr.node (17179869184, 32744813111) (Tr.node (17179869184,
    30910316054) (Tr.node (17179869184, 30119817101) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779893526) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30337469435) (Tr.node (17179869184, 29611556229) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000936724) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31124545152) (Tr.node (17179869184, 30159790387) (Tr.node (17179869184, 29605984859) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29923705688) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30592302869) (Tr.node (17179869184, 29706014305) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30036413996) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35298370515)`. -/
def tailBranch45626 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35298370515) (Tr.node (17179869184, 32739828003) (Tr.node (17179869184,
    30909196653) (Tr.node (17179869184, 30119663138) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779874381) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30337360772) (Tr.node (17179869184, 29611511504) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000934360) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31124338933) (Tr.node (17179869184, 30159595197) (Tr.node (17179869184, 29605944385) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29922662278) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30591936334) (Tr.node (17179869184, 29705388825) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30036268454) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35298293179)`. -/
def tailBranch45639 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35298293179) (Tr.node (17179869184, 32737449453) (Tr.node (17179869184,
    30908525056) (Tr.node (17179869184, 30119437033) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779865693) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30337252182) (Tr.node (17179869184, 29611450379) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000934243) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31124331758) (Tr.node (17179869184, 30159299789) (Tr.node (17179869184, 29605903922) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29921511478) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30591746549) (Tr.node (17179869184, 29704825204) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30036171260) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35298216161)`. -/
def tailBranch45652 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35298216161) (Tr.node (17179869184, 32732490496) (Tr.node (17179869184,
    30908186943) (Tr.node (17179869184, 30119211040) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779846565) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30337042517) (Tr.node (17179869184, 29611405675) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000931883) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31124126528) (Tr.node (17179869184, 30158883621) (Tr.node (17179869184, 29605875398) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29920248110) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30591675722) (Tr.node (17179869184, 29704200121) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30036112659) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35298139460)`. -/
def tailBranch45665 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35298139460) (Tr.node (17179869184, 32724029700) (Tr.node (17179869184,
    30907517058) (Tr.node (17179869184, 30119057240) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779812939) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30336934013) (Tr.node (17179869184, 29611374821) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000929524) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31124119289) (Tr.node (17179869184, 30158588483) (Tr.node (17179869184, 29605856725) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29918867011) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30591486353) (Tr.node (17179869184, 29703510437) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30036015569) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35298063073)`. -/
def tailBranch45678 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35298063073) (Tr.node (17179869184, 32715585808) (Tr.node (17179869184,
    30906847835) (Tr.node (17179869184, 30118903515) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779779324) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30336825581) (Tr.node (17179869184, 29611343975) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000927165) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31124112060) (Tr.node (17179869184, 30158293511) (Tr.node (17179869184, 29605838058) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29917486403) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30591297133) (Tr.node (17179869184, 29702820961) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30035918522) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35297986997)`. -/
def tailBranch45691 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35297986997) (Tr.node (17179869184, 32710644406) (Tr.node (17179869184,
    30906510179) (Tr.node (17179869184, 30118808031) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779727176) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30336717219) (Tr.node (17179869184, 29611313137) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000915537) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31123908520) (Tr.node (17179869184, 30158098617) (Tr.node (17179869184, 29605827156) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29916224305) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30591108062) (Tr.node (17179869184, 29702063790) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30035859967) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35295096646)`. -/
def tailBranch45704 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35295096646) (Tr.node (17179869184, 32708264387) (Tr.node (17179869184,
    30906172856) (Tr.node (17179869184, 30118654489) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779693577) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30336676774) (Tr.node (17179869184, 29611268496) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000903914) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31123901227) (Tr.node (17179869184, 30157903832) (Tr.node (17179869184, 29605808501) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29914844725) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30591037246) (Tr.node (17179869184, 29701235799) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30035830212) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35295025506)`. -/
def tailBranch45717 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35295025506) (Tr.node (17179869184, 32703348586) (Tr.node (17179869184,
    30906054084) (Tr.node (17179869184, 30118559074) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779674460) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30336568609) (Tr.node (17179869184, 29611223867) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000876026) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31123698656) (Tr.node (17179869184, 30157609479) (Tr.node (17179869184, 29605797603) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29913583484) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30590848587) (Tr.node (17179869184, 29700479064) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30035800470) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35294954652)`. -/
def tailBranch45730 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35294954652) (Tr.node (17179869184, 32698442530) (Tr.node (17179869184,
    30905935429) (Tr.node (17179869184, 30118463705) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779655349) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30336460515) (Tr.node (17179869184, 29611179250) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000848148) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31123496351) (Tr.node (17179869184, 30157315292) (Tr.node (17179869184, 29605786708) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29912322692) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30590660077) (Tr.node (17179869184, 29699722556) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30035770741) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35290090666)`. -/
def tailBranch45743 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35290090666) (Tr.node (17179869184, 32696068409) (Tr.node (17179869184,
    30905816890) (Tr.node (17179869184, 30118310452) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779646651) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30336252346) (Tr.node (17179869184, 29611134646) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000797040) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31122835720) (Tr.node (17179869184, 30157120734) (Tr.node (17179869184, 29605768071) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29911062350) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30590297733) (Tr.node (17179869184, 29698966276) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30035760114) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35285246096)`. -/
def tailBranch45756 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35285246096) (Tr.node (17179869184, 32691187588) (Tr.node (17179869184,
    30905481696) (Tr.node (17179869184, 30118085729) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779644317) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30336044312) (Tr.node (17179869184, 29611073729) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000769177) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31121455452) (Tr.node (17179869184, 30156826937) (Tr.node (17179869184, 29605749440) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29909684861) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30589935674) (Tr.node (17179869184, 29698277925) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30035758970) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35285167704)`. -/
def tailBranch45769 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35285167704) (Tr.node (17179869184, 32686316385) (Tr.node (17179869184,
    30905363231) (Tr.node (17179869184, 30117861116) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779635627) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30335936321) (Tr.node (17179869184, 29610993975) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000718119) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31120795780) (Tr.node (17179869184, 30156413668) (Tr.node (17179869184, 29605721014) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29908425374) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30589573898) (Tr.node (17179869184, 29697654270) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30035757827) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35285089622)`. -/
def tailBranch45782 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35285089622) (Tr.node (17179869184, 32681454761) (Tr.node (17179869184,
    30905244883) (Tr.node (17179869184, 30117636612) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779626940) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30335828400) (Tr.node (17179869184, 29610914243) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000667081) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31120136971) (Tr.node (17179869184, 30156000630) (Tr.node (17179869184, 29605692595) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29907166335) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30589212406) (Tr.node (17179869184, 29697030802) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30035756685) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35280368197)`. -/
def tailBranch45795 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35280368197) (Tr.node (17179869184, 32673236257) (Tr.node (17179869184,
    30905232772) (Tr.node (17179869184, 30117327263) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779618256) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30335787871) (Tr.node (17179869184, 29610853367) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000585930) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31119479023) (Tr.node (17179869184, 30155448115) (Tr.node (17179869184, 29605673973) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29906019857) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30589024178) (Tr.node (17179869184, 29696407521) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30035755437) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35263953968)`. -/
def tailBranch45808 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35263953968) (Tr.node (17179869184, 32668387953) (Tr.node (17179869184,
    30905217529) (Tr.node (17179869184, 30116919601) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779599207) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30335782352) (Tr.node (17179869184, 29610792509) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000534921) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31119275751) (Tr.node (17179869184, 30154736060) (Tr.node (17179869184, 29605645572) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29904980595) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30588836097) (Tr.node (17179869184, 29695720058) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30035754298) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch45821 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35259237548) (Tr.node (17179869184, 31119267377) (Tr.node
    (17179869184, 30154024402) (Tr.node (17179869184, 29605626958) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29904043217) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30588764942) (Tr.node (17179869184, 29694965308) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30035753159) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 32666017655) (Tr.node (17179869184, 30335741910) (Tr.node (17179869184,
    29610747950) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000507074) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30905090426) (Tr.node (17179869184, 29779590526)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30116400198) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch45834 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35254539516) (Tr.node (17179869184, 31119259013) (Tr.node
    (17179869184, 30153313142) (Tr.node (17179869184, 29605608349) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29903106172) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30588693842) (Tr.node (17179869184, 29694210785) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30035752020) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 32663651982) (Tr.node (17179869184, 30335701493) (Tr.node (17179869184,
    29610703404) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000479238) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30904963446) (Tr.node (17179869184, 29779581848)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30115881048) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch45847 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35254441362) (Tr.node (17179869184, 31119057372) (Tr.node
    (17179869184, 30152761609) (Tr.node (17179869184, 29605597460) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29902169460) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30588683808) (Tr.node (17179869184, 29693523901) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30035741479) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 32661290916) (Tr.node (17179869184, 30335594194) (Tr.node (17179869184,
    29610672607) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000467585) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30904836590) (Tr.node (17179869184, 29779579509)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30115236893) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch45860 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35252110978) (Tr.node (17179869184, 31119048945) (Tr.node
    (17179869184, 30152349376) (Tr.node (17179869184, 29605578863) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29901329174) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30588612888) (Tr.node (17179869184, 29692837224) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30035712054) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 32660515291) (Tr.node (17179869184, 30335388143) (Tr.node (17179869184,
    29610653024) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000465174) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30904709858) (Tr.node (17179869184, 29779570839)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30114593052) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch45873 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35252017954) (Tr.node (17179869184, 31118978974) (Tr.node
    (17179869184, 30152056080) (Tr.node (17179869184, 29605560271) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29900393162) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30588602844) (Tr.node (17179869184, 29692214934) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30035654288) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 32660463599) (Tr.node (17179869184, 30335182226) (Tr.node (17179869184,
    29610622247) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000465080) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30904694465) (Tr.node (17179869184, 29779562172)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30113811014) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch45886 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35251925288) (Tr.node (17179869184, 31118909093) (Tr.node
    (17179869184, 30151762947) (Tr.node (17179869184, 29605541683) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29899457480) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30588592807) (Tr.node (17179869184, 29691592831) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30035596548) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 32660412007) (Tr.node (17179869184, 30334976442) (Tr.node (17179869184,
    29610591480) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000464986) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30904679087) (Tr.node (17179869184, 29779553508)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30113029358) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch45899 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35251832976) (Tr.node (17179869184, 31118900866) (Tr.node
    (17179869184, 30151568355) (Tr.node (17179869184, 29605530801) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29898421055) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30588522190) (Tr.node (17179869184, 29691031874) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30035567140) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 32660234107) (Tr.node (17179869184, 30334640521) (Tr.node (17179869184,
    29610547016) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000464892) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30904663725) (Tr.node (17179869184, 29779551168)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30112386329) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch45912 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35247420600) (Tr.node (17179869184, 31118892650) (Tr.node
    (17179869184, 30151275608) (Tr.node (17179869184, 29605512225) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29897278812) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30588336395) (Tr.node (17179869184, 29690410163) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30035556585) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 32660183280) (Tr.node (17179869184, 30334434930) (Tr.node (17179869184,
    29610516262) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000460215) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30904537963) (Tr.node (17179869184, 29779548829)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30111868293) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch45925 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35247324813) (Tr.node (17179869184, 31118884445) (Tr.node
    (17179869184, 30151081183) (Tr.node (17179869184, 29605483918) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29896243084) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30588150745) (Tr.node (17179869184, 29689849525) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30035555426) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 32660007112) (Tr.node (17179869184, 30334327727) (Tr.node (17179869184,
    29610485517) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000444079) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30904195896) (Tr.node (17179869184, 29779540179)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30111461651) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch45938 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35247229388) (Tr.node (17179869184, 31118876251) (Tr.node
    (17179869184, 30150886866) (Tr.node (17179869184, 29605455619) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29895207723) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30587965238) (Tr.node (17179869184, 29689289055) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30035554267) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 32659831283) (Tr.node (17179869184, 30334220593) (Tr.node (17179869184,
    29610454780) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000427949) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30903854160) (Tr.node (17179869184, 29779531532)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30111055207) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch45951 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35242922819) (Tr.node (17179869184, 31118680348) (Tr.node
    (17179869184, 30150594727) (Tr.node (17179869184, 29605437053) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29894172728) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30587894636) (Tr.node (17179869184, 29688667941) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30035553109) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 32659781853) (Tr.node (17179869184, 30334179952) (Tr.node (17179869184,
    29610435216) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000393514) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30903191503) (Tr.node (17179869184, 29779512602)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30110648960) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch45964 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35242823985) (Tr.node (17179869184, 31118672092) (Tr.node
    (17179869184, 30150185034) (Tr.node (17179869184, 29605418492) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29893138100) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30587709527) (Tr.node (17179869184, 29687983105) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30035551918) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 32659732517) (Tr.node (17179869184, 30334073010) (Tr.node (17179869184,
    29610424307) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000377391) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30902103550) (Tr.node (17179869184, 29779479423)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30110242911) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch45977 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35238576729) (Tr.node (17179869184, 31118604500) (Tr.node
    (17179869184, 30149893160) (Tr.node (17179869184, 29605390220) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29892204491) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30587638966) (Tr.node (17179869184, 29687298475) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30035550763) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 32658993817) (Tr.node (17179869184, 30334032388) (Tr.node (17179869184,
    29610404756) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000342992) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30901016647) (Tr.node (17179869184, 29779428037)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30109726360) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch45990 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35234345292) (Tr.node (17179869184, 31118536994) (Tr.node
    (17179869184, 30149601447) (Tr.node (17179869184, 29605361956) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29891271214) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30587568460) (Tr.node (17179869184, 29686614049) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30035549608) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 32658256525) (Tr.node (17179869184, 30333991793) (Tr.node (17179869184,
    29610385211) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000308606) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30899930794) (Tr.node (17179869184, 29779376668)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30109210060) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46003 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35234239300) (Tr.node (17179869184, 31118165998) (Tr.node
    (17179869184, 30149309896) (Tr.node (17179869184, 29605321957) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29890237755) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30587383999) (Tr.node (17179869184, 29685862914) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30035539128) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 32657520636) (Tr.node (17179869184, 30333985973) (Tr.node (17179869184,
    29610374307) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000249144) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30899269614) (Tr.node (17179869184, 29779343511)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30108694011) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46016 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35234133699) (Tr.node (17179869184, 31118098433) (Tr.node
    (17179869184, 30149115932) (Tr.node (17179869184, 29605268199) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29889099085) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30587032118) (Tr.node (17179869184, 29685178879) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30035537972) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 32657470058) (Tr.node (17179869184, 30333980156) (Tr.node (17179869184,
    29610369538) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000189704) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30898186309) (Tr.node (17179869184, 29779324588)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30108054550) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46029 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35232217635) (Tr.node (17179869184, 31118030954) (Tr.node
    (17179869184, 30148999664) (Tr.node (17179869184, 29605198662) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29888066320) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30586847832) (Tr.node (17179869184, 29684558767) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30035527506) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 32657305508) (Tr.node (17179869184, 30333977790) (Tr.node (17179869184,
    29610358642) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000130288) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30896578306) (Tr.node (17179869184, 29779305671)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30107538944) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46042 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35230308601) (Tr.node (17179869184, 31117963561) (Tr.node
    (17179869184, 30148883460) (Tr.node (17179869184, 29605129142) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29887033919) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30586663690) (Tr.node (17179869184, 29683938840) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30035517045) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 32657141270) (Tr.node (17179869184, 30333975426) (Tr.node (17179869184,
    29610347749) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000070895) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30894971849) (Tr.node (17179869184, 29779286761)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30107023588) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46055 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35220889824) (Tr.node (17179869184, 31117596070) (Tr.node
    (17179869184, 30148767320) (Tr.node (17179869184, 29605041834) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29885896532) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30586593120) (Tr.node (17179869184, 29683379631) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30035487982) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 32656977342) (Tr.node (17179869184, 30333945411) (Tr.node (17179869184,
    29610328244) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29999979706) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30893890756) (Tr.node (17179869184, 29779253662)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30106618563) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46068 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35218977712) (Tr.node (17179869184, 31117528619) (Tr.node
    (17179869184, 30148573930) (Tr.node (17179869184, 29604934723) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29884649153) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30586582628) (Tr.node (17179869184, 29682877976) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30035458931) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 32656928727) (Tr.node (17179869184, 30333943042) (Tr.node (17179869184,
    29610297644) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29999849965) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30893230619) (Tr.node (17179869184, 29779234760)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30106103762) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46081 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35217072541) (Tr.node (17179869184, 31117521239) (Tr.node
    (17179869184, 30148283817) (Tr.node (17179869184, 29604847455) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29883402215) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30586512233) (Tr.node (17179869184, 29682430720) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30035402028) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 32656880203) (Tr.node (17179869184, 30333937305) (Tr.node (17179869184,
    29610253469) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29999758833) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30892887627) (Tr.node (17179869184, 29779226098)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30105699079) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46094 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35215174261) (Tr.node (17179869184, 31117513869) (Tr.node
    (17179869184, 30147993864) (Tr.node (17179869184, 29604760210) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29882155716) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30586441893) (Tr.node (17179869184, 29681983598) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30035345151) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 32656831770) (Tr.node (17179869184, 30333931571) (Tr.node (17179869184,
    29610209306) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29999667737) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30892544963) (Tr.node (17179869184, 29779217438)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30105294592) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46107 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35206001234) (Tr.node (17179869184, 31117447127) (Tr.node
    (17179869184, 30147704071) (Tr.node (17179869184, 29604672987) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29880794398) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30586431373) (Tr.node (17179869184, 29681482426) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30035288297) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 32656671888) (Tr.node (17179869184, 30333925841) (Tr.node (17179869184,
    29610178725) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29999538179) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30891887422) (Tr.node (17179869184, 29779215067)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30104986810) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46120 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35204100250) (Tr.node (17179869184, 31117439850) (Tr.node
    (17179869184, 30147510963) (Tr.node (17179869184, 29604603549) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29879548738) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30586361207) (Tr.node (17179869184, 29680981403) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30035194422) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 32656624145) (Tr.node (17179869184, 30333923502) (Tr.node (17179869184,
    29610159231) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29999363441) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30891545161) (Tr.node (17179869184, 29779215048)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30104679176) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46133 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35202206068) (Tr.node (17179869184, 31117373501) (Tr.node
    (17179869184, 30147317962) (Tr.node (17179869184, 29604516376) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29878413526) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30586350678) (Tr.node (17179869184, 29680423318) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30035054333) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 32656465780) (Tr.node (17179869184, 30333893822) (Tr.node (17179869184,
    29610148335) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29999188770) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30891415846) (Tr.node (17179869184, 29779213452)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30104275374) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46146 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35200318638) (Tr.node (17179869184, 31117307235) (Tr.node
    (17179869184, 30147125066) (Tr.node (17179869184, 29604429226) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29877278714) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30586340158) (Tr.node (17179869184, 29679865399) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30034914304) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 32656307711) (Tr.node (17179869184, 30333864161) (Tr.node (17179869184,
    29610137442) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29999014166) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30891286653) (Tr.node (17179869184, 29779211857)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30103871767) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46159 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35191380678) (Tr.node (17179869184, 31116948674) (Tr.node
    (17179869184, 30147009067) (Tr.node (17179869184, 29604359834) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29876249078) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30586329645) (Tr.node (17179869184, 29679247413) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30034718944) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 32655287570) (Tr.node (17179869184, 30333861811) (Tr.node (17179869184,
    29610126552) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29998884760) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30890945871) (Tr.node (17179869184, 29779204767)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30103359151) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46172 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35170275862) (Tr.node (17179869184, 31116066353) (Tr.node
    (17179869184, 30146893132) (Tr.node (17179869184, 29604306170) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29875219804) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30586259890) (Tr.node (17179869184, 29678566329) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30034579014) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 32652662568) (Tr.node (17179869184, 30333832216) (Tr.node (17179869184,
    29610115665) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29998793767) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30890605414) (Tr.node (17179869184, 29779188274)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30102955884) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46185 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35131996631) (Tr.node (17179869184, 31115708181) (Tr.node
    (17179869184, 30146834534) (Tr.node (17179869184, 29604266211) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29874086265) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30586249368) (Tr.node (17179869184, 29677948693) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30034439143) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 32650042432) (Tr.node (17179869184, 30333829860) (Tr.node (17179869184,
    29610096209) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29998664477) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30889954046) (Tr.node (17179869184, 29779158473)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30102552811) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46198 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35093851950) (Tr.node (17179869184, 31115350458) (Tr.node
    (17179869184, 30146775969) (Tr.node (17179869184, 29604226262) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29872953124) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30586238854) (Tr.node (17179869184, 29677331241) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30034299333) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 32647427143) (Tr.node (17179869184, 30333827507) (Tr.node (17179869184,
    29610076758) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29998535237) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30889303298) (Tr.node (17179869184, 29779128683)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30102149931) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46211 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35033795181) (Tr.node (17179869184, 31115283506) (Tr.node
    (17179869184, 30146755299) (Tr.node (17179869184, 29604197989) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29871924864) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30586235425) (Tr.node (17179869184, 29676713973) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30034205615) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 32646407725) (Tr.node (17179869184, 30333821925) (Tr.node (17179869184,
    29610065876) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29998361064) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30888653167) (Tr.node (17179869184, 29779081702)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30101638470) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46224 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34947079704) (Tr.node (17179869184, 31114927186) (Tr.node
    (17179869184, 30146753215) (Tr.node (17179869184, 29604169723) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29870996324) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30586187279) (Tr.node (17179869184, 29676156946) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30034148773) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 32643805683) (Tr.node (17179869184, 30333816347) (Tr.node (17179869184,
    29610061089) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29998135310) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30887594671) (Tr.node (17179869184, 29779013649)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30101005609) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46237 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34887356024) (Tr.node (17179869184, 31114054355) (Tr.node
    (17179869184, 30146732584) (Tr.node (17179869184, 29604141465) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29869968822) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30586042853) (Tr.node (17179869184, 29675657035) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30034055152) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 32638902624) (Tr.node (17179869184, 30333814013) (Tr.node (17179869184,
    29610059927) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29997961254) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30886945432) (Tr.node (17179869184, 29778920646)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30100373053) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46250 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34827839359) (Tr.node (17179869184, 31113182615) (Tr.node
    (17179869184, 30146711963) (Tr.node (17179869184, 29604113213) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29868941680) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30585898538) (Tr.node (17179869184, 29675157272) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30033961572) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 32634008570) (Tr.node (17179869184, 30333811680) (Tr.node (17179869184,
    29610058766) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29997787264) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30886296807) (Tr.node (17179869184, 29778827673)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30099740801) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46251 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch44586 tailBranch46250

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46263 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34768528279) (Tr.node (17179869184, 31112311962) (Tr.node
    (17179869184, 30146691354) (Tr.node (17179869184, 29604094606) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29867810715) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30585850394) (Tr.node (17179869184, 29674711473) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30033904775) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 32626114751) (Tr.node (17179869184, 30333806136) (Tr.node (17179869184,
    29610058765) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29997658193) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30885956881) (Tr.node (17179869184, 29778734730)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30099230157) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46264 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch44599 tailBranch46263

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46276 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34683304980) (Tr.node (17179869184, 31110703336) (Tr.node
    (17179869184, 30146633137) (Tr.node (17179869184, 29604066372) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29866680147) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30585802288) (Tr.node (17179869184, 29674265806) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30033875606) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 32614522438) (Tr.node (17179869184, 30333803814) (Tr.node (17179869184,
    29610058764) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29997484356) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30885617277) (Tr.node (17179869184, 29778613007)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30098828046) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46277 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch44612 tailBranch46276

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46289 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34624319530) (Tr.node (17179869184, 31108134659) (Tr.node
    (17179869184, 30146574951) (Tr.node (17179869184, 29604038146) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29865440912) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30585798773) (Tr.node (17179869184, 29673870962) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30033864932) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 32606651331) (Tr.node (17179869184, 30333774683) (Tr.node (17179869184,
    29610057466) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29997355368) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30885486848) (Tr.node (17179869184, 29778458652)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30098521432) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46290 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch44625 tailBranch46289

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46302 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34565535739) (Tr.node (17179869184, 31105569175) (Tr.node
    (17179869184, 30146516797) (Tr.node (17179869184, 29604009926) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29864202112) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30585795261) (Tr.node (17179869184, 29673476236) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30033854263) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 32598794574) (Tr.node (17179869184, 30333745571) (Tr.node (17179869184,
    29610056167) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29997226430) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30885356543) (Tr.node (17179869184, 29778304346)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30098214965) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46303 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch44638 tailBranch46302

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46315 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34481375321) (Tr.node (17179869184, 31103964435) (Tr.node
    (17179869184, 30146496187) (Tr.node (17179869184, 29603970099) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29862963746) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30585785189) (Tr.node (17179869184, 29673030998) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30033852972) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 32590952115) (Tr.node (17179869184, 30333716477) (Tr.node (17179869184,
    29610051120) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29997097542) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30885018383) (Tr.node (17179869184, 29778182721)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30097990919) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46316 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch44651 tailBranch46315

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46328 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34397500677) (Tr.node (17179869184, 31103094534) (Tr.node
    (17179869184, 30146494063) (Tr.node (17179869184, 29603916678) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29861834650) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30585717726) (Tr.node (17179869184, 29672585892) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30033842318) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 32583123902) (Tr.node (17179869184, 30333714139) (Tr.node (17179869184,
    29610049822) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29997006741) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30884680542) (Tr.node (17179869184, 29778089876)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30097836351) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46329 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch44664 tailBranch46328

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46341 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34339156900) (Tr.node (17179869184, 31101494812) (Tr.node
    (17179869184, 30146473491) (Tr.node (17179869184, 29603863270) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29860809707) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30585707646) (Tr.node (17179869184, 29672191488) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30033841027) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 32571665895) (Tr.node (17179869184, 30333711802) (Tr.node (17179869184,
    29610044779) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29996877967) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30884038858) (Tr.node (17179869184, 29778021916)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30097738353) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46342 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch44677 tailBranch46341

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46354 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34281009897) (Tr.node (17179869184, 31099897069) (Tr.node
    (17179869184, 30146452930) (Tr.node (17179869184, 29603809876) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29859785122) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30585697573) (Tr.node (17179869184, 29671797201) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30033839736) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 32560228626) (Tr.node (17179869184, 30333709466) (Tr.node (17179869184,
    29610039738) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29996749244) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30883397777) (Tr.node (17179869184, 29777953977)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30097640403) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46355 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch44690 tailBranch46354

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46367 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34223058347) (Tr.node (17179869184, 31099028862) (Tr.node
    (17179869184, 30146395063) (Tr.node (17179869184, 29603740919) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29858657286) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30585694145) (Tr.node (17179869184, 29671352522) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30033838759) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 32544505313) (Tr.node (17179869184, 30333704065) (Tr.node (17179869184,
    29610034698) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29996620569) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30882357859) (Tr.node (17179869184, 29777861239)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30097586114) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46368 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch44703 tailBranch46367

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46380 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34185628575) (Tr.node (17179869184, 31098161726) (Tr.node
    (17179869184, 30146281078) (Tr.node (17179869184, 29603654423) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29857633383) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30585684112) (Tr.node (17179869184, 29670958454) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30033837471) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 32523834505) (Tr.node (17179869184, 30333701740) (Tr.node (17179869184,
    29610029660) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29996447414) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30880824122) (Tr.node (17179869184, 29777768530)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30097488281) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46381 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch44716 tailBranch46380

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46393 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34164160668) (Tr.node (17179869184, 31097801257) (Tr.node
    (17179869184, 30146223248) (Tr.node (17179869184, 29603585498) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29856708323) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30585674086) (Tr.node (17179869184, 29670611914) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30033836497) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 32508159466) (Tr.node (17179869184, 30333672914) (Tr.node (17179869184,
    29610024622) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29996223229) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30879785734) (Tr.node (17179869184, 29777700642)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30097434027) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46394 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch44729 tailBranch46393

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46406 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34142764203) (Tr.node (17179869184, 31097441232) (Tr.node
    (17179869184, 30146165449) (Tr.node (17179869184, 29603516591) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29855783586) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30585664067) (Tr.node (17179869184, 29670265476) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30033835523) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 32492512595) (Tr.node (17179869184, 30333644106) (Tr.node (17179869184,
    29610019587) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29995999129) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30878748318) (Tr.node (17179869184, 29777632776)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30097379798) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46407 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch44742 tailBranch46406

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46419 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34132789985) (Tr.node (17179869184, 31096578801) (Tr.node
    (17179869184, 30146144869) (Tr.node (17179869184, 29603463247) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29854760827) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30585654057) (Tr.node (17179869184, 29669963461) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30033834549) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 32481142545) (Tr.node (17179869184, 30333559414) (Tr.node (17179869184,
    29610018287) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29995717511) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30877219895) (Tr.node (17179869184, 29777540174)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30097356344) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46420 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch44755 tailBranch46419

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46432 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34129898425) (Tr.node (17179869184, 31096219176) (Tr.node
    (17179869184, 30146142696) (Tr.node (17179869184, 29603394379) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29853738425) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30585587496) (Tr.node (17179869184, 29669702798) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30033833576) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 32469792853) (Tr.node (17179869184, 30333389540) (Tr.node (17179869184,
    29610016987) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29995371862) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30875106814) (Tr.node (17179869184, 29777419018)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30097350942) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46433 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch44768 tailBranch46432

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46445 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34129834759) (Tr.node (17179869184, 31095359607) (Tr.node
    (17179869184, 30146140183) (Tr.node (17179869184, 29603325529) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29852814591) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30585577477) (Tr.node (17179869184, 29669442212) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30033823950) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 32454246221) (Tr.node (17179869184, 30333105298) (Tr.node (17179869184,
    29610011958) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29995090436) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30872995704) (Tr.node (17179869184, 29777326466)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30097327522) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46446 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch44781 tailBranch46445

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46458 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34129771302) (Tr.node (17179869184, 31094501092) (Tr.node
    (17179869184, 30146137671) (Tr.node (17179869184, 29603256697) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29851891078) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30585567465) (Tr.node (17179869184, 29669181704) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30033814328) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 32438727327) (Tr.node (17179869184, 30332821236) (Tr.node (17179869184,
    29610006931) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29994809118) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30870886563) (Tr.node (17179869184, 29777233944)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30097304114) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46459 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch44794 tailBranch46458

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46471 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34128379716) (Tr.node (17179869184, 31092932085) (Tr.node
    (17179869184, 30146116158) (Tr.node (17179869184, 29603170390) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29850869817) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30585501177) (Tr.node (17179869184, 29668880084) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30033813352) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 32427424472) (Tr.node (17179869184, 30332651557) (Tr.node (17179869184,
    29609995751) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29994585344) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30869362333) (Tr.node (17179869184, 29777166150)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30097280716) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46472 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch44807 tailBranch46471

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46484 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34126992671) (Tr.node (17179869184, 31090442499) (Tr.node
    (17179869184, 30146113644) (Tr.node (17179869184, 29603064643) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29849946916) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30585329257) (Tr.node (17179869184, 29668619718) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30033803744) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 32411968779) (Tr.node (17179869184, 30332367934) (Tr.node (17179869184,
    29609975999) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29994361656) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30867257704) (Tr.node (17179869184, 29777119236)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30097226749) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46485 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch44820 tailBranch46484

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch46497 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34126934406) (Tr.node (17179869184, 31087955951) (Tr.node
    (17179869184, 30146092170) (Tr.node (17179869184, 29602978375) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29849117331) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30585157466) (Tr.node (17179869184, 29668318290) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30033776601) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 32400699222) (Tr.node (17179869184, 30332084490) (Tr.node (17179869184,
    29609964823) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29994080708) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30865155031) (Tr.node (17179869184, 29777072336)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30097203362) .nil .nil) .nil)))

end TernaryGoldbach.MinorArcs.G2TailNum
