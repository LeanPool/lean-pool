/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Trie029
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Trie030
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Trie031
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Trie032
public import LeanPool.TernaryGoldbach.MinorArcs.T2Kernel

/-! # Shared branches of the rounded tail weights -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.G2TailNum

open TernaryGoldbach.MinorArcs.T2K (Tr)

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31124973956)`. -/
def tailBranch117713 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31124973956) (Tr.node (17179869184, 30160773788) (Tr.node (17179869184,
    29606101128) (Tr.node (17179869184, 29450048268) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503726189) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29927991057) (Tr.node (17179869184, 29473288501) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29546433243) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408320021) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch117714 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117713 tailBranch110033

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35389976171)`. -/
def tailBranch117715 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35389976171) tailBranch113874 tailBranch117714

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44964004112)`. -/
def tailBranch117716 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44964004112) tailBranch117715 tailBranch115795

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 62495028173)`. -/
def tailBranch117717 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 62495028173) tailBranch117716 tailBranch116756

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31124765731)`. -/
def tailBranch117728 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31124765731) (Tr.node (17179869184, 30160477359) (Tr.node (17179869184,
    29606082443) (Tr.node (17179869184, 29450046136) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503725834) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29926946192) (Tr.node (17179869184, 29473239859) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29546327212) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408307445) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch117729 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117728 tailBranch110048

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35370558798)`. -/
def tailBranch117730 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35370558798) tailBranch113889 tailBranch117729

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44932049338)`. -/
def tailBranch117731 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44932049338) tailBranch117730 tailBranch115810

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 61919658134)`. -/
def tailBranch117732 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 61919658134) tailBranch117731 tailBranch116771

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31124758684)`. -/
def tailBranch117743 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31124758684) (Tr.node (17179869184, 30160181097) (Tr.node (17179869184,
    29606053889) (Tr.node (17179869184, 29450042887) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503724553) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29925793627) (Tr.node (17179869184, 29473196925) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29546205961) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408296812) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch117744 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117743 tailBranch110063

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35328489401)`. -/
def tailBranch117745 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35328489401) tailBranch113904 tailBranch117744

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44780367088)`. -/
def tailBranch117746 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44780367088) tailBranch117745 tailBranch115825

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 61356934621)`. -/
def tailBranch117747 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 61356934621) tailBranch117746 tailBranch116786

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31124751646)`. -/
def tailBranch117758 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31124751646) (Tr.node (17179869184, 30159985687) (Tr.node (17179869184,
    29606025344) (Tr.node (17179869184, 29450040756) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503721770) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29924749471) (Tr.node (17179869184, 29473153998) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29546068475) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408287960) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch117759 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117758 tailBranch110078

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35309157917)`. -/
def tailBranch117760 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35309157917) tailBranch113919 tailBranch117759

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44424736831)`. -/
def tailBranch117761 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44424736831) tailBranch117760 tailBranch115840

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 61356199286)`. -/
def tailBranch117762 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 61356199286) tailBranch117761 tailBranch116801

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31124545152)`. -/
def tailBranch117773 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31124545152) (Tr.node (17179869184, 30159790387) (Tr.node (17179869184,
    29605984859) (Tr.node (17179869184, 29450039507) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503716910) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29923705688) (Tr.node (17179869184, 29473105378) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29545913743) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408280725) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch117774 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117773 tailBranch110093

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35303752979)`. -/
def tailBranch117775 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35303752979) tailBranch113934 tailBranch117774

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44274327414)`. -/
def tailBranch117776 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44274327414) tailBranch117775 tailBranch115855

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 60840684598)`. -/
def tailBranch117777 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 60840684598) tailBranch117776 tailBranch116816

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31124338933)`. -/
def tailBranch117788 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31124338933) (Tr.node (17179869184, 30159595197) (Tr.node (17179869184,
    29605944385) (Tr.node (17179869184, 29450038258) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503712051) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29922662278) (Tr.node (17179869184, 29473056766) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29545759043) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408273490) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch117789 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117788 tailBranch110108

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35298370515)`. -/
def tailBranch117790 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35298370515) tailBranch113949 tailBranch117789

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44125254987)`. -/
def tailBranch117791 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44125254987) tailBranch117790 tailBranch115870

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 60335799840)`. -/
def tailBranch117792 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 60335799840) tailBranch117791 tailBranch116831

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31124331758)`. -/
def tailBranch117803 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31124331758) (Tr.node (17179869184, 30159299789) (Tr.node (17179869184,
    29605903922) (Tr.node (17179869184, 29450037010) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503709269) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29921511478) (Tr.node (17179869184, 29473008160) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29545586093) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408264641) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch117804 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117803 tailBranch110123

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35298293179)`. -/
def tailBranch117805 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35298293179) tailBranch113964 tailBranch117804

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 43783261201)`. -/
def tailBranch117806 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 43783261201) tailBranch117805 tailBranch115885

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 59841115476)`. -/
def tailBranch117807 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 59841115476) tailBranch117806 tailBranch116846

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31124126528)`. -/
def tailBranch117818 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31124126528) (Tr.node (17179869184, 30158883621) (Tr.node (17179869184,
    29605875398) (Tr.node (17179869184, 29450036409) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503707987) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29920248110) (Tr.node (17179869184, 29472965255) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29545413179) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408255794) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch117819 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117818 tailBranch110138

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35298216161)`. -/
def tailBranch117820 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35298216161) tailBranch113979 tailBranch117819

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 43174824277)`. -/
def tailBranch117821 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 43174824277) tailBranch117820 tailBranch115900

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 59356227488)`. -/
def tailBranch117822 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 59356227488) tailBranch117821 tailBranch116861

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31124119289)`. -/
def tailBranch117833 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31124119289) (Tr.node (17179869184, 30158588483) (Tr.node (17179869184,
    29605856725) (Tr.node (17179869184, 29450036222) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503706706) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29918867011) (Tr.node (17179869184, 29472916664) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29545240300) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408245170) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch117834 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117833 tailBranch110153

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35298139460)`. -/
def tailBranch117835 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35298139460) tailBranch113994 tailBranch117834

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 42836764224)`. -/
def tailBranch117836 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 42836764224) tailBranch117835 tailBranch115915

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 59355307223)`. -/
def tailBranch117837 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 59355307223) tailBranch117836 tailBranch116876

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31124112060)`. -/
def tailBranch117848 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31124112060) (Tr.node (17179869184, 30158293511) (Tr.node (17179869184,
    29605838058) (Tr.node (17179869184, 29450036034) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503705425) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29917486403) (Tr.node (17179869184, 29472868081) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29545067457) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408234547) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch117849 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117848 tailBranch110168

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35298063073)`. -/
def tailBranch117850 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35298063073) tailBranch114009 tailBranch117849

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 42501606009)`. -/
def tailBranch117851 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 42501606009) tailBranch117850 tailBranch115930

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 59354404487)`. -/
def tailBranch117852 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 59354404487) tailBranch117851 tailBranch116891

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31123908520)`. -/
def tailBranch117863 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31123908520) (Tr.node (17179869184, 30158098617) (Tr.node (17179869184,
    29605827156) (Tr.node (17179869184, 29450035847) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503704144) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29916224305) (Tr.node (17179869184, 29472825193) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29544875379) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408225702) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch117864 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117863 tailBranch110183

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35297986997)`. -/
def tailBranch117865 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35297986997) tailBranch114024 tailBranch117864

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 42169300240)`. -/
def tailBranch117866 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 42169300240) tailBranch117865 tailBranch115945

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 58929135870)`. -/
def tailBranch117867 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 58929135870) tailBranch117866 tailBranch116906

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31123901227)`. -/
def tailBranch117878 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31123901227) (Tr.node (17179869184, 30157903832) (Tr.node (17179869184,
    29605808501) (Tr.node (17179869184, 29450035839) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503703788) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29914844725) (Tr.node (17179869184, 29472787645) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29544702603) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408216857) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch117879 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117878 tailBranch110198

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35295096646)`. -/
def tailBranch117880 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35295096646) tailBranch114039 tailBranch117879

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 42020150900)`. -/
def tailBranch117881 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 42020150900) tailBranch117880 tailBranch115960

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 58511670788)`. -/
def tailBranch117882 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 58511670788) tailBranch117881 tailBranch116921

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31123698656)`. -/
def tailBranch117893 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31123698656) (Tr.node (17179869184, 30157609479) (Tr.node (17179869184,
    29605797603) (Tr.node (17179869184, 29450035776) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503702508) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29913583484) (Tr.node (17179869184, 29472750102) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29544510609) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408209627) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch117894 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117893 tailBranch110213

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35295025506)`. -/
def tailBranch117895 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35295025506) tailBranch114054 tailBranch117894

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41980504147)`. -/
def tailBranch117896 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41980504147) tailBranch117895 tailBranch115975

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 58509024506)`. -/
def tailBranch117897 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 58509024506) tailBranch117896 tailBranch116936

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31123496351)`. -/
def tailBranch117908 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31123496351) (Tr.node (17179869184, 30157315292) (Tr.node (17179869184,
    29605786708) (Tr.node (17179869184, 29450035713) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503701228) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29912322692) (Tr.node (17179869184, 29472712565) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29544318653) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408202398) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch117909 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117908 tailBranch110228

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35294954652)`. -/
def tailBranch117910 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35294954652) tailBranch114069 tailBranch117909

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41941186417)`. -/
def tailBranch117911 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41941186417) tailBranch117910 tailBranch115990

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 58506425063)`. -/
def tailBranch117912 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 58506425063) tailBranch117911 tailBranch116951

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31122835720)`. -/
def tailBranch117923 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31122835720) (Tr.node (17179869184, 30157120734) (Tr.node (17179869184,
    29605768071) (Tr.node (17179869184, 29450035650) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503698452) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29911062350) (Tr.node (17179869184, 29472680008) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29544106483) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408193557) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch117924 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117923 tailBranch110243

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35290090666)`. -/
def tailBranch117925 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35290090666) tailBranch114084 tailBranch117924

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41902192292)`. -/
def tailBranch117926 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41902192292) tailBranch117925 tailBranch116005

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 58248709796)`. -/
def tailBranch117927 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 58248709796) tailBranch117926 tailBranch116966

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31121455452)`. -/
def tailBranch117938 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31121455452) (Tr.node (17179869184, 30156826937) (Tr.node (17179869184,
    29605749440) (Tr.node (17179869184, 29450035642) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503693608) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29909684861) (Tr.node (17179869184, 29472642483) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29543914602) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408184717) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch117939 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117938 tailBranch110258

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35285246096)`. -/
def tailBranch117940 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35285246096) tailBranch114099 tailBranch117939

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41901868767)`. -/
def tailBranch117941 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41901868767) tailBranch117940 tailBranch116020

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 57152162210)`. -/
def tailBranch117942 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 57152162210) tailBranch117941 tailBranch116981

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31120795780)`. -/
def tailBranch117953 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31120795780) (Tr.node (17179869184, 30156413668) (Tr.node (17179869184,
    29605721014) (Tr.node (17179869184, 29450035579) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503686126) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29908425374) (Tr.node (17179869184, 29472599637) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29543702523) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408175878) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch117954 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117953 tailBranch110273

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35285167704)`. -/
def tailBranch117955 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35285167704) tailBranch114114 tailBranch117954

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41876718170)`. -/
def tailBranch117956 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41876718170) tailBranch117955 tailBranch116035

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 56893903635)`. -/
def tailBranch117957 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 56893903635) tailBranch117956 tailBranch116996

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31120136971)`. -/
def tailBranch117968 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31120136971) (Tr.node (17179869184, 30156000630) (Tr.node (17179869184,
    29605692595) (Tr.node (17179869184, 29450035516) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503678645) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29907166335) (Tr.node (17179869184, 29472556798) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29543490488) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408167040) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch117969 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117968 tailBranch110288

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35285089622)`. -/
def tailBranch117970 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35285089622) tailBranch114129 tailBranch117969

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41851769587)`. -/
def tailBranch117971 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41851769587) tailBranch117970 tailBranch116050

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 56639913992)`. -/
def tailBranch117972 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 56639913992) tailBranch117971 tailBranch117011

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31119479023)`. -/
def tailBranch117983 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31119479023) (Tr.node (17179869184, 30155448115) (Tr.node (17179869184,
    29605673973) (Tr.node (17179869184, 29450035165) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503667957) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29906019857) (Tr.node (17179869184, 29472513964) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29543298718) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408158203) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch117984 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117983 tailBranch110303

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35280368197)`. -/
def tailBranch117985 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35280368197) tailBranch114144 tailBranch117984

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41827019801)`. -/
def tailBranch117986 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41827019801) tailBranch117985 tailBranch116065

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 56639893876)`. -/
def tailBranch117987 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 56639893876) tailBranch117986 tailBranch117026

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31119275751)`. -/
def tailBranch117998 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31119275751) (Tr.node (17179869184, 30154736060) (Tr.node (17179869184,
    29605645572) (Tr.node (17179869184, 29450035103) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503657271) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29904980595) (Tr.node (17179869184, 29472465464) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29543086774) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408150978) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch117999 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117998 tailBranch110318

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35263953968)`. -/
def tailBranch118000 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35263953968) tailBranch114159 tailBranch117999

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41802465666)`. -/
def tailBranch118001 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41802465666) tailBranch118000 tailBranch116080

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 56401969326)`. -/
def tailBranch118002 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 56401969326) tailBranch118001 tailBranch117041

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31119267377)`. -/
def tailBranch118013 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31119267377) (Tr.node (17179869184, 30154024402) (Tr.node (17179869184,
    29605626958) (Tr.node (17179869184, 29450035040) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503646587) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29904043217) (Tr.node (17179869184, 29472410945) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29542853656) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408143754) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35259237548)`. -/
def tailBranch118014 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35259237548) tailBranch118013 tailBranch110333

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118015 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118014 tailBranch114174

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118016 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116095 tailBranch118015

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118017 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117056 tailBranch118016

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31119259013)`. -/
def tailBranch118028 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31119259013) (Tr.node (17179869184, 30153313142) (Tr.node (17179869184,
    29605608349) (Tr.node (17179869184, 29450034977) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503635905) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29903106172) (Tr.node (17179869184, 29472356435) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29542620586) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408136530) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35254539516)`. -/
def tailBranch118029 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35254539516) tailBranch118028 tailBranch110348

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118030 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118029 tailBranch114189

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118031 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116110 tailBranch118030

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118032 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117071 tailBranch118031

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31119057372)`. -/
def tailBranch118043 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31119057372) (Tr.node (17179869184, 30152761609) (Tr.node (17179869184,
    29605597460) (Tr.node (17179869184, 29450034627) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503621450) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29902169460) (Tr.node (17179869184, 29472307953) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29542408764) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408130755) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35254441362)`. -/
def tailBranch118044 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35254441362) tailBranch118043 tailBranch110363

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118045 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118044 tailBranch114204

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118046 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116125 tailBranch118045

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118047 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117086 tailBranch118046

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31119048945)`. -/
def tailBranch118058 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31119048945) (Tr.node (17179869184, 30152349376) (Tr.node (17179869184,
    29605578863) (Tr.node (17179869184, 29450034276) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503610770) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29901329174) (Tr.node (17179869184, 29472265146) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29542217167) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408123533) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35252110978)`. -/
def tailBranch118059 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35252110978) tailBranch118058 tailBranch110378

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118060 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118059 tailBranch114219

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118061 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116140 tailBranch118060

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118062 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117101 tailBranch118061

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31118978974)`. -/
def tailBranch118073 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31118978974) (Tr.node (17179869184, 30152056080) (Tr.node (17179869184,
    29605560271) (Tr.node (17179869184, 29450034214) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503603295) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29900393162) (Tr.node (17179869184, 29472216680) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29542005436) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408117759) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35252017954)`. -/
def tailBranch118074 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35252017954) tailBranch118073 tailBranch110393

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118075 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118074 tailBranch114234

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118076 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116155 tailBranch118075

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118077 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117116 tailBranch118076

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31118909093)`. -/
def tailBranch118088 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31118909093) (Tr.node (17179869184, 30151762947) (Tr.node (17179869184,
    29605541683) (Tr.node (17179869184, 29450034151) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503595821) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29899457480) (Tr.node (17179869184, 29472168221) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29541793749) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408111986) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35251925288)`. -/
def tailBranch118089 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35251925288) tailBranch118088 tailBranch110408

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118090 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118089 tailBranch114249

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118091 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116170 tailBranch118090

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118092 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117131 tailBranch118091

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31118900866)`. -/
def tailBranch118103 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31118900866) (Tr.node (17179869184, 30151568355) (Tr.node (17179869184,
    29605530801) (Tr.node (17179869184, 29450034143) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503590979) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29898421055) (Tr.node (17179869184, 29472113754) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29541582105) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408107498) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35251832976)`. -/
def tailBranch118104 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35251832976) tailBranch118103 tailBranch110423

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118105 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118104 tailBranch114264

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118106 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116185 tailBranch118105

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118107 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117146 tailBranch118106

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31118892650)`. -/
def tailBranch118118 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31118892650) (Tr.node (17179869184, 30151275608) (Tr.node (17179869184,
    29605512225) (Tr.node (17179869184, 29450034134) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503583508) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29897278812) (Tr.node (17179869184, 29472052931) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29541390653) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408101726) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35247420600)`. -/
def tailBranch118119 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35247420600) tailBranch118118 tailBranch110438

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118120 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118119 tailBranch114279

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118121 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116200 tailBranch118120

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118122 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117161 tailBranch118121

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31118884445)`. -/
def tailBranch118133 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31118884445) (Tr.node (17179869184, 30151081183) (Tr.node (17179869184,
    29605483918) (Tr.node (17179869184, 29450034126) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503576039) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29896243084) (Tr.node (17179869184, 29471985404) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29541218373) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408095955) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35247324813)`. -/
def tailBranch118134 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35247324813) tailBranch118133 tailBranch110453

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118135 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118134 tailBranch114294

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118136 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116215 tailBranch118135

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118137 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117176 tailBranch118136

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31118876251)`. -/
def tailBranch118148 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31118876251) (Tr.node (17179869184, 30150886866) (Tr.node (17179869184,
    29605455619) (Tr.node (17179869184, 29450034118) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503568570) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29895207723) (Tr.node (17179869184, 29471917886) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29541046128) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408090185) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35247229388)`. -/
def tailBranch118149 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35247229388) tailBranch118148 tailBranch110468

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118150 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118149 tailBranch114309

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118151 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116230 tailBranch118150

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118152 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117191 tailBranch118151

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118153 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117672 tailBranch118152

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31118680348)`. -/
def tailBranch118163 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31118680348) (Tr.node (17179869184, 30150594727) (Tr.node (17179869184,
    29605437053) (Tr.node (17179869184, 29450034055) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503557907) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29894172728) (Tr.node (17179869184, 29471850378) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29540854802) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408085699) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35242922819)`. -/
def tailBranch118164 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35242922819) tailBranch118163 tailBranch110483

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118165 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118164 tailBranch114324

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118166 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116245 tailBranch118165

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118167 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117206 tailBranch118166

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118168 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117687 tailBranch118167

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31118672092)`. -/
def tailBranch118178 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31118672092) (Tr.node (17179869184, 30150185034) (Tr.node (17179869184,
    29605418492) (Tr.node (17179869184, 29450033706) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503543485) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29893138100) (Tr.node (17179869184, 29471789587) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29540643401) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408082335) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35242823985)`. -/
def tailBranch118179 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35242823985) tailBranch118178 tailBranch110498

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118180 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118179 tailBranch114339

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118181 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116260 tailBranch118180

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118182 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117221 tailBranch118181

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118183 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117702 tailBranch118182

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31118604500)`. -/
def tailBranch118193 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31118604500) (Tr.node (17179869184, 30149893160) (Tr.node (17179869184,
    29605390220) (Tr.node (17179869184, 29450033357) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503532825) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29892204491) (Tr.node (17179869184, 29471722099) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29540432043) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408079933) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35238576729)`. -/
def tailBranch118194 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35238576729) tailBranch118193 tailBranch110513

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118195 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118194 tailBranch114354

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118196 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116275 tailBranch118195

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118197 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117236 tailBranch118196

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118198 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117717 tailBranch118197

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31118536994)`. -/
def tailBranch118208 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31118536994) (Tr.node (17179869184, 30149601447) (Tr.node (17179869184,
    29605361956) (Tr.node (17179869184, 29450033008) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503522167) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29891271214) (Tr.node (17179869184, 29471654622) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29540220729) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408077531) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35234345292)`. -/
def tailBranch118209 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35234345292) tailBranch118208 tailBranch110528

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118210 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118209 tailBranch114369

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118211 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116290 tailBranch118210

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118212 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117251 tailBranch118211

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118213 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117732 tailBranch118212

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31118165998)`. -/
def tailBranch118223 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31118165998) (Tr.node (17179869184, 30149309896) (Tr.node (17179869184,
    29605321957) (Tr.node (17179869184, 29450032140) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503507753) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29890237755) (Tr.node (17179869184, 29471587153) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29540029548) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408075130) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35234239300)`. -/
def tailBranch118224 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35234239300) tailBranch118223 tailBranch110543

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118225 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118224 tailBranch114384

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118226 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116305 tailBranch118225

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118227 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117266 tailBranch118226

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118228 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117747 tailBranch118227

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31118098433)`. -/
def tailBranch118238 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31118098433) (Tr.node (17179869184, 30149115932) (Tr.node (17179869184,
    29605268199) (Tr.node (17179869184, 29450031273) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503489019) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29889099085) (Tr.node (17179869184, 29471526395) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29539838406) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408073527) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35234133699)`. -/
def tailBranch118239 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35234133699) tailBranch118238 tailBranch110558

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118240 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118239 tailBranch114399

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118241 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116320 tailBranch118240

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118242 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117281 tailBranch118241

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118243 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117762 tailBranch118242

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31118030954)`. -/
def tailBranch118253 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31118030954) (Tr.node (17179869184, 30148999664) (Tr.node (17179869184,
    29605198662) (Tr.node (17179869184, 29450029657) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503465401) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29888066320) (Tr.node (17179869184, 29471471994) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29539666374) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408071925) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35232217635)`. -/
def tailBranch118254 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35232217635) tailBranch118253 tailBranch110573

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118255 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118254 tailBranch114414

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118256 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116335 tailBranch118255

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118257 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117296 tailBranch118256

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 67016459577)`. -/
def tailBranch118258 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 67016459577) tailBranch117777 tailBranch118257

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31117963561)`. -/
def tailBranch118268 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31117963561) (Tr.node (17179869184, 30148883460) (Tr.node (17179869184,
    29605129142) (Tr.node (17179869184, 29450028040) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503441786) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29887033919) (Tr.node (17179869184, 29471417600) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29539494377) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408070323) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35230308601)`. -/
def tailBranch118269 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35230308601) tailBranch118268 tailBranch110588

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118270 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118269 tailBranch114429

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118271 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116350 tailBranch118270

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118272 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117311 tailBranch118271

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 60507100976)`. -/
def tailBranch118273 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 60507100976) tailBranch117792 tailBranch118272

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31117596070)`. -/
def tailBranch118283 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31117596070) (Tr.node (17179869184, 30148767320) (Tr.node (17179869184,
    29605041834) (Tr.node (17179869184, 29450025443) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503423060) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29885896532) (Tr.node (17179869184, 29471363215) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29539303360) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408067923) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35220889824)`. -/
def tailBranch118284 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35220889824) tailBranch118283 tailBranch110603

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118285 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118284 tailBranch114444

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118286 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116365 tailBranch118285

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118287 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117326 tailBranch118286

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 60500995781)`. -/
def tailBranch118288 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 60500995781) tailBranch117807 tailBranch118287

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31117528619)`. -/
def tailBranch118298 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31117528619) (Tr.node (17179869184, 30148573930) (Tr.node (17179869184,
    29604934723) (Tr.node (17179869184, 29450021635) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503408654) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29884649153) (Tr.node (17179869184, 29471308837) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29539092335) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408065523) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35218977712)`. -/
def tailBranch118299 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35218977712) tailBranch118298 tailBranch110618

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118300 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118299 tailBranch114459

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118301 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116380 tailBranch118300

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118302 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117341 tailBranch118301

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 60495220763)`. -/
def tailBranch118303 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 60495220763) tailBranch117822 tailBranch118302

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31117521239)`. -/
def tailBranch118313 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31117521239) (Tr.node (17179869184, 30148283817) (Tr.node (17179869184,
    29604847455) (Tr.node (17179869184, 29450016385) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503389935) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29883402215) (Tr.node (17179869184, 29471260458) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29538860313) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408063921) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35217072541)`. -/
def tailBranch118314 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35217072541) tailBranch118313 tailBranch110633

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118315 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118314 tailBranch114474

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118316 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116395 tailBranch118315

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118317 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117356 tailBranch118316

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 56655513447)`. -/
def tailBranch118318 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 56655513447) tailBranch117837 tailBranch118317

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31117513869)`. -/
def tailBranch118328 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31117513869) (Tr.node (17179869184, 30147993864) (Tr.node (17179869184,
    29604760210) (Tr.node (17179869184, 29450011135) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503371219) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29882155716) (Tr.node (17179869184, 29471212086) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29538628340) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408062320) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35215174261)`. -/
def tailBranch118329 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35215174261) tailBranch118328 tailBranch110648

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118330 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118329 tailBranch114489

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118331 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116410 tailBranch118330

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118332 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117371 tailBranch118331

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 53003185156)`. -/
def tailBranch118333 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 53003185156) tailBranch117852 tailBranch118332

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31117447127)`. -/
def tailBranch118343 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31117447127) (Tr.node (17179869184, 30147704071) (Tr.node (17179869184,
    29604672987) (Tr.node (17179869184, 29450007328) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503356819) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29880794398) (Tr.node (17179869184, 29471169359) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29538374392) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408059921) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35206001234)`. -/
def tailBranch118344 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35206001234) tailBranch118343 tailBranch110663

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118345 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118344 tailBranch114504

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118346 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116425 tailBranch118345

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118347 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117386 tailBranch118346

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 52990200922)`. -/
def tailBranch118348 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 52990200922) tailBranch117867 tailBranch118347

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31117439850)`. -/
def tailBranch118358 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31117439850) (Tr.node (17179869184, 30147510963) (Tr.node (17179869184,
    29604603549) (Tr.node (17179869184, 29450002079) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503346169) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29879548738) (Tr.node (17179869184, 29471131926) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29538142509) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408057522) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35204100250)`. -/
def tailBranch118359 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35204100250) tailBranch118358 tailBranch110678

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118360 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118359 tailBranch114519

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118361 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116440 tailBranch118360

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118362 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117401 tailBranch118361

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 50669042356)`. -/
def tailBranch118363 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 50669042356) tailBranch117882 tailBranch118362

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31117373501)`. -/
def tailBranch118373 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31117373501) (Tr.node (17179869184, 30147317962) (Tr.node (17179869184,
    29604516376) (Tr.node (17179869184, 29449995160) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503338704) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29878413526) (Tr.node (17179869184, 29471089212) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29537910673) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408054166) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35202206068)`. -/
def tailBranch118374 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35202206068) tailBranch118373 tailBranch110693

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118375 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118374 tailBranch114534

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118376 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116455 tailBranch118375

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118377 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117416 tailBranch118376

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 50667487166)`. -/
def tailBranch118378 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 50667487166) tailBranch117897 tailBranch118377

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31117307235)`. -/
def tailBranch118388 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31117307235) (Tr.node (17179869184, 30147125066) (Tr.node (17179869184,
    29604429226) (Tr.node (17179869184, 29449988241) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503331240) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29877278714) (Tr.node (17179869184, 29471046505) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29537678884) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408050810) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35200318638)`. -/
def tailBranch118389 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35200318638) tailBranch118388 tailBranch110708

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118390 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118389 tailBranch114549

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118391 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116470 tailBranch118390

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118392 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117431 tailBranch118391

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 50665995471)`. -/
def tailBranch118393 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 50665995471) tailBranch117912 tailBranch118392

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 109908892417)`. -/
def tailBranch118394 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 109908892417) tailBranch118393 tailBranch118153

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31116948674)`. -/
def tailBranch118403 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31116948674) (Tr.node (17179869184, 30147009067) (Tr.node (17179869184,
    29604359834) (Tr.node (17179869184, 29449982994) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503323777) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29876249078) (Tr.node (17179869184, 29471009086) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29537468132) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408048411) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35191380678)`. -/
def tailBranch118404 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35191380678) tailBranch118403 tailBranch110723

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118405 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118404 tailBranch114564

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118406 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116485 tailBranch118405

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118407 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117446 tailBranch118406

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 50664562289)`. -/
def tailBranch118408 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 50664562289) tailBranch117927 tailBranch118407

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 109630761389)`. -/
def tailBranch118409 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 109630761389) tailBranch118408 tailBranch118168

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31116066353)`. -/
def tailBranch118418 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31116066353) (Tr.node (17179869184, 30146893132) (Tr.node (17179869184,
    29604306170) (Tr.node (17179869184, 29449976078) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503318932) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29875219804) (Tr.node (17179869184, 29470976606) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29537236442) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408045056) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35170275862)`. -/
def tailBranch118419 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35170275862) tailBranch118418 tailBranch110738

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118420 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118419 tailBranch114579

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118421 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116500 tailBranch118420

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118422 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117461 tailBranch118421

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 49133022635)`. -/
def tailBranch118423 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 49133022635) tailBranch117942 tailBranch118422

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 86923850639)`. -/
def tailBranch118424 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 86923850639) tailBranch118423 tailBranch118183

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31115708181)`. -/
def tailBranch118433 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31115708181) (Tr.node (17179869184, 30146834534) (Tr.node (17179869184,
    29604266211) (Tr.node (17179869184, 29449967261) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503314088) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29874086265) (Tr.node (17179869184, 29470944130) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29536982834) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408042659) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35131996631)`. -/
def tailBranch118434 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35131996631) tailBranch118433 tailBranch110753

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118435 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118434 tailBranch114594

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118436 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116515 tailBranch118435

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118437 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117476 tailBranch118436

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 47657187841)`. -/
def tailBranch118438 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 47657187841) tailBranch117957 tailBranch118437

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 86923376067)`. -/
def tailBranch118439 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 86923376067) tailBranch118438 tailBranch118198

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31115350458)`. -/
def tailBranch118448 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31115350458) (Tr.node (17179869184, 30146775969) (Tr.node (17179869184,
    29604226262) (Tr.node (17179869184, 29449958445) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503309245) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29872953124) (Tr.node (17179869184, 29470911659) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29536729278) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408040261) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35093851950)`. -/
def tailBranch118449 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35093851950) tailBranch118448 tailBranch110768

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118450 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118449 tailBranch114609

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118451 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116530 tailBranch118450

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118452 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117491 tailBranch118451

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 46233147546)`. -/
def tailBranch118453 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 46233147546) tailBranch117972 tailBranch118452

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 86922939503)`. -/
def tailBranch118454 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 86922939503) tailBranch118453 tailBranch118213

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31115283506)`. -/
def tailBranch118463 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31115283506) (Tr.node (17179869184, 30146755299) (Tr.node (17179869184,
    29604197989) (Tr.node (17179869184, 29449949630) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503306454) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29871924864) (Tr.node (17179869184, 29470883772) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29536497722) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408036907) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35033795181)`. -/
def tailBranch118464 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35033795181) tailBranch118463 tailBranch110783

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118465 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118464 tailBranch114624

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118466 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116545 tailBranch118465

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118467 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117506 tailBranch118466

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 46225086814)`. -/
def tailBranch118468 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 46225086814) tailBranch117987 tailBranch118467

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 74016607389)`. -/
def tailBranch118469 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 74016607389) tailBranch118468 tailBranch118228

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31114927186)`. -/
def tailBranch118478 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31114927186) (Tr.node (17179869184, 30146753215) (Tr.node (17179869184,
    29604169723) (Tr.node (17179869184, 29449938686) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503301613) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29870996324) (Tr.node (17179869184, 29470860121) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29536244273) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408032437) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34947079704)`. -/
def tailBranch118479 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34947079704) tailBranch118478 tailBranch110798

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118480 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118479 tailBranch114639

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118481 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116560 tailBranch118480

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118482 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117521 tailBranch118481

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 45338791172)`. -/
def tailBranch118483 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 45338791172) tailBranch118002 tailBranch118482

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 73946059550)`. -/
def tailBranch118484 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 73946059550) tailBranch118483 tailBranch118243

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31114054355)`. -/
def tailBranch118493 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31114054355) (Tr.node (17179869184, 30146732584) (Tr.node (17179869184,
    29604141465) (Tr.node (17179869184, 29449929873) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503298823) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29869968822) (Tr.node (17179869184, 29470840355) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29536012807) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408027967) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34887356024)`. -/
def tailBranch118494 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34887356024) tailBranch118493 tailBranch110813

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118495 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118494 tailBranch114654

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118496 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116575 tailBranch118495

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 41702404677)`. -/
def tailBranch118497 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 41702404677) tailBranch117536 tailBranch118496

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118498 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118497 tailBranch118017

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118499 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118258 tailBranch118498

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31113182615)`. -/
def tailBranch118508 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31113182615) (Tr.node (17179869184, 30146711963) (Tr.node (17179869184,
    29604113213) (Tr.node (17179869184, 29449921062) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503296034) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29868941680) (Tr.node (17179869184, 29470820592) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29535781389) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408023498) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34827839359)`. -/
def tailBranch118509 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34827839359) tailBranch118508 tailBranch110828

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118510 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118509 tailBranch114669

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118511 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116590 tailBranch118510

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 38177924936)`. -/
def tailBranch118512 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 38177924936) tailBranch117551 tailBranch118511

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118513 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118512 tailBranch118032

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118514 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118273 tailBranch118513

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118515 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118394 tailBranch118514

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31112311962)`. -/
def tailBranch118523 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31112311962) (Tr.node (17179869184, 30146691354) (Tr.node (17179869184,
    29604094606) (Tr.node (17179869184, 29449914149) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503294733) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29867810715) (Tr.node (17179869184, 29470796953) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29535528105) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408019029) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34768528279)`. -/
def tailBranch118524 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34768528279) tailBranch118523 tailBranch110843

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118525 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118524 tailBranch114684

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118526 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116605 tailBranch118525

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 37264160492)`. -/
def tailBranch118527 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 37264160492) tailBranch117566 tailBranch118526

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118528 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118527 tailBranch118047

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118529 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118288 tailBranch118528

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118530 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118409 tailBranch118529

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31110703336)`. -/
def tailBranch118538 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31110703336) (Tr.node (17179869184, 30146633137) (Tr.node (17179869184,
    29604066372) (Tr.node (17179869184, 29449905340) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503293432) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29866680147) (Tr.node (17179869184, 29470769090) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29535296776) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408015677) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34683304980)`. -/
def tailBranch118539 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34683304980) tailBranch118538 tailBranch110858

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118540 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118539 tailBranch114699

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118541 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116620 tailBranch118540

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 37256474546)`. -/
def tailBranch118542 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 37256474546) tailBranch117581 tailBranch118541

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118543 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118542 tailBranch118062

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118544 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118303 tailBranch118543

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118545 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118424 tailBranch118544

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31108134659)`. -/
def tailBranch118553 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31108134659) (Tr.node (17179869184, 30146574951) (Tr.node (17179869184,
    29604038146) (Tr.node (17179869184, 29449898429) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503290645) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29865440912) (Tr.node (17179869184, 29470736660) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29535086400) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408013280) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34624319530)`. -/
def tailBranch118554 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34624319530) tailBranch118553 tailBranch110873

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118555 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118554 tailBranch114714

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118556 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116635 tailBranch118555

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 36721125082)`. -/
def tailBranch118557 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 36721125082) tailBranch117596 tailBranch118556

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118558 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118557 tailBranch118077

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118559 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118318 tailBranch118558

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(68719476736, 188312024189)`. -/
def tailBranch118560 : Tr (ℕ × ℕ) :=
  Tr.node (68719476736, 188312024189) tailBranch118439 tailBranch118559

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31105569175)`. -/
def tailBranch118568 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31105569175) (Tr.node (17179869184, 30146516797) (Tr.node (17179869184,
    29604009926) (Tr.node (17179869184, 29449891519) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503287858) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29864202112) (Tr.node (17179869184, 29470704235) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29534876066) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408010884) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34565535739)`. -/
def tailBranch118569 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34565535739) tailBranch118568 tailBranch110888

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118570 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118569 tailBranch114729

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118571 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116650 tailBranch118570

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 36200444588)`. -/
def tailBranch118572 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 36200444588) tailBranch117611 tailBranch118571

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118573 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118572 tailBranch118092

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118574 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118333 tailBranch118573

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(68719476736, 98112967458)`. -/
def tailBranch118575 : Tr (ℕ × ℕ) :=
  Tr.node (68719476736, 98112967458) tailBranch118454 tailBranch118574

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118576 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118575 tailBranch118515

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31103964435)`. -/
def tailBranch118583 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31103964435) (Tr.node (17179869184, 30146496187) (Tr.node (17179869184,
    29603970099) (Tr.node (17179869184, 29449882714) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503285071) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29862963746) (Tr.node (17179869184, 29470666897) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29534665775) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408007533) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34481375321)`. -/
def tailBranch118584 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34481375321) tailBranch118583 tailBranch110903

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118585 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118584 tailBranch114744

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118586 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116665 tailBranch118585

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 36198758414)`. -/
def tailBranch118587 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 36198758414) tailBranch117626 tailBranch118586

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118588 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118587 tailBranch118107

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118589 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118348 tailBranch118588

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(68719476736, 95165047638)`. -/
def tailBranch118590 : Tr (ℕ × ℕ) :=
  Tr.node (68719476736, 95165047638) tailBranch118469 tailBranch118589

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(274877906944, 444918075802)`. -/
def tailBranch118591 : Tr (ℕ × ℕ) :=
  Tr.node (274877906944, 444918075802) tailBranch118590 tailBranch118530

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31103094534)`. -/
def tailBranch118598 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31103094534) (Tr.node (17179869184, 30146494063) (Tr.node (17179869184,
    29603916678) (Tr.node (17179869184, 29449873910) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503283771) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29861834650) (Tr.node (17179869184, 29470629566) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29534434649) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408005137) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34397500677)`. -/
def tailBranch118599 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34397500677) tailBranch118598 tailBranch110918

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118600 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118599 tailBranch114759

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118601 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116680 tailBranch118600

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 35732226025)`. -/
def tailBranch118602 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 35732226025) tailBranch117641 tailBranch118601

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118603 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118602 tailBranch118122

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118604 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118363 tailBranch118603

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 110572313052)`. -/
def tailBranch118605 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 110572313052) tailBranch118484 tailBranch118604

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(137438953472, 152299416690)`. -/
def tailBranch118606 : Tr (ℕ × ℕ) :=
  Tr.node (137438953472, 152299416690) tailBranch118605 tailBranch118545

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(549755813888, 1483286220167)`. -/
def tailBranch118607 : Tr (ℕ × ℕ) :=
  Tr.node (549755813888, 1483286220167) tailBranch118606 tailBranch118576

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31101494812)`. -/
def tailBranch118613 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31101494812) (Tr.node (17179869184, 30146473491) (Tr.node (17179869184,
    29603863270) (Tr.node (17179869184, 29449865106) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503280986) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29860809707) (Tr.node (17179869184, 29470586979) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29534224440) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408003536) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34339156900)`. -/
def tailBranch118614 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34339156900) tailBranch118613 tailBranch110933

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118615 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118614 tailBranch114774

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118616 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116695 tailBranch118615

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 67708721175)`. -/
def tailBranch118617 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 67708721175) tailBranch117656 tailBranch118616

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118618 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118617 tailBranch118137

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 110219816452)`. -/
def tailBranch118619 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 110219816452) tailBranch118378 tailBranch118618

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118620 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118619 tailBranch118499

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118621 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118560 tailBranch118620

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118622 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118591 tailBranch118621

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch118623 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118607 tailBranch118622

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31099897069)`. -/
def tailBranch118628 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31099897069) (Tr.node (17179869184, 30146452930) (Tr.node (17179869184,
    29603809876) (Tr.node (17179869184, 29449856304) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503278201) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29859785122) (Tr.node (17179869184, 29470544399) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29534014273) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408001936) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34281009897)`. -/
def tailBranch118629 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34281009897) tailBranch118628 tailBranch110948

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31099028862)`. -/
def tailBranch118643 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31099028862) (Tr.node (17179869184, 30146395063) (Tr.node (17179869184,
    29603740919) (Tr.node (17179869184, 29449849398) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503275417) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29858657286) (Tr.node (17179869184, 29470507082) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29533804150) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408000971) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34223058347)`. -/
def tailBranch118644 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34223058347) tailBranch118643 tailBranch110963

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31098161726)`. -/
def tailBranch118658 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31098161726) (Tr.node (17179869184, 30146281078) (Tr.node (17179869184,
    29603654423) (Tr.node (17179869184, 29449844157) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503270591) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29857633383) (Tr.node (17179869184, 29470474680) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29533613928) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29408000481) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34185628575)`. -/
def tailBranch118659 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34185628575) tailBranch118658 tailBranch110978

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31097801257)`. -/
def tailBranch118673 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31097801257) (Tr.node (17179869184, 30146223248) (Tr.node (17179869184,
    29603585498) (Tr.node (17179869184, 29449840352) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503265766) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29856708323) (Tr.node (17179869184, 29470437374) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29533403894) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407999516) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34164160668)`. -/
def tailBranch118674 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34164160668) tailBranch118673 tailBranch110993

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31097441232)`. -/
def tailBranch118688 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31097441232) (Tr.node (17179869184, 30146165449) (Tr.node (17179869184,
    29603516591) (Tr.node (17179869184, 29449836547) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503260941) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29855783586) (Tr.node (17179869184, 29470400074) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29533193904) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407998551) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34142764203)`. -/
def tailBranch118689 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34142764203) tailBranch118688 tailBranch111008

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31096578801)`. -/
def tailBranch118703 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31096578801) (Tr.node (17179869184, 30146144869) (Tr.node (17179869184,
    29603463247) (Tr.node (17179869184, 29449833948) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503258158) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29854760827) (Tr.node (17179869184, 29470362779) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29533003790) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407996952) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34132789985)`. -/
def tailBranch118704 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34132789985) tailBranch118703 tailBranch111023

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31096219176)`. -/
def tailBranch118718 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31096219176) (Tr.node (17179869184, 30146142696) (Tr.node (17179869184,
    29603394379) (Tr.node (17179869184, 29449830145) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503256857) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29853738425) (Tr.node (17179869184, 29470325489) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29532832558) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407994559) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34129898425)`. -/
def tailBranch118719 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34129898425) tailBranch118718 tailBranch111038

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31095359607)`. -/
def tailBranch118733 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31095359607) (Tr.node (17179869184, 30146140183) (Tr.node (17179869184,
    29603325529) (Tr.node (17179869184, 29449826342) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503256482) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29852814591) (Tr.node (17179869184, 29470282957) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29532642526) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407992960) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34129834759)`. -/
def tailBranch118734 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34129834759) tailBranch118733 tailBranch111053

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31094501092)`. -/
def tailBranch118748 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31094501092) (Tr.node (17179869184, 30146137671) (Tr.node (17179869184,
    29603256697) (Tr.node (17179869184, 29449822539) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503256107) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29851891078) (Tr.node (17179869184, 29470240431) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29532452533) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407991362) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34129771302)`. -/
def tailBranch118749 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34129771302) tailBranch118748 tailBranch111068

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31092932085)`. -/
def tailBranch118763 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31092932085) (Tr.node (17179869184, 30146116158) (Tr.node (17179869184,
    29603170390) (Tr.node (17179869184, 29449819942) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503256099) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29850869817) (Tr.node (17179869184, 29470192322) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29532262578) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407989763) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34128379716)`. -/
def tailBranch118764 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34128379716) tailBranch118763 tailBranch111083

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31090442499)`. -/
def tailBranch118778 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31090442499) (Tr.node (17179869184, 30146113644) (Tr.node (17179869184,
    29603064643) (Tr.node (17179869184, 29449817344) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503255904) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29849946916) (Tr.node (17179869184, 29470144219) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29532072662) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407987372) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34126992671)`. -/
def tailBranch118779 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34126992671) tailBranch118778 tailBranch111098

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31087955951)`. -/
def tailBranch118793 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31087955951) (Tr.node (17179869184, 30146092170) (Tr.node (17179869184,
    29602978375) (Tr.node (17179869184, 29449814747) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503255897) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29849117331) (Tr.node (17179869184, 29470090191) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29531862999) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407985774) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34126934406)`. -/
def tailBranch118794 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34126934406) tailBranch118793 tailBranch111113

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31085472433)`. -/
def tailBranch118808 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31085472433) (Tr.node (17179869184, 30146070707) (Tr.node (17179869184,
    29602892130) (Tr.node (17179869184, 29449812150) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503255890) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29848288036) (Tr.node (17179869184, 29470036171) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29531653379) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407984176) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34126876329)`. -/
def tailBranch118809 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34126876329) tailBranch118808 tailBranch111128

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31083908093)`. -/
def tailBranch118823 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31083908093) (Tr.node (17179869184, 30146049256) (Tr.node (17179869184,
    29602823365) (Tr.node (17179869184, 29449810528) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503255694) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29847546965) (Tr.node (17179869184, 29469975886) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29531463570) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407983211) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34125524077)`. -/
def tailBranch118824 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34125524077) tailBranch118823 tailBranch111143

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31083049979)`. -/
def tailBranch118838 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31083049979) (Tr.node (17179869184, 30146046732) (Tr.node (17179869184,
    29602770095) (Tr.node (17179869184, 29449809653) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503254757) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29846889101) (Tr.node (17179869184, 29469915610) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29531254039) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407981613) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34125468526)`. -/
def tailBranch118839 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34125468526) tailBranch118838 tailBranch111158

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31082686683)`. -/
def tailBranch118853 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31082686683) (Tr.node (17179869184, 30146044628) (Tr.node (17179869184,
    29602701370) (Tr.node (17179869184, 29449809295) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503254561) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29846231466) (Tr.node (17179869184, 29469848729) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29531064305) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407980649) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34122827026)`. -/
def tailBranch118854 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34122827026) tailBranch118853 tailBranch111173

end TernaryGoldbach.MinorArcs.G2TailNum
