/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Trie027
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Trie028
public import LeanPool.TernaryGoldbach.MinorArcs.T2Kernel

/-! # Shared branches of the rounded tail weights -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.G2TailNum

open TernaryGoldbach.MinorArcs.T2K (Tr)

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 36007840313)`. -/
def tailBranch109885 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 36007840313) tailBranch106073 tailBranch109884

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 47068293000)`. -/
def tailBranch109886 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 47068293000) tailBranch109885 tailBranch107965

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109898 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30593491986) (Tr.node (17179869184, 29715021647) (Tr.node
    (17179869184, 29456114940) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524153282) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30038671836) (Tr.node
    (17179869184, 29496844626) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29558137368) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29435173385) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109899 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31129914470) (Tr.node (17179869184, 30164249407) (Tr.node
    (17179869184, 29606184242) (Tr.node (17179869184, 29450058504) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503732875) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29935357797) (Tr.node (17179869184, 29473826861) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29547158572) .nil .nil) .nil))) tailBranch109898

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35829168689)`. -/
def tailBranch109900 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35829168689) tailBranch106087 tailBranch109899

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 46495564660)`. -/
def tailBranch109901 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 46495564660) tailBranch109900 tailBranch107980

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109913 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30593430040) (Tr.node (17179869184, 29714259880) (Tr.node
    (17179869184, 29456100778) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524147374) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30038466893) (Tr.node
    (17179869184, 29496741639) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29558122943) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29435101706) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109914 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31129908475) (Tr.node (17179869184, 30163684518) (Tr.node
    (17179869184, 29606179043) (Tr.node (17179869184, 29450058318) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503730460) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29934690591) (Tr.node (17179869184, 29473765662) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29547092044) .nil .nil) .nil))) tailBranch109913

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35705756599)`. -/
def tailBranch109915 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35705756599) tailBranch106101 tailBranch109914

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45928592482)`. -/
def tailBranch109916 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45928592482) tailBranch109915 tailBranch107995

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109928 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30593368144) (Tr.node (17179869184, 29713498344) (Tr.node
    (17179869184, 29456086617) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524141467) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30038262040) (Tr.node
    (17179869184, 29496638669) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29558108522) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29435030035) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109929 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31129902488) (Tr.node (17179869184, 30163119949) (Tr.node
    (17179869184, 29606173845) (Tr.node (17179869184, 29450058131) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503728044) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29934023625) (Tr.node (17179869184, 29473704472) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29547025530) .nil .nil) .nil))) tailBranch109928

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35582884607)`. -/
def tailBranch109930 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35582884607) tailBranch106115 tailBranch109929

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45367261911)`. -/
def tailBranch109931 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45367261911) tailBranch109930 tailBranch108010

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109943 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30593362259) (Tr.node (17179869184, 29712805614) (Tr.node
    (17179869184, 29456069460) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524132184) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30038057277) (Tr.node
    (17179869184, 29496525866) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29558094104) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29434963561) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109944 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31129695072) (Tr.node (17179869184, 30162699669) (Tr.node
    (17179869184, 29606162927) (Tr.node (17179869184, 29450057530) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503727012) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29933269632) (Tr.node (17179869184, 29473643291) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29546946819) .nil .nil) .nil))) tailBranch109943

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35504360313)`. -/
def tailBranch109945 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35504360313) tailBranch106129 tailBranch109944

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45108774239)`. -/
def tailBranch109946 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45108774239) tailBranch109945 tailBranch108025

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109958 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30593353216) (Tr.node (17179869184, 29712178394) (Tr.node
    (17179869184, 29456052306) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524122903) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30037911166) (Tr.node
    (17179869184, 29496422926) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29558085409) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29434891908) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109959 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31129002071) (Tr.node (17179869184, 30162402297) (Tr.node
    (17179869184, 29606157731) (Tr.node (17179869184, 29450056281) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503726783) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29932515910) (Tr.node (17179869184, 29473575336) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29546880331) .nil .nil) .nil))) tailBranch109958

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35460041032)`. -/
def tailBranch109960 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35460041032) tailBranch106143 tailBranch109959

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45034626924)`. -/
def tailBranch109961 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45034626924) tailBranch109960 tailBranch108040

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109973 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30593282128) (Tr.node (17179869184, 29711551365) (Tr.node
    (17179869184, 29456035154) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524116998) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30037706610) (Tr.node
    (17179869184, 29496320003) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29558071000) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29434825449) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109974 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31127541622) (Tr.node (17179869184, 30161982568) (Tr.node
    (17179869184, 29606146821) (Tr.node (17179869184, 29450055031) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503726779) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29931669961) (Tr.node (17179869184, 29473514172) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29546801655) .nil .nil) .nil))) tailBranch109973

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35440040791)`. -/
def tailBranch109975 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35440040791) tailBranch106157 tailBranch109974

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45032967219)`. -/
def tailBranch109976 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45032967219) tailBranch109975 tailBranch108055

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109988 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30593211097) (Tr.node (17179869184, 29710924525) (Tr.node
    (17179869184, 29456018005) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524111095) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30037502144) (Tr.node
    (17179869184, 29496217095) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29558056593) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29434758998) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch109989 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31126083136) (Tr.node (17179869184, 30161563077) (Tr.node
    (17179869184, 29606135914) (Tr.node (17179869184, 29450053782) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503726776) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29930824316) (Tr.node (17179869184, 29473453016) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29546722995) .nil .nil) .nil))) tailBranch109988

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35420126572)`. -/
def tailBranch109990 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35420126572) tailBranch106171 tailBranch109989

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45031323397)`. -/
def tailBranch109991 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45031323397) tailBranch109990 tailBranch108070

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110003 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30593019629) (Tr.node (17179869184, 29710232694) (Tr.node
    (17179869184, 29455997576) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524101820) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30037356179) (Tr.node
    (17179869184, 29496123590) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29558042190) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29434692555) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110004 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31125391244) (Tr.node (17179869184, 30161266082) (Tr.node
    (17179869184, 29606130719) (Tr.node (17179869184, 29450051649) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503726547) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29929978973) (Tr.node (17179869184, 29473391870) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29546631136) .nil .nil) .nil))) tailBranch110003

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35414789905)`. -/
def tailBranch110005 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35414789905) tailBranch106185 tailBranch110004

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44997704789)`. -/
def tailBranch110006 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44997704789) tailBranch110005 tailBranch108085

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110018 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30592948638) (Tr.node (17179869184, 29709472709) (Tr.node
    (17179869184, 29455973582) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524088417) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30037258840) (Tr.node
    (17179869184, 29496020716) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29558020648) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29434631108) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110019 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31125182461) (Tr.node (17179869184, 30161070384) (Tr.node
    (17179869184, 29606119819) (Tr.node (17179869184, 29450050400) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503726544) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29929036295) (Tr.node (17179869184, 29473337151) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29546539295) .nil .nil) .nil))) tailBranch110018

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35409475997)`. -/
def tailBranch110020 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35409475997) tailBranch106199 tailBranch110019

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44996256144)`. -/
def tailBranch110021 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44996256144) tailBranch110020 tailBranch108100

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110033 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30592939502) (Tr.node (17179869184, 29708781276) (Tr.node
    (17179869184, 29455945737) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524075016) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30037113025) (Tr.node
    (17179869184, 29495908029) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29558006250) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29434569668) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110034 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31124973956) (Tr.node (17179869184, 30160773788) (Tr.node
    (17179869184, 29606101128) (Tr.node (17179869184, 29450048268) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503726189) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29927991057) (Tr.node (17179869184, 29473288501) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29546433243) .nil .nil) .nil))) tailBranch110033

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35389976171)`. -/
def tailBranch110035 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35389976171) tailBranch106213 tailBranch110034

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44964004112)`. -/
def tailBranch110036 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44964004112) tailBranch110035 tailBranch108115

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110048 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30592930373) (Tr.node (17179869184, 29708090053) (Tr.node
    (17179869184, 29455917896) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524061618) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30036967274) (Tr.node
    (17179869184, 29495795360) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29557991855) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29434508235) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110049 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31124765731) (Tr.node (17179869184, 30160477359) (Tr.node
    (17179869184, 29606082443) (Tr.node (17179869184, 29450046136) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503725834) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29926946192) (Tr.node (17179869184, 29473239859) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29546327212) .nil .nil) .nil))) tailBranch110048

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35370558798)`. -/
def tailBranch110050 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35370558798) tailBranch106227 tailBranch110049

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44932049338)`. -/
def tailBranch110051 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44932049338) tailBranch110050 tailBranch108130

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110063 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30592859695) (Tr.node (17179869184, 29707330799) (Tr.node
    (17179869184, 29455885921) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524043340) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30036763394) (Tr.node
    (17179869184, 29495682709) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29557983166) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29434451598) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110064 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31124758684) (Tr.node (17179869184, 30160181097) (Tr.node
    (17179869184, 29606053889) (Tr.node (17179869184, 29450042887) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503724553) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29925793627) (Tr.node (17179869184, 29473196925) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29546205961) .nil .nil) .nil))) tailBranch110063

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35328489401)`. -/
def tailBranch110065 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35328489401) tailBranch106241 tailBranch110064

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44780367088)`. -/
def tailBranch110066 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44780367088) tailBranch110065 tailBranch108145

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110078 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30592669693) (Tr.node (17179869184, 29706639973) (Tr.node
    (17179869184, 29455853950) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524019428) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30036559603) (Tr.node
    (17179869184, 29495579895) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29557968780) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29434390181) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110079 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31124751646) (Tr.node (17179869184, 30159985687) (Tr.node
    (17179869184, 29606025344) (Tr.node (17179869184, 29450040756) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503721770) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29924749471) (Tr.node (17179869184, 29473153998) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29546068475) .nil .nil) .nil))) tailBranch110078

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35309157917)`. -/
def tailBranch110080 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35309157917) tailBranch106255 tailBranch110079

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44424736831)`. -/
def tailBranch110081 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44424736831) tailBranch110080 tailBranch108160

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110093 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30592302869) (Tr.node (17179869184, 29706014305) (Tr.node
    (17179869184, 29455821983) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29523989129) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30036413996) (Tr.node
    (17179869184, 29495486466) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29557954397) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29434333557) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110094 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31124545152) (Tr.node (17179869184, 30159790387) (Tr.node
    (17179869184, 29605984859) (Tr.node (17179869184, 29450039507) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503716910) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29923705688) (Tr.node (17179869184, 29473105378) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29545913743) .nil .nil) .nil))) tailBranch110093

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35303752979)`. -/
def tailBranch110095 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35303752979) tailBranch106269 tailBranch110094

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44274327414)`. -/
def tailBranch110096 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44274327414) tailBranch110095 tailBranch108175

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110108 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30591936334) (Tr.node (17179869184, 29705388825) (Tr.node
    (17179869184, 29455790020) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29523958835) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30036268454) (Tr.node
    (17179869184, 29495393052) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29557940017) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29434276941) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110109 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31124338933) (Tr.node (17179869184, 30159595197) (Tr.node
    (17179869184, 29605944385) (Tr.node (17179869184, 29450038258) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503712051) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29922662278) (Tr.node (17179869184, 29473056766) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29545759043) .nil .nil) .nil))) tailBranch110108

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35298370515)`. -/
def tailBranch110110 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35298370515) tailBranch106283 tailBranch110109

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44125254987)`. -/
def tailBranch110111 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44125254987) tailBranch110110 tailBranch108190

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110123 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30591746549) (Tr.node (17179869184, 29704825204) (Tr.node
    (17179869184, 29455753642) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29523921404) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30036171260) (Tr.node
    (17179869184, 29495308569) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29557918522) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29434220331) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110124 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31124331758) (Tr.node (17179869184, 30159299789) (Tr.node
    (17179869184, 29605903922) (Tr.node (17179869184, 29450037010) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503709269) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29921511478) (Tr.node (17179869184, 29473008160) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29545586093) .nil .nil) .nil))) tailBranch110123

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35298293179)`. -/
def tailBranch110125 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35298293179) tailBranch106297 tailBranch110124

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 43783261201)`. -/
def tailBranch110126 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 43783261201) tailBranch110125 tailBranch108205

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110138 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30591675722) (Tr.node (17179869184, 29704200121) (Tr.node
    (17179869184, 29455721687) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29523891120) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30036112659) (Tr.node
    (17179869184, 29495215186) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29557897032) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29434158944) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110139 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31124126528) (Tr.node (17179869184, 30158883621) (Tr.node
    (17179869184, 29605875398) (Tr.node (17179869184, 29450036409) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503707987) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29920248110) (Tr.node (17179869184, 29472965255) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29545413179) .nil .nil) .nil))) tailBranch110138

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35298216161)`. -/
def tailBranch110140 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35298216161) tailBranch106311 tailBranch110139

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 43174824277)`. -/
def tailBranch110141 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 43174824277) tailBranch110140 tailBranch108220

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110153 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30591486353) (Tr.node (17179869184, 29703510437) (Tr.node
    (17179869184, 29455693869) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29523853704) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30036015569) (Tr.node
    (17179869184, 29495130728) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29557867009) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29434102347) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110154 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31124119289) (Tr.node (17179869184, 30158588483) (Tr.node
    (17179869184, 29605856725) (Tr.node (17179869184, 29450036222) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503706706) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29918867011) (Tr.node (17179869184, 29472916664) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29545240300) .nil .nil) .nil))) tailBranch110153

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35298139460)`. -/
def tailBranch110155 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35298139460) tailBranch106325 tailBranch110154

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 42836764224)`. -/
def tailBranch110156 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 42836764224) tailBranch110155 tailBranch108235

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110168 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30591297133) (Tr.node (17179869184, 29702820961) (Tr.node
    (17179869184, 29455666054) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29523816295) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30035918522) (Tr.node
    (17179869184, 29495046283) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29557836994) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29434045757) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110169 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31124112060) (Tr.node (17179869184, 30158293511) (Tr.node
    (17179869184, 29605838058) (Tr.node (17179869184, 29450036034) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503705425) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29917486403) (Tr.node (17179869184, 29472868081) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29545067457) .nil .nil) .nil))) tailBranch110168

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35298063073)`. -/
def tailBranch110170 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35298063073) tailBranch106339 tailBranch110169

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 42501606009)`. -/
def tailBranch110171 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 42501606009) tailBranch110170 tailBranch108250

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 59354404487)`. -/
def tailBranch110172 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 59354404487) tailBranch110171 tailBranch109211

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110183 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30591108062) (Tr.node (17179869184, 29702063790) (Tr.node
    (17179869184, 29455642087) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29523786026) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30035859967) (Tr.node
    (17179869184, 29494952947) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29557815515) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29433993760) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110184 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31123908520) (Tr.node (17179869184, 30158098617) (Tr.node
    (17179869184, 29605827156) (Tr.node (17179869184, 29450035847) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503704144) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29916224305) (Tr.node (17179869184, 29472825193) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29544875379) .nil .nil) .nil))) tailBranch110183

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35297986997)`. -/
def tailBranch110185 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35297986997) tailBranch106353 tailBranch110184

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 42169300240)`. -/
def tailBranch110186 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 42169300240) tailBranch110185 tailBranch108265

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 58929135870)`. -/
def tailBranch110187 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 58929135870) tailBranch110186 tailBranch109226

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110198 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30591037246) (Tr.node (17179869184, 29701235799) (Tr.node
    (17179869184, 29455621681) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29523748632) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30035830212) (Tr.node
    (17179869184, 29494859625) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29557785515) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29433937184) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110199 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31123901227) (Tr.node (17179869184, 30157903832) (Tr.node
    (17179869184, 29605808501) (Tr.node (17179869184, 29450035839) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503703788) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29914844725) (Tr.node (17179869184, 29472787645) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29544702603) .nil .nil) .nil))) tailBranch110198

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35295096646)`. -/
def tailBranch110200 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35295096646) tailBranch106367 tailBranch110199

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 42020150900)`. -/
def tailBranch110201 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 42020150900) tailBranch110200 tailBranch108280

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 58511670788)`. -/
def tailBranch110202 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 58511670788) tailBranch110201 tailBranch109241

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110213 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30590848587) (Tr.node (17179869184, 29700479064) (Tr.node
    (17179869184, 29455597721) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29523703366) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30035800470) (Tr.node
    (17179869184, 29494756972) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29557764044) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29433885198) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110214 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31123698656) (Tr.node (17179869184, 30157609479) (Tr.node
    (17179869184, 29605797603) (Tr.node (17179869184, 29450035776) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503702508) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29913583484) (Tr.node (17179869184, 29472750102) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29544510609) .nil .nil) .nil))) tailBranch110213

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35295025506)`. -/
def tailBranch110215 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35295025506) tailBranch106381 tailBranch110214

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41980504147)`. -/
def tailBranch110216 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41980504147) tailBranch110215 tailBranch108295

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 58509024506)`. -/
def tailBranch110217 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 58509024506) tailBranch110216 tailBranch109256

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110228 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30590660077) (Tr.node (17179869184, 29699722556) (Tr.node
    (17179869184, 29455573764) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29523658108) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30035770741) (Tr.node
    (17179869184, 29494654336) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29557742578) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29433833219) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110229 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31123496351) (Tr.node (17179869184, 30157315292) (Tr.node
    (17179869184, 29605786708) (Tr.node (17179869184, 29450035713) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503701228) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29912322692) (Tr.node (17179869184, 29472712565) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29544318653) .nil .nil) .nil))) tailBranch110228

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35294954652)`. -/
def tailBranch110230 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35294954652) tailBranch106395 tailBranch110229

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41941186417)`. -/
def tailBranch110231 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41941186417) tailBranch110230 tailBranch108310

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 58506425063)`. -/
def tailBranch110232 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 58506425063) tailBranch110231 tailBranch109271

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110243 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30590297733) (Tr.node (17179869184, 29698966276) (Tr.node
    (17179869184, 29455553365) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29523620733) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30035760114) (Tr.node
    (17179869184, 29494561055) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29557712603) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29433776664) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110244 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31122835720) (Tr.node (17179869184, 30157120734) (Tr.node
    (17179869184, 29605768071) (Tr.node (17179869184, 29450035650) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503698452) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29911062350) (Tr.node (17179869184, 29472680008) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29544106483) .nil .nil) .nil))) tailBranch110243

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35290090666)`. -/
def tailBranch110245 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35290090666) tailBranch106409 tailBranch110244

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41902192292)`. -/
def tailBranch110246 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41902192292) tailBranch110245 tailBranch108325

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 58248709796)`. -/
def tailBranch110247 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 58248709796) tailBranch110246 tailBranch109286

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110258 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30589935674) (Tr.node (17179869184, 29698277925) (Tr.node
    (17179869184, 29455529415) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29523575493) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30035758970) (Tr.node
    (17179869184, 29494458452) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29557672707) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29433720116) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110259 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31121455452) (Tr.node (17179869184, 30156826937) (Tr.node
    (17179869184, 29605749440) (Tr.node (17179869184, 29450035642) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503693608) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29909684861) (Tr.node (17179869184, 29472642483) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29543914602) .nil .nil) .nil))) tailBranch110258

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35285246096)`. -/
def tailBranch110260 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35285246096) tailBranch106423 tailBranch110259

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41901868767)`. -/
def tailBranch110261 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41901868767) tailBranch110260 tailBranch108340

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 57152162210)`. -/
def tailBranch110262 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 57152162210) tailBranch110261 tailBranch109301

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110273 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30589573898) (Tr.node (17179869184, 29697654270) (Tr.node
    (17179869184, 29455501631) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29523521643) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30035757827) (Tr.node
    (17179869184, 29494365199) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29557632821) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29433668154) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110274 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31120795780) (Tr.node (17179869184, 30156413668) (Tr.node
    (17179869184, 29605721014) (Tr.node (17179869184, 29450035579) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503686126) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29908425374) (Tr.node (17179869184, 29472599637) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29543702523) .nil .nil) .nil))) tailBranch110273

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35285167704)`. -/
def tailBranch110275 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35285167704) tailBranch106437 tailBranch110274

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41876718170)`. -/
def tailBranch110276 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41876718170) tailBranch110275 tailBranch108355

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 56893903635)`. -/
def tailBranch110277 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 56893903635) tailBranch110276 tailBranch109316

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110288 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30589212406) (Tr.node (17179869184, 29697030802) (Tr.node
    (17179869184, 29455473851) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29523467802) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30035756685) (Tr.node
    (17179869184, 29494271960) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29557592943) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29433616199) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110289 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31120136971) (Tr.node (17179869184, 30156000630) (Tr.node
    (17179869184, 29605692595) (Tr.node (17179869184, 29450035516) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503678645) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29907166335) (Tr.node (17179869184, 29472556798) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29543490488) .nil .nil) .nil))) tailBranch110288

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35285089622)`. -/
def tailBranch110290 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35285089622) tailBranch106451 tailBranch110289

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41851769587)`. -/
def tailBranch110291 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41851769587) tailBranch110290 tailBranch108370

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 56639913992)`. -/
def tailBranch110292 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 56639913992) tailBranch110291 tailBranch109331

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110303 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30589024178) (Tr.node (17179869184, 29696407521) (Tr.node
    (17179869184, 29455441954) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29523413972) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30035755437) (Tr.node
    (17179869184, 29494169408) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29557541744) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29433568634) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110304 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31119479023) (Tr.node (17179869184, 30155448115) (Tr.node
    (17179869184, 29605673973) (Tr.node (17179869184, 29450035165) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503667957) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29906019857) (Tr.node (17179869184, 29472513964) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29543298718) .nil .nil) .nil))) tailBranch110303

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35280368197)`. -/
def tailBranch110305 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35280368197) tailBranch106465 tailBranch110304

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41827019801)`. -/
def tailBranch110306 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41827019801) tailBranch110305 tailBranch108385

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 56639893876)`. -/
def tailBranch110307 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 56639893876) tailBranch110306 tailBranch109346

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110318 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30588836097) (Tr.node (17179869184, 29695720058) (Tr.node
    (17179869184, 29455414181) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29523350791) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30035754298) (Tr.node
    (17179869184, 29494057103) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29557490558) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29433525265) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110319 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31119275751) (Tr.node (17179869184, 30154736060) (Tr.node
    (17179869184, 29605645572) (Tr.node (17179869184, 29450035103) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503657271) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29904980595) (Tr.node (17179869184, 29472465464) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29543086774) .nil .nil) .nil))) tailBranch110318

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35263953968)`. -/
def tailBranch110320 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35263953968) tailBranch106479 tailBranch110319

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41802465666)`. -/
def tailBranch110321 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41802465666) tailBranch110320 tailBranch108400

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 56401969326)`. -/
def tailBranch110322 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 56401969326) tailBranch110321 tailBranch109361

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110333 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30588764942) (Tr.node (17179869184, 29694965308) (Tr.node
    (17179869184, 29455382293) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29523287622) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30035753159) (Tr.node
    (17179869184, 29493944816) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29557450703) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29433485898) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35259237548)`. -/
def tailBranch110334 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35259237548) (Tr.node (17179869184, 31119267377) (Tr.node (17179869184,
    30154024402) (Tr.node (17179869184, 29605626958) (Tr.node (17179869184, 29450035040) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503646587) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29904043217) (Tr.node (17179869184, 29472410945) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29542853656) .nil .nil) .nil))) tailBranch110333

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110335 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch110334 tailBranch106494

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110336 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch108415 tailBranch110335

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110337 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch109376 tailBranch110336

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110348 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30588693842) (Tr.node (17179869184, 29694210785) (Tr.node
    (17179869184, 29455350410) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29523224464) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30035752020) (Tr.node
    (17179869184, 29493832545) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29557410857) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29433446535) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35254539516)`. -/
def tailBranch110349 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35254539516) (Tr.node (17179869184, 31119259013) (Tr.node (17179869184,
    30153313142) (Tr.node (17179869184, 29605608349) (Tr.node (17179869184, 29450034977) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503635905) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29903106172) (Tr.node (17179869184, 29472356435) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29542620586) .nil .nil) .nil))) tailBranch110348

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110350 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch110349 tailBranch106509

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110351 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch108430 tailBranch110350

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110352 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch109391 tailBranch110351

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110363 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30588683808) (Tr.node (17179869184, 29693523901) (Tr.node
    (17179869184, 29455318531) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29523151220) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30035741479) (Tr.node
    (17179869184, 29493730053) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29557380918) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29433410978) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35254441362)`. -/
def tailBranch110364 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35254441362) (Tr.node (17179869184, 31119057372) (Tr.node (17179869184,
    30152761609) (Tr.node (17179869184, 29605597460) (Tr.node (17179869184, 29450034627) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503621450) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29902169460) (Tr.node (17179869184, 29472307953) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29542408764) .nil .nil) .nil))) tailBranch110363

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110365 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch110364 tailBranch106524

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110366 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch108445 tailBranch110365

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110367 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch109406 tailBranch110366

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110378 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30588612888) (Tr.node (17179869184, 29692837224) (Tr.node
    (17179869184, 29455290771) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29523067146) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30035712054) (Tr.node
    (17179869184, 29493636891) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29557341093) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29433375426) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35252110978)`. -/
def tailBranch110379 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35252110978) (Tr.node (17179869184, 31119048945) (Tr.node (17179869184,
    30152349376) (Tr.node (17179869184, 29605578863) (Tr.node (17179869184, 29450034276) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503610770) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29901329174) (Tr.node (17179869184, 29472265146) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29542217167) .nil .nil) .nil))) tailBranch110378

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110380 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch110379 tailBranch106539

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110381 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch108460 tailBranch110380

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110382 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch109421 tailBranch110381

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110393 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30588602844) (Tr.node (17179869184, 29692214934) (Tr.node
    (17179869184, 29455258901) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29522993927) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30035654288) (Tr.node
    (17179869184, 29493552610) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29557289979) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29433339877) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35252017954)`. -/
def tailBranch110394 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35252017954) (Tr.node (17179869184, 31118978974) (Tr.node (17179869184,
    30152056080) (Tr.node (17179869184, 29605560271) (Tr.node (17179869184, 29450034214) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503603295) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29900393162) (Tr.node (17179869184, 29472216680) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29542005436) .nil .nil) .nil))) tailBranch110393

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110395 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch110394 tailBranch106554

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110396 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch108475 tailBranch110395

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110397 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch109436 tailBranch110396

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110408 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30588592807) (Tr.node (17179869184, 29691592831) (Tr.node
    (17179869184, 29455227035) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29522920721) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30035596548) (Tr.node
    (17179869184, 29493468342) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29557238876) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29433304333) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35251925288)`. -/
def tailBranch110409 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35251925288) (Tr.node (17179869184, 31118909093) (Tr.node (17179869184,
    30151762947) (Tr.node (17179869184, 29605541683) (Tr.node (17179869184, 29450034151) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503595821) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29899457480) (Tr.node (17179869184, 29472168221) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29541793749) .nil .nil) .nil))) tailBranch110408

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110410 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch110409 tailBranch106569

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110411 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch108490 tailBranch110410

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110412 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch109451 tailBranch110411

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110423 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30588522190) (Tr.node (17179869184, 29691031874) (Tr.node
    (17179869184, 29455199285) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29522857614) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30035567140) (Tr.node
    (17179869184, 29493392506) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29557175090) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29433264995) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35251832976)`. -/
def tailBranch110424 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35251832976) (Tr.node (17179869184, 31118900866) (Tr.node (17179869184,
    30151568355) (Tr.node (17179869184, 29605530801) (Tr.node (17179869184, 29450034143) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503590979) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29898421055) (Tr.node (17179869184, 29472113754) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29541582105) .nil .nil) .nil))) tailBranch110423

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110425 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch110424 tailBranch106584

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110426 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch108505 tailBranch110425

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110427 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch109466 tailBranch110426

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110438 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30588336395) (Tr.node (17179869184, 29690410163) (Tr.node
    (17179869184, 29455175366) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29522794518) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30035556585) (Tr.node
    (17179869184, 29493324655) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29557124008) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29433229459) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35247420600)`. -/
def tailBranch110439 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35247420600) (Tr.node (17179869184, 31118892650) (Tr.node (17179869184,
    30151275608) (Tr.node (17179869184, 29605512225) (Tr.node (17179869184, 29450034134) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503583508) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29897278812) (Tr.node (17179869184, 29472052931) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29541390653) .nil .nil) .nil))) tailBranch110438

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110440 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch110439 tailBranch106599

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110441 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch108520 tailBranch110440

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110442 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch109481 tailBranch110441

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110453 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30588150745) (Tr.node (17179869184, 29689849525) (Tr.node
    (17179869184, 29455147624) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29522721357) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30035555426) (Tr.node
    (17179869184, 29493264343) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29557084217) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29433197530) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35247324813)`. -/
def tailBranch110454 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35247324813) (Tr.node (17179869184, 31118884445) (Tr.node (17179869184,
    30151081183) (Tr.node (17179869184, 29605483918) (Tr.node (17179869184, 29450034126) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503576039) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29896243084) (Tr.node (17179869184, 29471985404) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29541218373) .nil .nil) .nil))) tailBranch110453

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110455 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch110454 tailBranch106614

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110456 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch108535 tailBranch110455

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110457 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch109496 tailBranch110456

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110468 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30587965238) (Tr.node (17179869184, 29689289055) (Tr.node
    (17179869184, 29455119886) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29522648210) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30035554267) (Tr.node
    (17179869184, 29493204040) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29557044434) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29433165605) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35247229388)`. -/
def tailBranch110469 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35247229388) (Tr.node (17179869184, 31118876251) (Tr.node (17179869184,
    30150886866) (Tr.node (17179869184, 29605455619) (Tr.node (17179869184, 29450034118) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503568570) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29895207723) (Tr.node (17179869184, 29471917886) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29541046128) .nil .nil) .nil))) tailBranch110468

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110470 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch110469 tailBranch106629

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110471 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch108550 tailBranch110470

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110472 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch109511 tailBranch110471

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110483 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30587894636) (Tr.node (17179869184, 29688667941) (Tr.node
    (17179869184, 29455095975) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29522585145) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30035553109) (Tr.node
    (17179869184, 29493136224) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29557004661) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29433130082) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35242922819)`. -/
def tailBranch110484 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35242922819) (Tr.node (17179869184, 31118680348) (Tr.node (17179869184,
    30150594727) (Tr.node (17179869184, 29605437053) (Tr.node (17179869184, 29450034055) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503557907) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29894172728) (Tr.node (17179869184, 29471850378) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29540854802) .nil .nil) .nil))) tailBranch110483

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110485 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch110484 tailBranch106644

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110486 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch108565 tailBranch110485

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110487 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch109526 tailBranch110486

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110498 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30587709527) (Tr.node (17179869184, 29687983105) (Tr.node
    (17179869184, 29455072067) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29522512027) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30035551918) (Tr.node
    (17179869184, 29493060455) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29556953634) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29433090771) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35242823985)`. -/
def tailBranch110499 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35242823985) (Tr.node (17179869184, 31118672092) (Tr.node (17179869184,
    30150185034) (Tr.node (17179869184, 29605418492) (Tr.node (17179869184, 29450033706) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503543485) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29893138100) (Tr.node (17179869184, 29471789587) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29540643401) .nil .nil) .nil))) tailBranch110498

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110500 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch110499 tailBranch106659

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110501 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch108580 tailBranch110500

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110502 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch109541 tailBranch110501

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110513 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30587638966) (Tr.node (17179869184, 29687298475) (Tr.node
    (17179869184, 29455044341) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29522448984) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30035550763) (Tr.node
    (17179869184, 29492992658) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29556889960) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29433047479) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35238576729)`. -/
def tailBranch110514 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35238576729) (Tr.node (17179869184, 31118604500) (Tr.node (17179869184,
    30149893160) (Tr.node (17179869184, 29605390220) (Tr.node (17179869184, 29450033357) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503532825) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29892204491) (Tr.node (17179869184, 29471722099) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29540432043) .nil .nil) .nil))) tailBranch110513

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110515 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch110514 tailBranch106674

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110516 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch108595 tailBranch110515

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110517 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch109556 tailBranch110516

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110528 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30587568460) (Tr.node (17179869184, 29686614049) (Tr.node
    (17179869184, 29455016619) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29522385953) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30035549608) (Tr.node
    (17179869184, 29492924872) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29556826301) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29433004193) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35234345292)`. -/
def tailBranch110529 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35234345292) (Tr.node (17179869184, 31118536994) (Tr.node (17179869184,
    30149601447) (Tr.node (17179869184, 29605361956) (Tr.node (17179869184, 29450033008) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503522167) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29891271214) (Tr.node (17179869184, 29471654622) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29540220729) .nil .nil) .nil))) tailBranch110528

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110530 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch110529 tailBranch106689

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110531 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch108610 tailBranch110530

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110532 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch109571 tailBranch110531

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110543 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30587383999) (Tr.node (17179869184, 29685862914) (Tr.node
    (17179869184, 29454992720) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29522312880) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30035539128) (Tr.node
    (17179869184, 29492857096) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29556762656) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29432964894) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35234239300)`. -/
def tailBranch110544 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35234239300) (Tr.node (17179869184, 31118165998) (Tr.node (17179869184,
    30149309896) (Tr.node (17179869184, 29605321957) (Tr.node (17179869184, 29450032140) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503507753) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29890237755) (Tr.node (17179869184, 29471587153) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29540029548) .nil .nil) .nil))) tailBranch110543

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110545 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch110544 tailBranch106704

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110546 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch108625 tailBranch110545

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110547 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch109586 tailBranch110546

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110558 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30587032118) (Tr.node (17179869184, 29685178879) (Tr.node
    (17179869184, 29454965006) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29522239820) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30035537972) (Tr.node
    (17179869184, 29492781378) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29556684985) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29432921619) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35234133699)`. -/
def tailBranch110559 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35234133699) (Tr.node (17179869184, 31118098433) (Tr.node (17179869184,
    30149115932) (Tr.node (17179869184, 29605268199) (Tr.node (17179869184, 29450031273) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503489019) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29889099085) (Tr.node (17179869184, 29471526395) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29539838406) .nil .nil) .nil))) tailBranch110558

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110560 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch110559 tailBranch106719

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110561 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch108640 tailBranch110560

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110562 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch109601 tailBranch110561

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110573 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30586847832) (Tr.node (17179869184, 29684558767) (Tr.node
    (17179869184, 29454933196) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29522166774) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30035527506) (Tr.node
    (17179869184, 29492713623) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29556621366) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29432874175) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35232217635)`. -/
def tailBranch110574 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35232217635) (Tr.node (17179869184, 31118030954) (Tr.node (17179869184,
    30148999664) (Tr.node (17179869184, 29605198662) (Tr.node (17179869184, 29450029657) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503465401) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29888066320) (Tr.node (17179869184, 29471471994) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29539666374) .nil .nil) .nil))) tailBranch110573

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110575 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch110574 tailBranch106734

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110576 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch108655 tailBranch110575

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110577 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch109616 tailBranch110576

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110588 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30586663690) (Tr.node (17179869184, 29683938840) (Tr.node
    (17179869184, 29454901389) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29522093741) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30035517045) (Tr.node
    (17179869184, 29492645878) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29556557762) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29432826738) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35230308601)`. -/
def tailBranch110589 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35230308601) (Tr.node (17179869184, 31117963561) (Tr.node (17179869184,
    30148883460) (Tr.node (17179869184, 29605129142) (Tr.node (17179869184, 29450028040) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503441786) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29887033919) (Tr.node (17179869184, 29471417600) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29539494377) .nil .nil) .nil))) tailBranch110588

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110590 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch110589 tailBranch106749

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110591 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch108670 tailBranch110590

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110592 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch109631 tailBranch110591

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110603 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30586593120) (Tr.node (17179869184, 29683379631) (Tr.node
    (17179869184, 29454865207) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29522030761) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30035487982) (Tr.node
    (17179869184, 29492578143) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29556506798) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29432774943) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35220889824)`. -/
def tailBranch110604 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35220889824) (Tr.node (17179869184, 31117596070) (Tr.node (17179869184,
    30148767320) (Tr.node (17179869184, 29605041834) (Tr.node (17179869184, 29450025443) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503423060) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29885896532) (Tr.node (17179869184, 29471363215) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29539303360) .nil .nil) .nil))) tailBranch110603

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110605 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch110604 tailBranch106764

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110606 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch108685 tailBranch110605

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110607 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch109646 tailBranch110606

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110618 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30586582628) (Tr.node (17179869184, 29682877976) (Tr.node
    (17179869184, 29454829029) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29521957757) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30035458931) (Tr.node
    (17179869184, 29492517922) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29556467070) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29432718600) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35218977712)`. -/
def tailBranch110619 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35218977712) (Tr.node (17179869184, 31117528619) (Tr.node (17179869184,
    30148573930) (Tr.node (17179869184, 29604934723) (Tr.node (17179869184, 29450021635) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503408654) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29884649153) (Tr.node (17179869184, 29471308837) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29539092335) .nil .nil) .nil))) tailBranch110618

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110620 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch110619 tailBranch106779

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110621 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch108700 tailBranch110620

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110622 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch109661 tailBranch110621

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110633 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30586512233) (Tr.node (17179869184, 29682430720) (Tr.node
    (17179869184, 29454792857) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29521894799) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30035402028) (Tr.node
    (17179869184, 29492457710) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29556416132) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29432666817) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35217072541)`. -/
def tailBranch110634 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35217072541) (Tr.node (17179869184, 31117521239) (Tr.node (17179869184,
    30148283817) (Tr.node (17179869184, 29604847455) (Tr.node (17179869184, 29450016385) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503389935) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29883402215) (Tr.node (17179869184, 29471260458) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29538860313) .nil .nil) .nil))) tailBranch110633

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110635 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch110634 tailBranch106794

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110636 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch108715 tailBranch110635

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110637 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch109676 tailBranch110636

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110648 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30586441893) (Tr.node (17179869184, 29681983598) (Tr.node
    (17179869184, 29454756689) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29521831852) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30035345151) (Tr.node
    (17179869184, 29492397507) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29556365206) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29432615040) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35215174261)`. -/
def tailBranch110649 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35215174261) (Tr.node (17179869184, 31117513869) (Tr.node (17179869184,
    30147993864) (Tr.node (17179869184, 29604760210) (Tr.node (17179869184, 29450011135) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503371219) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29882155716) (Tr.node (17179869184, 29471212086) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29538628340) .nil .nil) .nil))) tailBranch110648

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110650 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch110649 tailBranch106809

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110651 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch108730 tailBranch110650

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110652 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch109691 tailBranch110651

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 53003185156)`. -/
def tailBranch110653 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 53003185156) tailBranch110172 tailBranch110652

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110663 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30586431373) (Tr.node (17179869184, 29681482426) (Tr.node
    (17179869184, 29454715868) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29521778201) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30035288297) (Tr.node
    (17179869184, 29492329818) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29556301690) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29432563269) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35206001234)`. -/
def tailBranch110664 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35206001234) (Tr.node (17179869184, 31117447127) (Tr.node (17179869184,
    30147704071) (Tr.node (17179869184, 29604672987) (Tr.node (17179869184, 29450007328) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503356819) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29880794398) (Tr.node (17179869184, 29471169359) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29538374392) .nil .nil) .nil))) tailBranch110663

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110665 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch110664 tailBranch106824

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110666 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch108745 tailBranch110665

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110667 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch109706 tailBranch110666

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 52990200922)`. -/
def tailBranch110668 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 52990200922) tailBranch110187 tailBranch110667

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110678 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30586361207) (Tr.node (17179869184, 29680981403) (Tr.node
    (17179869184, 29454670114) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29521715280) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30035194422) (Tr.node
    (17179869184, 29492262140) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29556238188) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29432511504) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35204100250)`. -/
def tailBranch110679 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35204100250) (Tr.node (17179869184, 31117439850) (Tr.node (17179869184,
    30147510963) (Tr.node (17179869184, 29604603549) (Tr.node (17179869184, 29450002079) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503346169) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29879548738) (Tr.node (17179869184, 29471131926) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29538142509) .nil .nil) .nil))) tailBranch110678

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110680 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch110679 tailBranch106839

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110681 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch108760 tailBranch110680

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110682 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch109721 tailBranch110681

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 50669042356)`. -/
def tailBranch110683 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 50669042356) tailBranch110202 tailBranch110682

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110693 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30586350678) (Tr.node (17179869184, 29680423318) (Tr.node
    (17179869184, 29454619146) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29521661647) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30035054333) (Tr.node
    (17179869184, 29492201963) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29556174701) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29432455197) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35202206068)`. -/
def tailBranch110694 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35202206068) (Tr.node (17179869184, 31117373501) (Tr.node (17179869184,
    30147317962) (Tr.node (17179869184, 29604516376) (Tr.node (17179869184, 29449995160) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503338704) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29878413526) (Tr.node (17179869184, 29471089212) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29537910673) .nil .nil) .nil))) tailBranch110693

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110695 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch110694 tailBranch106854

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110696 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch108775 tailBranch110695

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110697 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch109736 tailBranch110696

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 50667487166)`. -/
def tailBranch110698 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 50667487166) tailBranch110217 tailBranch110697

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110708 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30586340158) (Tr.node (17179869184, 29679865399) (Tr.node
    (17179869184, 29454568186) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29521608024) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30034914304) (Tr.node
    (17179869184, 29492141796) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29556111228) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29432398897) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35200318638)`. -/
def tailBranch110709 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35200318638) (Tr.node (17179869184, 31117307235) (Tr.node (17179869184,
    30147125066) (Tr.node (17179869184, 29604429226) (Tr.node (17179869184, 29449988241) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503331240) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29877278714) (Tr.node (17179869184, 29471046505) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29537678884) .nil .nil) .nil))) tailBranch110708

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110710 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch110709 tailBranch106869

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110711 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch108790 tailBranch110710

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110712 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch109751 tailBranch110711

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 50665995471)`. -/
def tailBranch110713 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 50665995471) tailBranch110232 tailBranch110712

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110723 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30586329645) (Tr.node (17179869184, 29679247413) (Tr.node
    (17179869184, 29454522449) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29521545141) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30034718944) (Tr.node
    (17179869184, 29492081638) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29556060349) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29432337866) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35191380678)`. -/
def tailBranch110724 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35191380678) (Tr.node (17179869184, 31116948674) (Tr.node (17179869184,
    30147009067) (Tr.node (17179869184, 29604359834) (Tr.node (17179869184, 29449982994) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503323777) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29876249078) (Tr.node (17179869184, 29471009086) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29537468132) .nil .nil) .nil))) tailBranch110723

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110725 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch110724 tailBranch106884

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110726 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch108805 tailBranch110725

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110727 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch109766 tailBranch110726

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 50664562289)`. -/
def tailBranch110728 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 50664562289) tailBranch110247 tailBranch110727

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110738 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30586259890) (Tr.node (17179869184, 29678566329) (Tr.node
    (17179869184, 29454476718) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29521491536) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30034579014) (Tr.node
    (17179869184, 29492021489) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29555996908) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29432281578) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35170275862)`. -/
def tailBranch110739 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35170275862) (Tr.node (17179869184, 31116066353) (Tr.node (17179869184,
    30146893132) (Tr.node (17179869184, 29604306170) (Tr.node (17179869184, 29449976078) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503318932) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29875219804) (Tr.node (17179869184, 29470976606) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29537236442) .nil .nil) .nil))) tailBranch110738

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110740 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch110739 tailBranch106899

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110741 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch108820 tailBranch110740

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110742 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch109781 tailBranch110741

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 49133022635)`. -/
def tailBranch110743 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 49133022635) tailBranch110262 tailBranch110742

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110753 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30586249368) (Tr.node (17179869184, 29677948693) (Tr.node
    (17179869184, 29454435925) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29521428679) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30034439143) (Tr.node
    (17179869184, 29491953869) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29555946050) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29432225298) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35131996631)`. -/
def tailBranch110754 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35131996631) (Tr.node (17179869184, 31115708181) (Tr.node (17179869184,
    30146834534) (Tr.node (17179869184, 29604266211) (Tr.node (17179869184, 29449967261) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503314088) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29874086265) (Tr.node (17179869184, 29470944130) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29536982834) .nil .nil) .nil))) tailBranch110753

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110755 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch110754 tailBranch106914

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110756 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch108835 tailBranch110755

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110757 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch109796 tailBranch110756

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 47657187841)`. -/
def tailBranch110758 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 47657187841) tailBranch110277 tailBranch110757

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110768 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30586238854) (Tr.node (17179869184, 29677331241) (Tr.node
    (17179869184, 29454395138) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29521365832) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30034299333) (Tr.node
    (17179869184, 29491886258) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29555895203) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29432169023) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35093851950)`. -/
def tailBranch110769 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35093851950) (Tr.node (17179869184, 31115350458) (Tr.node (17179869184,
    30146775969) (Tr.node (17179869184, 29604226262) (Tr.node (17179869184, 29449958445) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503309245) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29872953124) (Tr.node (17179869184, 29470911659) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29536729278) .nil .nil) .nil))) tailBranch110768

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110770 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch110769 tailBranch106929

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110771 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch108850 tailBranch110770

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110772 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch109811 tailBranch110771

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 46233147546)`. -/
def tailBranch110773 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 46233147546) tailBranch110292 tailBranch110772

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110783 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30586235425) (Tr.node (17179869184, 29676713973) (Tr.node
    (17179869184, 29454349427) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29521312254) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30034205615) (Tr.node
    (17179869184, 29491826136) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29555855539) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29432112756) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35033795181)`. -/
def tailBranch110784 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35033795181) (Tr.node (17179869184, 31115283506) (Tr.node (17179869184,
    30146755299) (Tr.node (17179869184, 29604197989) (Tr.node (17179869184, 29449949630) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503306454) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29871924864) (Tr.node (17179869184, 29470883772) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29536497722) .nil .nil) .nil))) tailBranch110783

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110785 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch110784 tailBranch106944

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110786 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch108865 tailBranch110785

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110787 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch109826 tailBranch110786

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 46225086814)`. -/
def tailBranch110788 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 46225086814) tailBranch110307 tailBranch110787

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110798 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30586187279) (Tr.node (17179869184, 29676156946) (Tr.node
    (17179869184, 29454298513) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29521249433) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30034148773) (Tr.node
    (17179869184, 29491758548) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29555804718) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29432056495) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34947079704)`. -/
def tailBranch110799 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34947079704) (Tr.node (17179869184, 31114927186) (Tr.node (17179869184,
    30146753215) (Tr.node (17179869184, 29604169723) (Tr.node (17179869184, 29449938686) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503301613) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29870996324) (Tr.node (17179869184, 29470860121) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29536244273) .nil .nil) .nil))) tailBranch110798

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110800 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch110799 tailBranch106959

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110801 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch108880 tailBranch110800

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110802 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch109841 tailBranch110801

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 45338791172)`. -/
def tailBranch110803 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 45338791172) tailBranch110322 tailBranch110802

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110813 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30586042853) (Tr.node (17179869184, 29675657035) (Tr.node
    (17179869184, 29454242116) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29521195873) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30034055152) (Tr.node
    (17179869184, 29491698442) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29555753908) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29431995510) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34887356024)`. -/
def tailBranch110814 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34887356024) (Tr.node (17179869184, 31114054355) (Tr.node (17179869184,
    30146732584) (Tr.node (17179869184, 29604141465) (Tr.node (17179869184, 29449929873) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503298823) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29869968822) (Tr.node (17179869184, 29470840355) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29536012807) .nil .nil) .nil))) tailBranch110813

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110815 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch110814 tailBranch106974

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110816 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch108895 tailBranch110815

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 41702404677)`. -/
def tailBranch110817 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 41702404677) tailBranch109856 tailBranch110816

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110818 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch110817 tailBranch110337

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110828 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30585898538) (Tr.node (17179869184, 29675157272) (Tr.node
    (17179869184, 29454185727) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29521142323) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30033961572) (Tr.node
    (17179869184, 29491638346) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29555703110) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29431934532) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34827839359)`. -/
def tailBranch110829 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34827839359) (Tr.node (17179869184, 31113182615) (Tr.node (17179869184,
    30146711963) (Tr.node (17179869184, 29604113213) (Tr.node (17179869184, 29449921062) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503296034) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29868941680) (Tr.node (17179869184, 29470820592) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29535781389) .nil .nil) .nil))) tailBranch110828

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110830 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch110829 tailBranch106989

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110831 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch108910 tailBranch110830

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 38177924936)`. -/
def tailBranch110832 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 38177924936) tailBranch109871 tailBranch110831

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110833 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch110832 tailBranch110352

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110843 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30585850394) (Tr.node (17179869184, 29674711473) (Tr.node
    (17179869184, 29454134832) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29521088783) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30033904775) (Tr.node
    (17179869184, 29491585290) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29555663476) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29431878290) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34768528279)`. -/
def tailBranch110844 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34768528279) (Tr.node (17179869184, 31112311962) (Tr.node (17179869184,
    30146691354) (Tr.node (17179869184, 29604094606) (Tr.node (17179869184, 29449914149) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503294733) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29867810715) (Tr.node (17179869184, 29470796953) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29535528105) .nil .nil) .nil))) tailBranch110843

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110845 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch110844 tailBranch107004

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110846 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch108925 tailBranch110845

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 37264160492)`. -/
def tailBranch110847 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 37264160492) tailBranch109886 tailBranch110846

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110848 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch110847 tailBranch110367

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110858 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30585802288) (Tr.node (17179869184, 29674265806) (Tr.node
    (17179869184, 29454078459) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29521043756) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30033875606) (Tr.node
    (17179869184, 29491538833) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29555633616) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29431817327) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34683304980)`. -/
def tailBranch110859 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34683304980) (Tr.node (17179869184, 31110703336) (Tr.node (17179869184,
    30146633137) (Tr.node (17179869184, 29604066372) (Tr.node (17179869184, 29449905340) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503293432) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29866680147) (Tr.node (17179869184, 29470769090) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29535296776) .nil .nil) .nil))) tailBranch110858

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110860 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch110859 tailBranch107019

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110861 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch108940 tailBranch110860

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 37256474546)`. -/
def tailBranch110862 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 37256474546) tailBranch109901 tailBranch110861

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110863 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch110862 tailBranch110382

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110873 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30585798773) (Tr.node (17179869184, 29673870962) (Tr.node
    (17179869184, 29454027577) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29520990238) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30033864932) (Tr.node
    (17179869184, 29491492383) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29555612147) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29431751454) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34624319530)`. -/
def tailBranch110874 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34624319530) (Tr.node (17179869184, 31108134659) (Tr.node (17179869184,
    30146574951) (Tr.node (17179869184, 29604038146) (Tr.node (17179869184, 29449898429) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503290645) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29865440912) (Tr.node (17179869184, 29470736660) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29535086400) .nil .nil) .nil))) tailBranch110873

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110875 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch110874 tailBranch107034

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110876 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch108955 tailBranch110875

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 36721125082)`. -/
def tailBranch110877 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 36721125082) tailBranch109916 tailBranch110876

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110878 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch110877 tailBranch110397

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110888 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30585795261) (Tr.node (17179869184, 29673476236) (Tr.node
    (17179869184, 29453976701) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29520936729) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30033854263) (Tr.node
    (17179869184, 29491445940) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29555590683) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29431685589) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34565535739)`. -/
def tailBranch110889 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34565535739) (Tr.node (17179869184, 31105569175) (Tr.node (17179869184,
    30146516797) (Tr.node (17179869184, 29604009926) (Tr.node (17179869184, 29449891519) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503287858) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29864202112) (Tr.node (17179869184, 29470704235) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29534876066) .nil .nil) .nil))) tailBranch110888

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110890 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch110889 tailBranch107049

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110891 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch108970 tailBranch110890

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 36200444588)`. -/
def tailBranch110892 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 36200444588) tailBranch109931 tailBranch110891

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110893 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch110892 tailBranch110412

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110894 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch110653 tailBranch110893

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110903 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30585785189) (Tr.node (17179869184, 29673030998) (Tr.node
    (17179869184, 29453925832) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29520891724) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30033852972) (Tr.node
    (17179869184, 29491405653) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29555576222) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29431614627) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34481375321)`. -/
def tailBranch110904 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34481375321) (Tr.node (17179869184, 31103964435) (Tr.node (17179869184,
    30146496187) (Tr.node (17179869184, 29603970099) (Tr.node (17179869184, 29449882714) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503285071) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29862963746) (Tr.node (17179869184, 29470666897) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29534665775) .nil .nil) .nil))) tailBranch110903

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110905 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch110904 tailBranch107064

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110906 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch108985 tailBranch110905

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 36198758414)`. -/
def tailBranch110907 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 36198758414) tailBranch109946 tailBranch110906

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110908 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch110907 tailBranch110427

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110909 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch110668 tailBranch110908

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110918 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30585717726) (Tr.node (17179869184, 29672585892) (Tr.node
    (17179869184, 29453869492) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29520838237) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30033842318) (Tr.node
    (17179869184, 29491371083) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29555554770) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29431538379) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34397500677)`. -/
def tailBranch110919 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34397500677) (Tr.node (17179869184, 31103094534) (Tr.node (17179869184,
    30146494063) (Tr.node (17179869184, 29603916678) (Tr.node (17179869184, 29449873910) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503283771) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29861834650) (Tr.node (17179869184, 29470629566) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29534434649) .nil .nil) .nil))) tailBranch110918

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110920 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch110919 tailBranch107079

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110921 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch109000 tailBranch110920

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 35732226025)`. -/
def tailBranch110922 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 35732226025) tailBranch109961 tailBranch110921

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110923 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch110922 tailBranch110442

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110924 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch110683 tailBranch110923

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110933 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30585707646) (Tr.node (17179869184, 29672191488) (Tr.node
    (17179869184, 29453807402) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29520784759) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30033841027) (Tr.node
    (17179869184, 29491341789) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29555524955) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29431462139) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34339156900)`. -/
def tailBranch110934 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34339156900) (Tr.node (17179869184, 31101494812) (Tr.node (17179869184,
    30146473491) (Tr.node (17179869184, 29603863270) (Tr.node (17179869184, 29449865106) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503280986) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29860809707) (Tr.node (17179869184, 29470586979) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29534224440) .nil .nil) .nil))) tailBranch110933

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110935 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch110934 tailBranch107094

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110936 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch109015 tailBranch110935

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 67708721175)`. -/
def tailBranch110937 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 67708721175) tailBranch109976 tailBranch110936

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110938 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch110937 tailBranch110457

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 110219816452)`. -/
def tailBranch110939 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 110219816452) tailBranch110698 tailBranch110938

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110948 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30585697573) (Tr.node (17179869184, 29671797201) (Tr.node
    (17179869184, 29453745320) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29520731292) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30033839736) (Tr.node
    (17179869184, 29491312501) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29555495147) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29431385909) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34281009897)`. -/
def tailBranch110949 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34281009897) (Tr.node (17179869184, 31099897069) (Tr.node (17179869184,
    30146452930) (Tr.node (17179869184, 29603809876) (Tr.node (17179869184, 29449856304) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503278201) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29859785122) (Tr.node (17179869184, 29470544399) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29534014273) .nil .nil) .nil))) tailBranch110948

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110950 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch110949 tailBranch107109

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110951 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch109030 tailBranch110950

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 64045733940)`. -/
def tailBranch110952 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 64045733940) tailBranch109991 tailBranch110951

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110953 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch110952 tailBranch110472

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 109908892417)`. -/
def tailBranch110954 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 109908892417) tailBranch110713 tailBranch110953

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110963 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30585694145) (Tr.node (17179869184, 29671352522) (Tr.node
    (17179869184, 29453677212) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29520686316) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30033838759) (Tr.node
    (17179869184, 29491277948) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29555473705) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29431304206) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34223058347)`. -/
def tailBranch110964 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34223058347) (Tr.node (17179869184, 31099028862) (Tr.node (17179869184,
    30146395063) (Tr.node (17179869184, 29603740919) (Tr.node (17179869184, 29449849398) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503275417) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29858657286) (Tr.node (17179869184, 29470507082) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29533804150) .nil .nil) .nil))) tailBranch110963

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110965 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch110964 tailBranch107124

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110966 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch109045 tailBranch110965

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 63090765716)`. -/
def tailBranch110967 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 63090765716) tailBranch110006 tailBranch110966

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110968 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch110967 tailBranch110487

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 109630761389)`. -/
def tailBranch110969 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 109630761389) tailBranch110728 tailBranch110968

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110978 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30585684112) (Tr.node (17179869184, 29670958454) (Tr.node
    (17179869184, 29453602802) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29520641349) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30033837471) (Tr.node
    (17179869184, 29491248668) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29555452268) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29431216843) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34185628575)`. -/
def tailBranch110979 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34185628575) (Tr.node (17179869184, 31098161726) (Tr.node (17179869184,
    30146281078) (Tr.node (17179869184, 29603654423) (Tr.node (17179869184, 29449844157) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503270591) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29857633383) (Tr.node (17179869184, 29470474680) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29533613928) .nil .nil) .nil))) tailBranch110978

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110980 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch110979 tailBranch107139

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110981 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch109060 tailBranch110980

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 63083626260)`. -/
def tailBranch110982 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 63083626260) tailBranch110021 tailBranch110981

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110983 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch110982 tailBranch110502

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 86923850639)`. -/
def tailBranch110984 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 86923850639) tailBranch110743 tailBranch110983

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110993 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30585674086) (Tr.node (17179869184, 29670611914) (Tr.node
    (17179869184, 29453534712) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29520604134) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30033836497) (Tr.node
    (17179869184, 29491224223) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29555422485) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29431123632) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34164160668)`. -/
def tailBranch110994 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34164160668) (Tr.node (17179869184, 31097801257) (Tr.node (17179869184,
    30146223248) (Tr.node (17179869184, 29603585498) (Tr.node (17179869184, 29449840352) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503265766) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29856708323) (Tr.node (17179869184, 29470437374) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29533403894) .nil .nil) .nil))) tailBranch110993

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110995 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch110994 tailBranch107154

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110996 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch109075 tailBranch110995

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 62495028173)`. -/
def tailBranch110997 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 62495028173) tailBranch110036 tailBranch110996

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch110998 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch110997 tailBranch110517

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 86923376067)`. -/
def tailBranch110999 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 86923376067) tailBranch110758 tailBranch110998

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111008 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30585664067) (Tr.node (17179869184, 29670265476) (Tr.node
    (17179869184, 29453466631) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29520566927) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30033835523) (Tr.node
    (17179869184, 29491199781) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29555392708) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29431030431) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34142764203)`. -/
def tailBranch111009 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34142764203) (Tr.node (17179869184, 31097441232) (Tr.node (17179869184,
    30146165449) (Tr.node (17179869184, 29603516591) (Tr.node (17179869184, 29449836547) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503260941) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29855783586) (Tr.node (17179869184, 29470400074) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29533193904) .nil .nil) .nil))) tailBranch111008

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111010 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch111009 tailBranch107169

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111011 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch109090 tailBranch111010

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 61919658134)`. -/
def tailBranch111012 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 61919658134) tailBranch110051 tailBranch111011

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111013 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch111012 tailBranch110532

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 86922939503)`. -/
def tailBranch111014 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 86922939503) tailBranch110773 tailBranch111013

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(68719476736, 98112967458)`. -/
def tailBranch111015 : Tr (ℕ × ℕ) :=
  Tr.node (68719476736, 98112967458) tailBranch111014 tailBranch110894

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111023 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30585654057) (Tr.node (17179869184, 29669963461) (Tr.node
    (17179869184, 29453404586) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29520536734) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30033834549) (Tr.node
    (17179869184, 29491179736) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29555353224) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29430943097) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34132789985)`. -/
def tailBranch111024 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34132789985) (Tr.node (17179869184, 31096578801) (Tr.node (17179869184,
    30146144869) (Tr.node (17179869184, 29603463247) (Tr.node (17179869184, 29449833948) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503258158) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29854760827) (Tr.node (17179869184, 29470362779) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29533003790) .nil .nil) .nil))) tailBranch111023

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111025 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch111024 tailBranch107184

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111026 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch109105 tailBranch111025

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 61356934621)`. -/
def tailBranch111027 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 61356934621) tailBranch110066 tailBranch111026

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111028 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch111027 tailBranch110547

end TernaryGoldbach.MinorArcs.G2TailNum
