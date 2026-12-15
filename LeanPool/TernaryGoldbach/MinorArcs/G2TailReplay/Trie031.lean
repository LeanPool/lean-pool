/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Trie027
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Trie028
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Trie029
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Trie030
public import LeanPool.TernaryGoldbach.MinorArcs.T2Kernel

/-! # Shared branches of the rounded tail weights -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.G2TailNum

open TernaryGoldbach.MinorArcs.T2K (Tr)

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32813946156)`. -/
def tailBranch113694 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32813946156) (Tr.node (17179869184, 30923670003) (Tr.node (17179869184,
    30121317107) (Tr.node (17179869184, 29586893587) (Tr.node (17179869184, 29446769842) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502631580) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29780198526) (Tr.node (17179869184, 29457554201) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524697924) .nil .nil) .nil))) tailBranch113693

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch113708 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30337855129) (Tr.node (17179869184, 29612554071) (Tr.node
    (17179869184, 29450391952) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29513975948) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001051669) (Tr.node
    (17179869184, 29483415753) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29551991242) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29413841467) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32804934303)`. -/
def tailBranch113709 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32804934303) (Tr.node (17179869184, 30922989309) (Tr.node (17179869184,
    30121265972) (Tr.node (17179869184, 29586810852) (Tr.node (17179869184, 29446705739) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502631372) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29780164553) (Tr.node (17179869184, 29457540645) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524693634) .nil .nil) .nil))) tailBranch113708

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch113723 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30337849914) (Tr.node (17179869184, 29612473534) (Tr.node
    (17179869184, 29450390563) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29513924862) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001046704) (Tr.node
    (17179869184, 29483376595) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29551990866) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29413781208) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32799754090)`. -/
def tailBranch113724 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32799754090) (Tr.node (17179869184, 30921847866) (Tr.node (17179869184,
    30121245847) (Tr.node (17179869184, 29586710338) (Tr.node (17179869184, 29446646777) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502631370) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29780111755) (Tr.node (17179869184, 29457527091) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524691655) .nil .nil) .nil))) tailBranch113723

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch113738 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30337846512) (Tr.node (17179869184, 29612371289) (Tr.node
    (17179869184, 29450389175) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29513865230) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001029700) (Tr.node
    (17179869184, 29483342841) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29551990839) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29413716232) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32797342132)`. -/
def tailBranch113739 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32797342132) (Tr.node (17179869184, 30921168136) (Tr.node (17179869184,
    30121194781) (Tr.node (17179869184, 29586590329) (Tr.node (17179869184, 29446582691) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502631063) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29780058975) (Tr.node (17179869184, 29457510433) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524687367) .nil .nil) .nil))) tailBranch113738

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch113753 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30337841316) (Tr.node (17179869184, 29612269073) (Tr.node
    (17179869184, 29450386807) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29513796394) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001024736) (Tr.node
    (17179869184, 29483309091) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29551989947) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29413651262) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32792190115)`. -/
def tailBranch113754 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32792190115) (Tr.node (17179869184, 30920029508) (Tr.node (17179869184,
    30121098675) (Tr.node (17179869184, 29586470349) (Tr.node (17179869184, 29446518613) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502631061) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29780025025) (Tr.node (17179869184, 29457493778) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524685389) .nil .nil) .nil))) tailBranch113753

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch113768 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30337836124) (Tr.node (17179869184, 29612166885) (Tr.node
    (17179869184, 29450384439) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29513727571) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001019773) (Tr.node
    (17179869184, 29483275347) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29551989055) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29413586300) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32787048732)`. -/
def tailBranch113769 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32787048732) (Tr.node (17179869184, 30918892023) (Tr.node (17179869184,
    30121002617) (Tr.node (17179869184, 29586350399) (Tr.node (17179869184, 29446454543) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502631059) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29779991086) (Tr.node (17179869184, 29457477125) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524683411) .nil .nil) .nil))) tailBranch113768

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch113783 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30337795254) (Tr.node (17179869184, 29612086421) (Tr.node
    (17179869184, 29450380833) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29513667967) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001002803) (Tr.node
    (17179869184, 29483246601) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29551988163) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29413526068) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32784642515)`. -/
def tailBranch113784 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32784642515) (Tr.node (17179869184, 30918213536) (Tr.node (17179869184,
    30120847523) (Tr.node (17179869184, 29586249970) (Tr.node (17179869184, 29446395608) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502630851) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29779971822) (Tr.node (17179869184, 29457463577) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524682860) .nil .nil) .nil))) tailBranch113783

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch113798 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30337790056) (Tr.node (17179869184, 29612025078) (Tr.node
    (17179869184, 29450378466) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29513599170) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30000997841) (Tr.node
    (17179869184, 29483212868) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29551988135) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29413461121) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32782241245)`. -/
def tailBranch113799 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32782241245) (Tr.node (17179869184, 30917078845) (Tr.node (17179869184,
    30120751535) (Tr.node (17179869184, 29586167324) (Tr.node (17179869184, 29446341593) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502629930) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29779963100) (Tr.node (17179869184, 29457452813) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524682309) .nil .nil) .nil))) tailBranch113798

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch113813 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30337786715) (Tr.node (17179869184, 29611980257) (Tr.node
    (17179869184, 29450374861) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29513530385) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30000992881) (Tr.node
    (17179869184, 29483184130) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29551987762) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29413400902) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32777144720)`. -/
def tailBranch113814 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32777144720) (Tr.node (17179869184, 30915945290) (Tr.node (17179869184,
    30120655593) (Tr.node (17179869184, 29586066949) (Tr.node (17179869184, 29446292282) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502627788) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29779960794) (Tr.node (17179869184, 29457444513) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524682303) .nil .nil) .nil))) tailBranch113813

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch113828 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30337783376) (Tr.node (17179869184, 29611935448) (Tr.node
    (17179869184, 29450371257) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29513461612) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30000987923) (Tr.node
    (17179869184, 29483155396) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29551987388) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29413340690) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32772058629)`. -/
def tailBranch113829 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32772058629) (Tr.node (17179869184, 30914812869) (Tr.node (17179869184,
    30120559699) (Tr.node (17179869184, 29585966600) (Tr.node (17179869184, 29446242977) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502625646) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29779958489) (Tr.node (17179869184, 29457436215) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524682297) .nil .nil) .nil))) tailBranch113828

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch113843 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30337778214) (Tr.node (17179869184, 29611874166) (Tr.node
    (17179869184, 29450368890) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29513382998) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30000970997) (Tr.node
    (17179869184, 29483126666) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29551985461) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29413285025) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32769663118)`. -/
def tailBranch113844 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32769663118) (Tr.node (17179869184, 30914135901) (Tr.node (17179869184,
    30120463852) (Tr.node (17179869184, 29585846822) (Tr.node (17179869184, 29446198160) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502624725) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29779949781) (Tr.node (17179869184, 29457430059) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524681956) .nil .nil) .nil))) tailBranch113843

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch113858 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30337737686) (Tr.node (17179869184, 29611829379) (Tr.node
    (17179869184, 29450367502) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29513314248) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30000954078) (Tr.node
    (17179869184, 29483092956) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29551985088) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29413233727) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32767272492)`. -/
def tailBranch113859 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32767272492) (Tr.node (17179869184, 30913797305) (Tr.node (17179869184,
    30120309272) (Tr.node (17179869184, 29585746517) (Tr.node (17179869184, 29446148868) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502622585) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29779941076) (Tr.node (17179869184, 29457423904) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524680401) .nil .nil) .nil))) tailBranch113858

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch113873 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30337732518) (Tr.node (17179869184, 29611768136) (Tr.node
    (17179869184, 29450366114) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29513235663) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30000949119) (Tr.node
    (17179869184, 29483064234) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29551983162) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29413178075) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32762230327)`. -/
def tailBranch113874 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32762230327) (Tr.node (17179869184, 30913122080) (Tr.node (17179869184,
    30120213494) (Tr.node (17179869184, 29585646237) (Tr.node (17179869184, 29446104062) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502621664) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29779932374) (Tr.node (17179869184, 29457419572) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524680060) .nil .nil) .nil))) tailBranch113873

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch113888 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30337727353) (Tr.node (17179869184, 29611706911) (Tr.node
    (17179869184, 29450364726) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29513157092) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30000944162) (Tr.node
    (17179869184, 29483035517) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29551981237) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29413122430) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32757198399)`. -/
def tailBranch113889 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32757198399) (Tr.node (17179869184, 30912447528) (Tr.node (17179869184,
    30120117763) (Tr.node (17179869184, 29585545981) (Tr.node (17179869184, 29446059260) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502620743) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29779923675) (Tr.node (17179869184, 29457415240) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524679719) .nil .nil) .nil))) tailBranch113888

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch113903 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30337686974) (Tr.node (17179869184, 29611662153) (Tr.node
    (17179869184, 29450362361) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29513068037) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30000939207) (Tr.node
    (17179869184, 29483001823) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29551980864) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29413066791) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32754813550)`. -/
def tailBranch113904 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32754813550) (Tr.node (17179869184, 30912109387) (Tr.node (17179869184,
    30120066750) (Tr.node (17179869184, 29585445750) (Tr.node (17179869184, 29446009987) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502619823) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29779921368) (Tr.node (17179869184, 29457412411) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524679713) .nil .nil) .nil))) tailBranch113903

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch113918 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30337578168) (Tr.node (17179869184, 29611600967) (Tr.node
    (17179869184, 29450360973) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29512989492) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30000939090) (Tr.node
    (17179869184, 29482973114) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29551980490) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29413015515) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32749808279)`. -/
def tailBranch113919 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32749808279) (Tr.node (17179869184, 30911436565) (Tr.node (17179869184,
    30119971140) (Tr.node (17179869184, 29585363232) (Tr.node (17179869184, 29445965197) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502619615) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29779912677) (Tr.node (17179869184, 29457409583) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524679372) .nil .nil) .nil))) tailBranch113918

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch113933 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30337469435) (Tr.node (17179869184, 29611556229) (Tr.node
    (17179869184, 29450358609) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29512900470) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30000936724) (Tr.node
    (17179869184, 29482948989) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29551978567) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29412968423) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32744813111)`. -/
def tailBranch113934 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32744813111) (Tr.node (17179869184, 30910316054) (Tr.node (17179869184,
    30119817101) (Tr.node (17179869184, 29585263055) (Tr.node (17179869184, 29445920411) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502618695) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29779893526) (Tr.node (17179869184, 29457405253) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524679031) .nil .nil) .nil))) tailBranch113933

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch113948 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30337360772) (Tr.node (17179869184, 29611511504) (Tr.node
    (17179869184, 29450356245) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29512811464) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30000934360) (Tr.node
    (17179869184, 29482924867) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29551976645) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29412921337) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32739828003)`. -/
def tailBranch113949 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32739828003) (Tr.node (17179869184, 30909196653) (Tr.node (17179869184,
    30119663138) (Tr.node (17179869184, 29585162902) (Tr.node (17179869184, 29445875632) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502617775) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29779874381) (Tr.node (17179869184, 29457400924) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524678691) .nil .nil) .nil))) tailBranch113948

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch113963 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30337252182) (Tr.node (17179869184, 29611450379) (Tr.node
    (17179869184, 29450352647) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29512711333) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30000934243) (Tr.node
    (17179869184, 29482904929) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29551976271) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29412878255) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32737449453)`. -/
def tailBranch113964 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32737449453) (Tr.node (17179869184, 30908525056) (Tr.node (17179869184,
    30119437033) (Tr.node (17179869184, 29585043398) (Tr.node (17179869184, 29445835117) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502616856) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29779865693) (Tr.node (17179869184, 29457398096) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524677140) .nil .nil) .nil))) tailBranch113963

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch113978 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30337042517) (Tr.node (17179869184, 29611405675) (Tr.node
    (17179869184, 29450347557) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29512611221) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30000931883) (Tr.node
    (17179869184, 29482884994) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29551976244) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29412831180) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32732490496)`. -/
def tailBranch113979 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32732490496) (Tr.node (17179869184, 30908186943) (Tr.node (17179869184,
    30119211040) (Tr.node (17179869184, 29584902846) (Tr.node (17179869184, 29445790349) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502616647) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29779846565) (Tr.node (17179869184, 29457395269) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524673507) .nil .nil) .nil))) tailBranch113978

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch113993 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30336934013) (Tr.node (17179869184, 29611374821) (Tr.node
    (17179869184, 29450343960) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29512499336) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30000929524) (Tr.node
    (17179869184, 29482860885) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29551975364) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29412779937) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32724029700)`. -/
def tailBranch113994 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32724029700) (Tr.node (17179869184, 30907517058) (Tr.node (17179869184,
    30119057240) (Tr.node (17179869184, 29584783396) (Tr.node (17179869184, 29445749844) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502616645) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29779812939) (Tr.node (17179869184, 29457392442) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524671957) .nil .nil) .nil))) tailBranch113993

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch114008 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30336825581) (Tr.node (17179869184, 29611343975) (Tr.node
    (17179869184, 29450340363) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29512387472) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30000927165) (Tr.node
    (17179869184, 29482836779) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29551974485) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29412728699) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32715585808)`. -/
def tailBranch114009 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32715585808) (Tr.node (17179869184, 30906847835) (Tr.node (17179869184,
    30118903515) (Tr.node (17179869184, 29584663975) (Tr.node (17179869184, 29445709344) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502616643) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29779779324) (Tr.node (17179869184, 29457389615) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524670408) .nil .nil) .nil))) tailBranch114008

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch114023 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30336717219) (Tr.node (17179869184, 29611313137) (Tr.node
    (17179869184, 29450338000) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29512287409) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30000915537) (Tr.node
    (17179869184, 29482808106) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29551974458) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29412681639) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32710644406)`. -/
def tailBranch114024 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32710644406) (Tr.node (17179869184, 30906510179) (Tr.node (17179869184,
    30118808031) (Tr.node (17179869184, 29584523537) (Tr.node (17179869184, 29445668849) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502616342) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29779727176) (Tr.node (17179869184, 29457387970) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524670067) .nil .nil) .nil))) tailBranch114023

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch114038 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30336676774) (Tr.node (17179869184, 29611268496) (Tr.node
    (17179869184, 29450334404) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29512198484) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30000903914) (Tr.node
    (17179869184, 29482784007) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29551974431) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29412634585) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32708264387)`. -/
def tailBranch114039 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32708264387) (Tr.node (17179869184, 30906172856) (Tr.node (17179869184,
    30118654489) (Tr.node (17179869184, 29584383133) (Tr.node (17179869184, 29445624104) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502616340) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29779693577) (Tr.node (17179869184, 29457385144) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524668518) .nil .nil) .nil))) tailBranch114038

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch114053 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30336568609) (Tr.node (17179869184, 29611223867) (Tr.node
    (17179869184, 29450329318) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29512120038) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30000876026) (Tr.node
    (17179869184, 29482759912) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29551974404) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29412591530) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32703348586)`. -/
def tailBranch114054 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32703348586) (Tr.node (17179869184, 30906054084) (Tr.node (17179869184,
    30118559074) (Tr.node (17179869184, 29584263790) (Tr.node (17179869184, 29445579365) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502616039) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29779674460) (Tr.node (17179869184, 29457380821) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524664891) .nil .nil) .nil))) tailBranch114053

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch114068 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30336460515) (Tr.node (17179869184, 29611179250) (Tr.node
    (17179869184, 29450324233) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29512041606) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30000848148) (Tr.node
    (17179869184, 29482735820) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29551974378) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29412548479) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32698442530)`. -/
def tailBranch114069 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32698442530) (Tr.node (17179869184, 30905935429) (Tr.node (17179869184,
    30118463705) (Tr.node (17179869184, 29584144476) (Tr.node (17179869184, 29445534631) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502615738) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29779655349) (Tr.node (17179869184, 29457376498) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524661264) .nil .nil) .nil))) tailBranch114068

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch114083 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30336252346) (Tr.node (17179869184, 29611134646) (Tr.node
    (17179869184, 29450320638) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29511963188) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30000797040) (Tr.node
    (17179869184, 29482715902) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29551973500) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29412509249) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32696068409)`. -/
def tailBranch114084 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32696068409) (Tr.node (17179869184, 30905816890) (Tr.node (17179869184,
    30118310452) (Tr.node (17179869184, 29584004186) (Tr.node (17179869184, 29445485439) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502615438) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29779646651) (Tr.node (17179869184, 29457373673) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524659716) .nil .nil) .nil))) tailBranch114083

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch114098 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30336044312) (Tr.node (17179869184, 29611073729) (Tr.node
    (17179869184, 29450318276) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29511894581) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30000769177) (Tr.node
    (17179869184, 29482695987) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29551970578) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29412466209) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32691187588)`. -/
def tailBranch114099 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32691187588) (Tr.node (17179869184, 30905481696) (Tr.node (17179869184,
    30118085729) (Tr.node (17179869184, 29583841234) (Tr.node (17179869184, 29445431577) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502615137) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29779644317) (Tr.node (17179869184, 29457372028) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524656091) .nil .nil) .nil))) tailBranch114098

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch114113 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30335936321) (Tr.node (17179869184, 29610993975) (Tr.node
    (17179869184, 29450315914) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29511816193) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30000718119) (Tr.node
    (17179869184, 29482676074) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29551969701) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29412426987) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32686316385)`. -/
def tailBranch114114 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32686316385) (Tr.node (17179869184, 30905363231) (Tr.node (17179869184,
    30117861116) (Tr.node (17179869184, 29583653936) (Tr.node (17179869184, 29445372836) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502615135) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29779635627) (Tr.node (17179869184, 29457369204) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524649522) .nil .nil) .nil))) tailBranch114113

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch114128 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30335828400) (Tr.node (17179869184, 29610914243) (Tr.node
    (17179869184, 29450313552) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29511737818) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30000667081) (Tr.node
    (17179869184, 29482656165) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29551968824) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29412387769) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32681454761)`. -/
def tailBranch114129 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32681454761) (Tr.node (17179869184, 30905244883) (Tr.node (17179869184,
    30117636612) (Tr.node (17179869184, 29583466683) (Tr.node (17179869184, 29445314102) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502615133) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29779626940) (Tr.node (17179869184, 29457366381) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524642953) .nil .nil) .nil))) tailBranch114128

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch114143 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30335787871) (Tr.node (17179869184, 29610853367) (Tr.node
    (17179869184, 29450311191) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29511649018) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30000585930) (Tr.node
    (17179869184, 29482632094) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29551968797) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29412352191) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32673236257)`. -/
def tailBranch114144 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32673236257) (Tr.node (17179869184, 30905232772) (Tr.node (17179869184,
    30117327263) (Tr.node (17179869184, 29583253417) (Tr.node (17179869184, 29445250280) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502614832) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29779618256) (Tr.node (17179869184, 29457364736) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524639330) .nil .nil) .nil))) tailBranch114143

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch114158 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30335782352) (Tr.node (17179869184, 29610792509) (Tr.node
    (17179869184, 29450309804) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29511570669) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30000534921) (Tr.node
    (17179869184, 29482603468) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29551968770) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29412320073) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32668387953)`. -/
def tailBranch114159 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32668387953) (Tr.node (17179869184, 30905217529) (Tr.node (17179869184,
    30116919601) (Tr.node (17179869184, 29583012459) (Tr.node (17179869184, 29445186465) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502613732) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29779599207) (Tr.node (17179869184, 29457363953) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524637781) .nil .nil) .nil))) tailBranch114158

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32666017655)`. -/
def tailBranch114173 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32666017655) (Tr.node (17179869184, 30335741910) (Tr.node (17179869184,
    29610747950) (Tr.node (17179869184, 29450307443) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29511481902) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30000507074) (Tr.node (17179869184, 29482574847) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551967894) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29412287959) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch114174 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114173 tailBranch106493

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32663651982)`. -/
def tailBranch114188 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32663651982) (Tr.node (17179869184, 30335701493) (Tr.node (17179869184,
    29610703404) (Tr.node (17179869184, 29450305083) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29511393151) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30000479238) (Tr.node (17179869184, 29482546229) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551967018) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29412255849) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch114189 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114188 tailBranch106508

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32661290916)`. -/
def tailBranch114203 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32661290916) (Tr.node (17179869184, 30335594194) (Tr.node (17179869184,
    29610672607) (Tr.node (17179869184, 29450303695) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29511293339) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30000467585) (Tr.node (17179869184, 29482512667) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551964105) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29412220288) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch114204 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114203 tailBranch106523

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32660515291)`. -/
def tailBranch114218 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32660515291) (Tr.node (17179869184, 30335388143) (Tr.node (17179869184,
    29610653024) (Tr.node (17179869184, 29450303024) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29511193545) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30000465174) (Tr.node (17179869184, 29482484057) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551963229) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29412188185) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch114219 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114218 tailBranch106538

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32660463599)`. -/
def tailBranch114233 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32660463599) (Tr.node (17179869184, 30335182226) (Tr.node (17179869184,
    29610622247) (Tr.node (17179869184, 29450302811) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29511093768) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30000465080) (Tr.node (17179869184, 29482450506) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551963202) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29412159362) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch114234 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114233 tailBranch106553

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32660412007)`. -/
def tailBranch114248 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32660412007) (Tr.node (17179869184, 30334976442) (Tr.node (17179869184,
    29610591480) (Tr.node (17179869184, 29450302599) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29510994010) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30000464986) (Tr.node (17179869184, 29482416960) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551963175) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29412130542) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch114249 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114248 tailBranch106568

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32660234107)`. -/
def tailBranch114263 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32660234107) (Tr.node (17179869184, 30334640521) (Tr.node (17179869184,
    29610547016) (Tr.node (17179869184, 29450302588) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29510882558) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30000464892) (Tr.node (17179869184, 29482378081) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551962300) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29412098451) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch114264 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114263 tailBranch106583

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32660183280)`. -/
def tailBranch114278 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32660183280) (Tr.node (17179869184, 30334434930) (Tr.node (17179869184,
    29610516262) (Tr.node (17179869184, 29450302577) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29510758769) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30000460215) (Tr.node (17179869184, 29482344544) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551962273) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29412062913) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch114279 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114278 tailBranch106598

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32660007112)`. -/
def tailBranch114293 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32660007112) (Tr.node (17179869184, 30334327727) (Tr.node (17179869184,
    29610485517) (Tr.node (17179869184, 29450302512) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29510647355) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30000444079) (Tr.node (17179869184, 29482315952) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551961908) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29412023753) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch114294 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114293 tailBranch106613

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32659831283)`. -/
def tailBranch114308 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32659831283) (Tr.node (17179869184, 30334220593) (Tr.node (17179869184,
    29610454780) (Tr.node (17179869184, 29450302447) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29510535960) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30000427949) (Tr.node (17179869184, 29482287365) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551961543) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29411984597) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch114309 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114308 tailBranch106628

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32659781853)`. -/
def tailBranch114323 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32659781853) (Tr.node (17179869184, 30334179952) (Tr.node (17179869184,
    29610435216) (Tr.node (17179869184, 29450302072) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29510436280) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30000393514) (Tr.node (17179869184, 29482253844) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551961178) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29411949071) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch114324 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114323 tailBranch106643

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32659732517)`. -/
def tailBranch114338 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32659732517) (Tr.node (17179869184, 30334073010) (Tr.node (17179869184,
    29610424307) (Tr.node (17179869184, 29450301130) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29510324926) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30000377391) (Tr.node (17179869184, 29482225265) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551961151) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29411909925) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch114339 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114338 tailBranch106658

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32658993817)`. -/
def tailBranch114353 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32658993817) (Tr.node (17179869184, 30334032388) (Tr.node (17179869184,
    29610404756) (Tr.node (17179869184, 29450299366) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29510213593) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30000342992) (Tr.node (17179869184, 29482201232) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551960280) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29411866985) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch114354 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114353 tailBranch106673

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32658256525)`. -/
def tailBranch114368 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32658256525) (Tr.node (17179869184, 30333991793) (Tr.node (17179869184,
    29610385211) (Tr.node (17179869184, 29450297603) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29510102279) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30000308606) (Tr.node (17179869184, 29482177202) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551959410) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29411824050) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch114369 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114368 tailBranch106688

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32657520636)`. -/
def tailBranch114383 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32657520636) (Tr.node (17179869184, 30333985973) (Tr.node (17179869184,
    29610374307) (Tr.node (17179869184, 29450295839) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29509978660) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30000249144) (Tr.node (17179869184, 29482153175) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551959382) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29411777147) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch114384 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114383 tailBranch106703

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32657470058)`. -/
def tailBranch114398 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32657470058) (Tr.node (17179869184, 30333980156) (Tr.node (17179869184,
    29610369538) (Tr.node (17179869184, 29450294898) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29509867384) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30000189704) (Tr.node (17179869184, 29482133298) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551958512) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29411734222) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch114399 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114398 tailBranch106718

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32657305508)`. -/
def tailBranch114413 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32657305508) (Tr.node (17179869184, 30333977790) (Tr.node (17179869184,
    29610358642) (Tr.node (17179869184, 29450293956) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29509767797) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30000130288) (Tr.node (17179869184, 29482117175) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551958485) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29411695096) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch114414 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114413 tailBranch106733

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32657141270)`. -/
def tailBranch114428 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32657141270) (Tr.node (17179869184, 30333975426) (Tr.node (17179869184,
    29610347749) (Tr.node (17179869184, 29450293015) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29509668228) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30000070895) (Tr.node (17179869184, 29482101055) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551958458) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29411655975) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch114429 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114428 tailBranch106748

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32656977342)`. -/
def tailBranch114443 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32656977342) (Tr.node (17179869184, 30333945411) (Tr.node (17179869184,
    29610328244) (Tr.node (17179869184, 29450292639) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29509579693) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29999979706) (Tr.node (17179869184, 29482081188) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551958431) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29411616858) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch114444 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114443 tailBranch106763

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32656928727)`. -/
def tailBranch114458 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32656928727) (Tr.node (17179869184, 30333943042) (Tr.node (17179869184,
    29610297644) (Tr.node (17179869184, 29450291698) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29509491173) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29999849965) (Tr.node (17179869184, 29482057183) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551958403) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29411577746) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch114459 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114458 tailBranch106778

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32656880203)`. -/
def tailBranch114473 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32656880203) (Tr.node (17179869184, 30333937305) (Tr.node (17179869184,
    29610253469) (Tr.node (17179869184, 29450289937) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29509413032) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29999758833) (Tr.node (17179869184, 29482033183) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551957535) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29411542254) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch114474 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114473 tailBranch106793

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32656831770)`. -/
def tailBranch114488 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32656831770) (Tr.node (17179869184, 30333931571) (Tr.node (17179869184,
    29610209306) (Tr.node (17179869184, 29450288176) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29509334904) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29999667737) (Tr.node (17179869184, 29482009185) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551956668) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29411506767) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch114489 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114488 tailBranch106808

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32656671888)`. -/
def tailBranch114503 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32656671888) (Tr.node (17179869184, 30333925841) (Tr.node (17179869184,
    29610178725) (Tr.node (17179869184, 29450285340) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29509266502) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29999538179) (Tr.node (17179869184, 29481989328) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551953787) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29411471283) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch114504 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114503 tailBranch106823

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32656624145)`. -/
def tailBranch114518 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32656624145) (Tr.node (17179869184, 30333923502) (Tr.node (17179869184,
    29610159231) (Tr.node (17179869184, 29450283580) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29509207175) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29999363441) (Tr.node (17179869184, 29481969474) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551952919) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29411432190) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch114519 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114518 tailBranch106838

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32656465780)`. -/
def tailBranch114533 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32656465780) (Tr.node (17179869184, 30333893822) (Tr.node (17179869184,
    29610148335) (Tr.node (17179869184, 29450280745) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29509138799) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29999188770) (Tr.node (17179869184, 29481945489) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551950040) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29411389314) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch114534 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114533 tailBranch106853

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32656307711)`. -/
def tailBranch114548 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32656307711) (Tr.node (17179869184, 30333864161) (Tr.node (17179869184,
    29610137442) (Tr.node (17179869184, 29450277911) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29509070435) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29999014166) (Tr.node (17179869184, 29481921507) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551947161) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29411346442) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch114549 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114548 tailBranch106868

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32655287570)`. -/
def tailBranch114563 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32655287570) (Tr.node (17179869184, 30333861811) (Tr.node (17179869184,
    29610126552) (Tr.node (17179869184, 29450273748) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29509011136) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29998884760) (Tr.node (17179869184, 29481893008) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551941102) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29411307362) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch114564 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114563 tailBranch106883

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32652662568)`. -/
def tailBranch114578 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32652662568) (Tr.node (17179869184, 30333832216) (Tr.node (17179869184,
    29610115665) (Tr.node (17179869184, 29450270915) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29508942798) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29998793767) (Tr.node (17179869184, 29481859601) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551938224) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29411268286) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch114579 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114578 tailBranch106898

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32650042432)`. -/
def tailBranch114593 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32650042432) (Tr.node (17179869184, 30333829860) (Tr.node (17179869184,
    29610096209) (Tr.node (17179869184, 29450266754) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29508883519) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29998664477) (Tr.node (17179869184, 29481831110) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551935347) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29411232824) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch114594 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114593 tailBranch106913

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32647427143)`. -/
def tailBranch114608 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32647427143) (Tr.node (17179869184, 30333827507) (Tr.node (17179869184,
    29610076758) (Tr.node (17179869184, 29450262593) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29508824251) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29998535237) (Tr.node (17179869184, 29481802622) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551932470) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29411197366) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch114609 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114608 tailBranch106928

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32646407725)`. -/
def tailBranch114623 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32646407725) (Tr.node (17179869184, 30333821925) (Tr.node (17179869184,
    29610065876) (Tr.node (17179869184, 29450259760) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29508764993) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29998361064) (Tr.node (17179869184, 29481769232) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551931602) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29411165345) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch114624 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114623 tailBranch106943

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32643805683)`. -/
def tailBranch114638 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32643805683) (Tr.node (17179869184, 30333816347) (Tr.node (17179869184,
    29610061089) (Tr.node (17179869184, 29450258000) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29508714142) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29998135310) (Tr.node (17179869184, 29481740753) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551931574) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29411136585) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch114639 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114638 tailBranch106958

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32638902624)`. -/
def tailBranch114653 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32638902624) (Tr.node (17179869184, 30333814013) (Tr.node (17179869184,
    29610059927) (Tr.node (17179869184, 29450257059) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29508654906) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29997961254) (Tr.node (17179869184, 29481712277) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551931219) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29411104572) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch114654 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114653 tailBranch106973

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32634008570)`. -/
def tailBranch114668 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32634008570) (Tr.node (17179869184, 30333811680) (Tr.node (17179869184,
    29610058766) (Tr.node (17179869184, 29450256117) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29508595681) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29997787264) (Tr.node (17179869184, 29481683806) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551930864) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29411072563) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch114669 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114668 tailBranch106988

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32626114751)`. -/
def tailBranch114683 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32626114751) (Tr.node (17179869184, 30333806136) (Tr.node (17179869184,
    29610058765) (Tr.node (17179869184, 29450255176) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29508544855) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29997658193) (Tr.node (17179869184, 29481650438) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551930836) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29411043812) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch114684 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114683 tailBranch107003

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32614522438)`. -/
def tailBranch114698 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32614522438) (Tr.node (17179869184, 30333803814) (Tr.node (17179869184,
    29610058764) (Tr.node (17179869184, 29450254799) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29508485652) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29997484356) (Tr.node (17179869184, 29481621975) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551930482) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29411018145) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch114699 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114698 tailBranch107018

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32606651331)`. -/
def tailBranch114713 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32606651331) (Tr.node (17179869184, 30333774683) (Tr.node (17179869184,
    29610057466) (Tr.node (17179869184, 29450254732) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29508417439) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29997355368) (Tr.node (17179869184, 29481588618) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551928639) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29410992481) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch114714 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114713 tailBranch107033

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32598794574)`. -/
def tailBranch114728 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32598794574) (Tr.node (17179869184, 30333745571) (Tr.node (17179869184,
    29610056167) (Tr.node (17179869184, 29450254666) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29508349237) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29997226430) (Tr.node (17179869184, 29481555267) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551926796) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29410966820) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch114729 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114728 tailBranch107048

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32590952115)`. -/
def tailBranch114743 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32590952115) (Tr.node (17179869184, 30333716477) (Tr.node (17179869184,
    29610051120) (Tr.node (17179869184, 29450254289) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29508290063) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29997097542) (Tr.node (17179869184, 29481516637) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551926442) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29410944065) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch114744 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114743 tailBranch107063

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32583123902)`. -/
def tailBranch114758 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32583123902) (Tr.node (17179869184, 30333714139) (Tr.node (17179869184,
    29610049822) (Tr.node (17179869184, 29450253349) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29508230899) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29997006741) (Tr.node (17179869184, 29481483295) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551924600) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29410918410) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch114759 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114758 tailBranch107078

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32571665895)`. -/
def tailBranch114773 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32571665895) (Tr.node (17179869184, 30333711802) (Tr.node (17179869184,
    29610044779) (Tr.node (17179869184, 29450251593) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29508162737) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29996877967) (Tr.node (17179869184, 29481444678) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551924246) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29410889681) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch114774 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114773 tailBranch107093

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32560228626)`. -/
def tailBranch114788 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32560228626) (Tr.node (17179869184, 30333709466) (Tr.node (17179869184,
    29610039738) (Tr.node (17179869184, 29450249837) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29508094587) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29996749244) (Tr.node (17179869184, 29481406067) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551923891) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29410860956) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch114789 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114788 tailBranch107108

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch114790 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch110949 tailBranch114789

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32544505313)`. -/
def tailBranch114803 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32544505313) (Tr.node (17179869184, 30333704065) (Tr.node (17179869184,
    29610034698) (Tr.node (17179869184, 29450248897) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29508035451) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29996620569) (Tr.node (17179869184, 29481372738) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551922052) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29410828985) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch114804 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114803 tailBranch107123

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch114805 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch110964 tailBranch114804

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32523834505)`. -/
def tailBranch114818 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32523834505) (Tr.node (17179869184, 30333701740) (Tr.node (17179869184,
    29610029660) (Tr.node (17179869184, 29450247957) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29507967327) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29996447414) (Tr.node (17179869184, 29481334139) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551920213) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29410793595) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch114819 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114818 tailBranch107138

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch114820 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch110979 tailBranch114819

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32508159466)`. -/
def tailBranch114833 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32508159466) (Tr.node (17179869184, 30333672914) (Tr.node (17179869184,
    29610024622) (Tr.node (17179869184, 29450246202) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29507899214) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29996223229) (Tr.node (17179869184, 29481300819) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551915733) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29410761630) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch114834 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114833 tailBranch107153

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch114835 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch110994 tailBranch114834

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32492512595)`. -/
def tailBranch114848 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32492512595) (Tr.node (17179869184, 30333644106) (Tr.node (17179869184,
    29610019587) (Tr.node (17179869184, 29450244447) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29507831114) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29995999129) (Tr.node (17179869184, 29481267504) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551911254) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29410729670) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch114849 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114848 tailBranch107168

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch114850 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch111009 tailBranch114849

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32481142545)`. -/
def tailBranch114863 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32481142545) (Tr.node (17179869184, 30333559414) (Tr.node (17179869184,
    29610018287) (Tr.node (17179869184, 29450242692) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29507753399) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29995717511) (Tr.node (17179869184, 29481228924) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551906776) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29410694293) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch114864 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114863 tailBranch107183

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch114865 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch111024 tailBranch114864

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32469792853)`. -/
def tailBranch114878 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32469792853) (Tr.node (17179869184, 30333389540) (Tr.node (17179869184,
    29610016987) (Tr.node (17179869184, 29450241753) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29507685321) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29995371862) (Tr.node (17179869184, 29481184695) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551898506) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29410658920) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch114879 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114878 tailBranch107198

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch114880 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch111039 tailBranch114879

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32454246221)`. -/
def tailBranch114893 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32454246221) (Tr.node (17179869184, 30333105298) (Tr.node (17179869184,
    29610011958) (Tr.node (17179869184, 29450239998) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29507617255) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29995090436) (Tr.node (17179869184, 29481134432) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551890238) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29410619959) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch114894 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114893 tailBranch107213

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch114895 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch111054 tailBranch114894

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32438727327)`. -/
def tailBranch114908 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32438727327) (Tr.node (17179869184, 30332821236) (Tr.node (17179869184,
    29610006931) (Tr.node (17179869184, 29450238245) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29507549201) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29994809118) (Tr.node (17179869184, 29481084176) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551881971) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29410581002) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch114909 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114908 tailBranch107228

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch114910 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch111069 tailBranch114909

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32427424472)`. -/
def tailBranch114923 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32427424472) (Tr.node (17179869184, 30332651557) (Tr.node (17179869184,
    29609995751) (Tr.node (17179869184, 29450237305) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29507490136) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29994585344) (Tr.node (17179869184, 29481033928) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551868766) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29410545640) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch114924 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114923 tailBranch107243

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch114925 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch111084 tailBranch114924

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32411968779)`. -/
def tailBranch114938 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32411968779) (Tr.node (17179869184, 30332367934) (Tr.node (17179869184,
    29609975999) (Tr.node (17179869184, 29450235552) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29507439422) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29994361656) (Tr.node (17179869184, 29480977267) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551849472) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29410513699) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch114939 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114938 tailBranch107258

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch114940 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch111099 tailBranch114939

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32400699222)`. -/
def tailBranch114953 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32400699222) (Tr.node (17179869184, 30332084490) (Tr.node (17179869184,
    29609964823) (Tr.node (17179869184, 29450233799) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29507396419) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29994080708) (Tr.node (17179869184, 29480927033) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551836271) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29410485003) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch114954 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114953 tailBranch107273

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch114955 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch111114 tailBranch114954

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32389449628)`. -/
def tailBranch114968 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32389449628) (Tr.node (17179869184, 30331801223) (Tr.node (17179869184,
    29609953651) (Tr.node (17179869184, 29450232046) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29507353424) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29993799867) (Tr.node (17179869184, 29480876806) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551823073) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29410456311) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch114969 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114968 tailBranch107288

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch114970 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch111129 tailBranch114969

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32374091743)`. -/
def tailBranch114983 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32374091743) (Tr.node (17179869184, 30331631785) (Tr.node (17179869184,
    29609933920) (Tr.node (17179869184, 29450229228) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29507317500) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29993576394) (Tr.node (17179869184, 29480820172) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551814811) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29410427622) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch114984 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114983 tailBranch107303

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch114985 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch111144 tailBranch114984

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32354005313)`. -/
def tailBranch114998 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32354005313) (Tr.node (17179869184, 30331546997) (Tr.node (17179869184,
    29609903220) (Tr.node (17179869184, 29450225094) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29507274521) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29993295792) (Tr.node (17179869184, 29480769960) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551806551) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29410402002) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch114999 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114998 tailBranch107318

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115000 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch111159 tailBranch114999

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32333954277)`. -/
def tailBranch115013 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32333954277) (Tr.node (17179869184, 30331517794) (Tr.node (17179869184,
    29609883498) (Tr.node (17179869184, 29450222277) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29507231550) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29992951614) (Tr.node (17179869184, 29480725781) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551793363) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29410373320) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115014 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115013 tailBranch107333

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115015 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch111174 tailBranch115014

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32313938511)`. -/
def tailBranch115028 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32313938511) (Tr.node (17179869184, 30331488609) (Tr.node (17179869184,
    29609863781) (Tr.node (17179869184, 29450219460) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29507188586) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29992607568) (Tr.node (17179869184, 29480681609) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551780179) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29410344641) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115029 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115028 tailBranch107348

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115030 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch111189 tailBranch115029

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32298665227)`. -/
def tailBranch115043 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32298665227) (Tr.node (17179869184, 30331459443) (Tr.node (17179869184,
    29609852613) (Tr.node (17179869184, 29450217707) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29507152684) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29992327241) (Tr.node (17179869184, 29480637443) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551760926) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29410319029) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115044 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115043 tailBranch107363

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115045 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch111204 tailBranch115044

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32278728426)`. -/
def tailBranch115058 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32278728426) (Tr.node (17179869184, 30331456856) (Tr.node (17179869184,
    29609832910) (Tr.node (17179869184, 29450214891) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29507123207) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29991983484) (Tr.node (17179869184, 29480593284) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551747746) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29410296312) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115059 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115058 tailBranch107378

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115060 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch111219 tailBranch115059

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32263500940)`. -/
def tailBranch115073 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32263500940) (Tr.node (17179869184, 30331427752) (Tr.node (17179869184,
    29609802269) (Tr.node (17179869184, 29450213139) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29507099521) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29991639857) (Tr.node (17179869184, 29480543113) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551739489) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29410276313) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115074 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115073 tailBranch107393

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115075 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch111234 tailBranch115074

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32248300052)`. -/
def tailBranch115088 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32248300052) (Tr.node (17179869184, 30331398666) (Tr.node (17179869184,
    29609771636) (Tr.node (17179869184, 29450211387) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29507075839) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29991296362) (Tr.node (17179869184, 29480492949) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551731235) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29410256317) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115089 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115088 tailBranch107408

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115090 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch111249 tailBranch115089

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32228484883)`. -/
def tailBranch115103 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32228484883) (Tr.node (17179869184, 30331314555) (Tr.node (17179869184,
    29609741012) (Tr.node (17179869184, 29450208573) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29507057312) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29991016394) (Tr.node (17179869184, 29480448808) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551718066) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29410233608) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115104 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115103 tailBranch107423

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115105 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch111264 tailBranch115104

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32213329380)`. -/
def tailBranch115118 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32213329380) (Tr.node (17179869184, 30331146993) (Tr.node (17179869184,
    29609721322) (Tr.node (17179869184, 29450205758) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29507033640) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29990673186) (Tr.node (17179869184, 29480410303) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551698842) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29410210901) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115119 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115118 tailBranch107438

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115120 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch111279 tailBranch115119

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32198200211)`. -/
def tailBranch115133 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32198200211) (Tr.node (17179869184, 30330867663) (Tr.node (17179869184,
    29609710157) (Tr.node (17179869184, 29450201631) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29507015118) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29990260361) (Tr.node (17179869184, 29480366175) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551679622) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29410185309) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115134 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115133 tailBranch107453

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115135 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch111294 tailBranch115134

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32183097286)`. -/
def tailBranch115148 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32183097286) (Tr.node (17179869184, 30330588507) (Tr.node (17179869184,
    29609698995) (Tr.node (17179869184, 29450197504) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29506996600) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29989847692) (Tr.node (17179869184, 29480322055) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551660407) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29410159721) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115149 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115148 tailBranch107468

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115150 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch111309 tailBranch115149

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32171990666)`. -/
def tailBranch115163 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32171990666) (Tr.node (17179869184, 30330169553) (Tr.node (17179869184,
    29609693951) (Tr.node (17179869184, 29450194691) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29506978084) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29989435181) (Tr.node (17179869184, 29480271933) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551634004) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29410137021) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115164 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115163 tailBranch107483

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115165 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch111324 tailBranch115164

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32160903245)`. -/
def tailBranch115178 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32160903245) (Tr.node (17179869184, 30329750861) (Tr.node (17179869184,
    29609688908) (Tr.node (17179869184, 29450190565) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29506954431) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29989092420) (Tr.node (17179869184, 29480227825) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551614795) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29410117036) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115179 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115178 tailBranch107498

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115180 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch111339 tailBranch115179

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32145893210)`. -/
def tailBranch115193 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32145893210) (Tr.node (17179869184, 30329472071) (Tr.node (17179869184,
    29609687581) (Tr.node (17179869184, 29450187753) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29506925014) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29988680251) (Tr.node (17179869184, 29480183723) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551595591) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29410097054) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115194 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115193 tailBranch107513

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115195 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch111354 tailBranch115194

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32130909033)`. -/
def tailBranch115208 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32130909033) (Tr.node (17179869184, 30329193454) (Tr.node (17179869184,
    29609686255) (Tr.node (17179869184, 29450184940) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29506895602) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29988268238) (Tr.node (17179869184, 29480139628) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551576390) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29410077074) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115209 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115208 tailBranch107528

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115210 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch111369 tailBranch115209

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32111441859)`. -/
def tailBranch115223 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32111441859) (Tr.node (17179869184, 30328775736) (Tr.node (17179869184,
    29609686251) (Tr.node (17179869184, 29450182128) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29506871959) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29987780541) (Tr.node (17179869184, 29480095539) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551563234) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29410054386) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115224 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115223 tailBranch107543

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115225 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch111384 tailBranch115224

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32096501904)`. -/
def tailBranch115238 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32096501904) (Tr.node (17179869184, 30328191071) (Tr.node (17179869184,
    29609686248) (Tr.node (17179869184, 29450179316) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29506842559) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29987368815) (Tr.node (17179869184, 29480057073) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551554981) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29410034410) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115239 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115238 tailBranch107558

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115240 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch111399 tailBranch115239

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32077109655)`. -/
def tailBranch115253 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32077109655) (Tr.node (17179869184, 30327411721) (Tr.node (17179869184,
    29609684924) (Tr.node (17179869184, 29450177565) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29506806775) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29986881518) (Tr.node (17179869184, 29480018613) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551541832) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29410014437) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115254 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115253 tailBranch107573

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115255 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch111414 tailBranch115254

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32057750584)`. -/
def tailBranch115268 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32057750584) (Tr.node (17179869184, 30326632854) (Tr.node (17179869184,
    29609683600) (Tr.node (17179869184, 29450175814) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29506770998) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29986394407) (Tr.node (17179869184, 29479980159) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551528686) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29409994466) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115269 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115268 tailBranch107588

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115270 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch111429 tailBranch115269

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32038424577)`. -/
def tailBranch115283 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32038424577) (Tr.node (17179869184, 30325631950) (Tr.node (17179869184,
    29609678578) (Tr.node (17179869184, 29450173004) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29506741610) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29985983094) (Tr.node (17179869184, 29479946940) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551520437) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29409971788) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115284 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115283 tailBranch107603

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115285 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch111444 tailBranch115284

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32014119823)`. -/
def tailBranch115298 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32014119823) (Tr.node (17179869184, 30324853922) (Tr.node (17179869184,
    29609667480) (Tr.node (17179869184, 29450171254) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29506712228) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29985641123) (Tr.node (17179869184, 29479908498) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551515947) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29409951822) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115299 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115298 tailBranch107618

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115300 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch111459 tailBranch115299

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31994851574)`. -/
def tailBranch115313 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31994851574) (Tr.node (17179869184, 30324076376) (Tr.node (17179869184,
    29609647937) (Tr.node (17179869184, 29450170313) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29506676472) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29985362051) (Tr.node (17179869184, 29479875287) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551507703) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29409934392) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115314 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115313 tailBranch107633

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115315 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch111474 tailBranch115314

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31975616067)`. -/
def tailBranch115328 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31975616067) (Tr.node (17179869184, 30323299312) (Tr.node (17179869184,
    29609628399) (Tr.node (17179869184, 29450169373) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29506640722) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29985083085) (Tr.node (17179869184, 29479842082) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551499460) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29409916964) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115329 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115328 tailBranch107648

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115330 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch111489 tailBranch115329

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31951452875)`. -/
def tailBranch115343 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31951452875) (Tr.node (17179869184, 30322301328) (Tr.node (17179869184,
    29609617306) (Tr.node (17179869184, 29450167624) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29506611353) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29984804225) (Tr.node (17179869184, 29479803659) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551494972) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29409897005) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115344 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115343 tailBranch107663

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115345 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch111504 tailBranch115344

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31932274605)`. -/
def tailBranch115358 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31932274605) (Tr.node (17179869184, 30321055145) (Tr.node (17179869184,
    29609612282) (Tr.node (17179869184, 29450165875) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29506587736) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29984462847) (Tr.node (17179869184, 29479770462) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551493106) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29409874342) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115359 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115358 tailBranch107678

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115360 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch111519 tailBranch115359

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31908201944)`. -/
def tailBranch115373 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31908201944) (Tr.node (17179869184, 30319533588) (Tr.node (17179869184,
    29609607260) (Tr.node (17179869184, 29450163068) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29506569244) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29984184176) (Tr.node (17179869184, 29479732051) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551492729) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29409854387) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115374 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115373 tailBranch107693

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115375 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch111534 tailBranch115374

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31884169911)`. -/
def tailBranch115388 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31884169911) (Tr.node (17179869184, 30318012972) (Tr.node (17179869184,
    29609602239) (Tr.node (17179869184, 29450160261) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29506550755) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29983905610) (Tr.node (17179869184, 29479693646) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551492351) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29409834434) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115389 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115388 tailBranch107708

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115390 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch111549 tailBranch115389

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31865072966)`. -/
def tailBranch115403 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31865072966) (Tr.node (17179869184, 30316493296) (Tr.node (17179869184,
    29609600909) (Tr.node (17179869184, 29450156147) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29506527152) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29983564670) (Tr.node (17179869184, 29479649649) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551491974) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29409817015) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115404 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115403 tailBranch107723

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115405 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch111564 tailBranch115404

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31846008144)`. -/
def tailBranch115418 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31846008144) (Tr.node (17179869184, 30315249707) (Tr.node (17179869184,
    29609600905) (Tr.node (17179869184, 29450153341) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29506497815) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29983155113) (Tr.node (17179869184, 29479599682) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551491956) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29409801957) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115419 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115418 tailBranch107738

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115420 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch111579 tailBranch115419

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31831283967)`. -/
def tailBranch115433 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31831283967) (Tr.node (17179869184, 30313732086) (Tr.node (17179869184,
    29609599864) (Tr.node (17179869184, 29450151593) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29506468484) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29982670712) (Tr.node (17179869184, 29479555697) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551491579) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29409789089) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115434 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115433 tailBranch107753

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115435 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch111594 tailBranch115434

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31816584474)`. -/
def tailBranch115448 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31816584474) (Tr.node (17179869184, 30312215402) (Tr.node (17179869184,
    29609598823) (Tr.node (17179869184, 29450149844) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29506439157) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29982186494) (Tr.node (17179869184, 29479511718) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551491202) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29409776221) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115449 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115448 tailBranch107768

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115450 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch111609 tailBranch115449

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31797630679)`. -/
def tailBranch115463 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31797630679) (Tr.node (17179869184, 30310398190) (Tr.node (17179869184,
    29609594390) (Tr.node (17179869184, 29450148904) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29506415568) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29981702458) (Tr.node (17179869184, 29479467746) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551490826) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29409765370) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115464 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115463 tailBranch107783

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115465 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch111624 tailBranch115464

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31782973620)`. -/
def tailBranch115478 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31782973620) (Tr.node (17179869184, 30308883198) (Tr.node (17179869184,
    29609593350) (Tr.node (17179869184, 29450147156) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29506397092) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29981218606) (Tr.node (17179869184, 29479429370) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551490807) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29409752506) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115479 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115478 tailBranch107798

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115480 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch111639 tailBranch115479

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31772050188)`. -/
def tailBranch115493 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31772050188) (Tr.node (17179869184, 30307642637) (Tr.node (17179869184,
    29609593345) (Tr.node (17179869184, 29450145408) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29506383102) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29980809714) (Tr.node (17179869184, 29479396208) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551490431) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29409737458) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115494 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115493 tailBranch107813

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115495 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch111654 tailBranch115494

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31761144947)`. -/
def tailBranch115508 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31761144947) (Tr.node (17179869184, 30306402839) (Tr.node (17179869184,
    29609593341) (Tr.node (17179869184, 29450143661) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29506369115) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29980400977) (Tr.node (17179869184, 29479363050) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551490055) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29409722412) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115509 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115508 tailBranch107828

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115510 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch111669 tailBranch115509

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31753405657)`. -/
def tailBranch115523 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31753405657) (Tr.node (17179869184, 30305163805) (Tr.node (17179869184,
    29609592022) (Tr.node (17179869184, 29450142721) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29506350650) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29979917731) (Tr.node (17179869184, 29479324693) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551488198) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29409707367) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115524 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115523 tailBranch107843

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115525 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch111684 tailBranch115524

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31748282981)`. -/
def tailBranch115538 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31748282981) (Tr.node (17179869184, 30303653067) (Tr.node (17179869184,
    29609587043) (Tr.node (17179869184, 29450140974) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29506327087) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29979434668) (Tr.node (17179869184, 29479291545) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551486342) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29409689970) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115539 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115538 tailBranch107858

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115540 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch111699 tailBranch115539

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31743168793)`. -/
def tailBranch115553 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31743168793) (Tr.node (17179869184, 30301844097) (Tr.node (17179869184,
    29609582064) (Tr.node (17179869184, 29450140035) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29506297809) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29978870988) (Tr.node (17179869184, 29479253200) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551485966) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29409670048) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115554 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115553 tailBranch107873

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115555 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch111714 tailBranch115554

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31738063066)`. -/
def tailBranch115568 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31738063066) (Tr.node (17179869184, 30300036239) (Tr.node (17179869184,
    29609577087) (Tr.node (17179869184, 29450139095) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29506268536) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29978307520) (Tr.node (17179869184, 29479214860) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551485590) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29409650129) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115569 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115568 tailBranch107888

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115570 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch111729 tailBranch115569

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31732965770)`. -/
def tailBranch115583 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31732965770) (Tr.node (17179869184, 30298229489) (Tr.node (17179869184,
    29609566114) (Tr.node (17179869184, 29450138714) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29506239268) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29977657351) (Tr.node (17179869184, 29479181725) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551485571) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29409627518) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115584 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115583 tailBranch107903

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115585 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch111744 tailBranch115584

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31729921989)`. -/
def tailBranch115598 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31729921989) (Tr.node (17179869184, 30296098890) (Tr.node (17179869184,
    29609546809) (Tr.node (17179869184, 29450138333) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29506215720) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29976914352) (Tr.node (17179869184, 29479148595) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551484791) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29409607603) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115599 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115598 tailBranch107918

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115600 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch111759 tailBranch115599

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31728401067)`. -/
def tailBranch115613 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31728401067) (Tr.node (17179869184, 30294294165) (Tr.node (17179869184,
    29609535840) (Tr.node (17179869184, 29450137952) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29506197267) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29976171634) (Tr.node (17179869184, 29479120287) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551484773) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29409590214) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115614 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115613 tailBranch107933

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115615 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch111774 tailBranch115614

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31726882645)`. -/
def tailBranch115628 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31726882645) (Tr.node (17179869184, 30292490545) (Tr.node (17179869184,
    29609524873) (Tr.node (17179869184, 29450137571) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29506178818) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29975429194) (Tr.node (17179869184, 29479091983) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551484754) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29409572826) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115629 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115628 tailBranch107948

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115630 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch111789 tailBranch115629

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31726358774)`. -/
def tailBranch115643 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31726358774) (Tr.node (17179869184, 30290985061) (Tr.node (17179869184,
    29609513910) (Tr.node (17179869184, 29450136632) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29506155283) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29974779903) (Tr.node (17179869184, 29479068120) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551483975) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29409552919) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115644 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115643 tailBranch107963

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115645 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch111804 tailBranch115644

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31726311684)`. -/
def tailBranch115658 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31726311684) (Tr.node (17179869184, 30289183838) (Tr.node (17179869184,
    29609494634) (Tr.node (17179869184, 29450136252) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29506126047) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29974217455) (Tr.node (17179869184, 29479039825) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551483957) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29409533014) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115659 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115658 tailBranch107978

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115660 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch111819 tailBranch115659

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31725790721)`. -/
def tailBranch115673 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31725790721) (Tr.node (17179869184, 30287060783) (Tr.node (17179869184,
    29609483675) (Tr.node (17179869184, 29450136181) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29506090494) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29973735560) (Tr.node (17179869184, 29479006723) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551483938) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29409515632) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115674 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115673 tailBranch107993

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115675 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch111834 tailBranch115674

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31725270609)`. -/
def tailBranch115688 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31725270609) (Tr.node (17179869184, 30284939026) (Tr.node (17179869184,
    29609472718) (Tr.node (17179869184, 29450136111) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29506054947) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29973253847) (Tr.node (17179869184, 29478973626) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551483920) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29409498252) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115689 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115688 tailBranch108008

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115690 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch111849 tailBranch115689

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31725223034)`. -/
def tailBranch115703 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31725223034) (Tr.node (17179869184, 30282469874) (Tr.node (17179869184,
    29609453463) (Tr.node (17179869184, 29450136103) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29506019407) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29972692096) (Tr.node (17179869184, 29478945343) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551483142) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29409483224) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115704 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115703 tailBranch108023

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115705 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch111864 tailBranch115704

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31724705792)`. -/
def tailBranch115718 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31724705792) (Tr.node (17179869184, 30280002230) (Tr.node (17179869184,
    29609423592) (Tr.node (17179869184, 29450136033) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29505990188) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29972130556) (Tr.node (17179869184, 29478912256) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551480491) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29409465848) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115719 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115718 tailBranch108038

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115720 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch111879 tailBranch115719

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31724658016)`. -/
def tailBranch115733 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31724658016) (Tr.node (17179869184, 30277883946) (Tr.node (17179869184,
    29609404344) (Tr.node (17179869184, 29450136026) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29505966670) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29971649327) (Tr.node (17179869184, 29478879175) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551474854) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29409450823) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115734 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115733 tailBranch108053

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115735 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch111894 tailBranch115734

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31724610319)`. -/
def tailBranch115748 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31724610319) (Tr.node (17179869184, 30275766953) (Tr.node (17179869184,
    29609385102) (Tr.node (17179869184, 29450136018) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29505943157) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29971168279) (Tr.node (17179869184, 29478846098) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551469218) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29409435799) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115749 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115748 tailBranch108068

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115750 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch111909 tailBranch115749

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31724532263)`. -/
def tailBranch115763 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31724532263) (Tr.node (17179869184, 30273971907) (Tr.node (17179869184,
    29609355261) (Tr.node (17179869184, 29450136011) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29505924723) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29970761240) (Tr.node (17179869184, 29478807846) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551459488) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29409418430) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115764 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115763 tailBranch108083

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115765 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch111924 tailBranch115764

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31723930770)`. -/
def tailBranch115778 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31723930770) (Tr.node (17179869184, 30272471924) (Tr.node (17179869184,
    29609325429) (Tr.node (17179869184, 29450135940) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29505910750) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29970421984) (Tr.node (17179869184, 29478769601) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551444555) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29409403409) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115779 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115778 tailBranch108098

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115780 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch111939 tailBranch115779

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31722317537)`. -/
def tailBranch115793 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31722317537) (Tr.node (17179869184, 30271240218) (Tr.node (17179869184,
    29609282696) (Tr.node (17179869184, 29450135933) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29505892324) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29970144297) (Tr.node (17179869184, 29478725807) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551434828) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29409388390) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115794 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115793 tailBranch108113

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115795 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch111954 tailBranch115794

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31720706904)`. -/
def tailBranch115808 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31720706904) (Tr.node (17179869184, 30270009261) (Tr.node (17179869184,
    29609239975) (Tr.node (17179869184, 29450135926) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29505873901) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29969866714) (Tr.node (17179869184, 29478682021) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551425103) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29409373373) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115809 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115808 tailBranch108128

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115810 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch111969 tailBranch115809

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31719098863)`. -/
def tailBranch115823 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31719098863) (Tr.node (17179869184, 30268512353) (Tr.node (17179869184,
    29609210160) (Tr.node (17179869184, 29450135855) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29505859934) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29969527887) (Tr.node (17179869184, 29478643790) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551410182) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29409356013) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115824 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115823 tailBranch108143

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115825 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch111984 tailBranch115824

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31718497546)`. -/
def tailBranch115838 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31718497546) (Tr.node (17179869184, 30267282737) (Tr.node (17179869184,
    29609190931) (Tr.node (17179869184, 29450135848) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29505845969) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29969121769) (Tr.node (17179869184, 29478600017) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551400460) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29409336140) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115839 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115838 tailBranch108158

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115840 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch111999 tailBranch115839

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31718416670)`. -/
def tailBranch115853 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31718416670) (Tr.node (17179869184, 30266053867) (Tr.node (17179869184,
    29609179972) (Tr.node (17179869184, 29450135841) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29505835842) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29968783172) (Tr.node (17179869184, 29478561797) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551390741) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29409318783) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115854 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115853 tailBranch108173

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115855 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch112014 tailBranch115854

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31718335924)`. -/
def tailBranch115868 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31718335924) (Tr.node (17179869184, 30264825743) (Tr.node (17179869184,
    29609169017) (Tr.node (17179869184, 29450135833) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29505825717) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29968444701) (Tr.node (17179869184, 29478523583) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551381023) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29409301428) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115869 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115868 tailBranch108188

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115870 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch112029 tailBranch115869

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31718255307)`. -/
def tailBranch115883 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31718255307) (Tr.node (17179869184, 30263837800) (Tr.node (17179869184,
    29609149809) (Tr.node (17179869184, 29450135763) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29505818813) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29968106357) (Tr.node (17179869184, 29478490542) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551375391) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29409281563) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115884 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115883 tailBranch108203

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115885 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch112044 tailBranch115884

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31718214012)`. -/
def tailBranch115898 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31718214012) (Tr.node (17179869184, 30262850455) (Tr.node (17179869184,
    29609130606) (Tr.node (17179869184, 29450135693) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29505811909) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29967829266) (Tr.node (17179869184, 29478452340) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551372736) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29409259017) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115899 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115898 tailBranch108218

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115900 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch112059 tailBranch115899

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31718134091)`. -/
def tailBranch115913 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31718134091) (Tr.node (17179869184, 30262076688) (Tr.node (17179869184,
    29609111409) (Tr.node (17179869184, 29450135686) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29505801791) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29967552279) (Tr.node (17179869184, 29478408604) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551371951) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29409239156) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115914 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115913 tailBranch108233

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115915 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch112074 tailBranch115914

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31718054298)`. -/
def tailBranch115928 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31718054298) (Tr.node (17179869184, 30261303390) (Tr.node (17179869184,
    29609092216) (Tr.node (17179869184, 29450135678) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29505791674) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29967275395) (Tr.node (17179869184, 29478364874) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551371166) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29409219297) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115929 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115928 tailBranch108248

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115930 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch112089 tailBranch115929

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31718013822)`. -/
def tailBranch115943 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31718013822) (Tr.node (17179869184, 30260318109) (Tr.node (17179869184,
    29609062494) (Tr.node (17179869184, 29450135608) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29505784773) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29967053534) (Tr.node (17179869184, 29478326687) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551370381) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29409201951) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115944 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115943 tailBranch108263

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115945 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch112104 tailBranch115944

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31717973411)`. -/
def tailBranch115958 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31717973411) (Tr.node (17179869184, 30259545625) (Tr.node (17179869184,
    29609019957) (Tr.node (17179869184, 29450135230) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29505777873) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29966880573) (Tr.node (17179869184, 29478282971) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551370360) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29409186947) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115959 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115958 tailBranch108278

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115960 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch112119 tailBranch115959

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31717894856)`. -/
def tailBranch115973 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31717894856) (Tr.node (17179869184, 30258959871) (Tr.node (17179869184,
    29608977430) (Tr.node (17179869184, 29450135160) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29505770975) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29966750402) (Tr.node (17179869184, 29478239261) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551369576) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29409174115) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115974 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115973 tailBranch108293

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115975 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch112134 tailBranch115974

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31717816426)`. -/
def tailBranch115988 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31717816426) (Tr.node (17179869184, 30258374470) (Tr.node (17179869184,
    29608934916) (Tr.node (17179869184, 29450135090) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29505764077) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29966620279) (Tr.node (17179869184, 29478195558) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551368792) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29409161284) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115989 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115988 tailBranch108308

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch115990 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch112149 tailBranch115989

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31717776812)`. -/
def tailBranch116003 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31717776812) (Tr.node (17179869184, 30257603624) (Tr.node (17179869184,
    29608905216) (Tr.node (17179869184, 29450135083) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29505753972) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29966447545) (Tr.node (17179869184, 29478151861) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551368772) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29409148455) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch116004 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116003 tailBranch108323

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch116005 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch112164 tailBranch116004

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31717319015)`. -/
def tailBranch116018 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31717319015) (Tr.node (17179869184, 30257018825) (Tr.node (17179869184,
    29608862728) (Tr.node (17179869184, 29450135013) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29505740048) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29966274876) (Tr.node (17179869184, 29478113699) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551367988) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29409137627) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch116019 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116018 tailBranch108338

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch116020 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch112179 tailBranch116019

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31715990344)`. -/
def tailBranch116033 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31715990344) (Tr.node (17179869184, 30256249027) (Tr.node (17179869184,
    29608833042) (Tr.node (17179869184, 29450134943) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29505721699) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29966144869) (Tr.node (17179869184, 29478070016) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551367968) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29409128630) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch116034 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116033 tailBranch108353

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch116035 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch112194 tailBranch116034

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31714663761)`. -/
def tailBranch116048 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31714663761) (Tr.node (17179869184, 30255479693) (Tr.node (17179869184,
    29608803363) (Tr.node (17179869184, 29450134873) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29505703352) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29966014911) (Tr.node (17179869184, 29478026340) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551367947) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29409119634) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch116049 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116048 tailBranch108368

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch116050 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch112209 tailBranch116049

end TernaryGoldbach.MinorArcs.G2TailNum
