/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Trie016
public import LeanPool.TernaryGoldbach.MinorArcs.T2Kernel

/-! # Shared branches of the rounded tail weights -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.G2TailNum

open TernaryGoldbach.MinorArcs.T2K (Tr)

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32846350048)`. -/
def tailBranch77317 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32846350048) (Tr.node (17179869184, 30927327082) (Tr.node (17179869184,
    30121850944) (Tr.node (17179869184, 29587260383) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502632306) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29780372261) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524712782) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30337987445) (Tr.node (17179869184, 29613000568) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514163709) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30001100706) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552010498) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32837253338)`. -/
def tailBranch77331 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32837253338) (Tr.node (17179869184, 30926644452) (Tr.node (17179869184,
    30121620847) (Tr.node (17179869184, 29587159732) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502631999) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29780338255) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524708488) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30337983948) (Tr.node (17179869184, 29612919929) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514134304) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30001083638) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552001778) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32828175679)`. -/
def tailBranch77345 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32828175679) (Tr.node (17179869184, 30925497339) (Tr.node (17179869184,
    30121464742) (Tr.node (17179869184, 29587076940) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502631996) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29780285374) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524704194) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30337978756) (Tr.node (17179869184, 29612839312) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514098324) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30001066576) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29551997058) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32822976804)`. -/
def tailBranch77359 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32822976804) (Tr.node (17179869184, 30924351384) (Tr.node (17179869184,
    30121368268) (Tr.node (17179869184, 29586976343) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502631788) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29780232510) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524702215) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30337937520) (Tr.node (17179869184, 29612758718) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514062351) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30001061605) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29551995119) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32813946156)`. -/
def tailBranch77373 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32813946156) (Tr.node (17179869184, 30923670003) (Tr.node (17179869184,
    30121317107) (Tr.node (17179869184, 29586893587) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502631580) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29780198526) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524697924) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30337896311) (Tr.node (17179869184, 29612656380) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514019146) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30001056636) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29551993180) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32804934303)`. -/
def tailBranch77387 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32804934303) (Tr.node (17179869184, 30922989309) (Tr.node (17179869184,
    30121265972) (Tr.node (17179869184, 29586810852) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502631372) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29780164553) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524693634) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30337855129) (Tr.node (17179869184, 29612554071) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29513975948) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30001051669) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29551991242) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32799754090)`. -/
def tailBranch77401 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32799754090) (Tr.node (17179869184, 30921847866) (Tr.node (17179869184,
    30121245847) (Tr.node (17179869184, 29586710338) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502631370) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29780111755) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524691655) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30337849914) (Tr.node (17179869184, 29612473534) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29513924862) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30001046704) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29551990866) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32797342132)`. -/
def tailBranch77415 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32797342132) (Tr.node (17179869184, 30921168136) (Tr.node (17179869184,
    30121194781) (Tr.node (17179869184, 29586590329) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502631063) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29780058975) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524687367) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30337846512) (Tr.node (17179869184, 29612371289) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29513865230) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30001029700) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29551990839) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32792190115)`. -/
def tailBranch77429 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32792190115) (Tr.node (17179869184, 30920029508) (Tr.node (17179869184,
    30121098675) (Tr.node (17179869184, 29586470349) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502631061) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29780025025) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524685389) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30337841316) (Tr.node (17179869184, 29612269073) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29513796394) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30001024736) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29551989947) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32787048732)`. -/
def tailBranch77443 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32787048732) (Tr.node (17179869184, 30918892023) (Tr.node (17179869184,
    30121002617) (Tr.node (17179869184, 29586350399) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502631059) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779991086) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524683411) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30337836124) (Tr.node (17179869184, 29612166885) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29513727571) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30001019773) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29551989055) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32784642515)`. -/
def tailBranch77457 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32784642515) (Tr.node (17179869184, 30918213536) (Tr.node (17179869184,
    30120847523) (Tr.node (17179869184, 29586249970) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502630851) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779971822) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524682860) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30337795254) (Tr.node (17179869184, 29612086421) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29513667967) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30001002803) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29551988163) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32782241245)`. -/
def tailBranch77471 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32782241245) (Tr.node (17179869184, 30917078845) (Tr.node (17179869184,
    30120751535) (Tr.node (17179869184, 29586167324) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502629930) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779963100) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524682309) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30337790056) (Tr.node (17179869184, 29612025078) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29513599170) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30000997841) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29551988135) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32777144720)`. -/
def tailBranch77485 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32777144720) (Tr.node (17179869184, 30915945290) (Tr.node (17179869184,
    30120655593) (Tr.node (17179869184, 29586066949) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502627788) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779960794) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524682303) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30337786715) (Tr.node (17179869184, 29611980257) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29513530385) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30000992881) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29551987762) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32772058629)`. -/
def tailBranch77499 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32772058629) (Tr.node (17179869184, 30914812869) (Tr.node (17179869184,
    30120559699) (Tr.node (17179869184, 29585966600) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502625646) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779958489) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524682297) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30337783376) (Tr.node (17179869184, 29611935448) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29513461612) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30000987923) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29551987388) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32769663118)`. -/
def tailBranch77513 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32769663118) (Tr.node (17179869184, 30914135901) (Tr.node (17179869184,
    30120463852) (Tr.node (17179869184, 29585846822) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502624725) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779949781) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524681956) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30337778214) (Tr.node (17179869184, 29611874166) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29513382998) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30000970997) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29551985461) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32767272492)`. -/
def tailBranch77527 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32767272492) (Tr.node (17179869184, 30913797305) (Tr.node (17179869184,
    30120309272) (Tr.node (17179869184, 29585746517) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502622585) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779941076) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524680401) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30337737686) (Tr.node (17179869184, 29611829379) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29513314248) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30000954078) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29551985088) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32762230327)`. -/
def tailBranch77541 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32762230327) (Tr.node (17179869184, 30913122080) (Tr.node (17179869184,
    30120213494) (Tr.node (17179869184, 29585646237) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502621664) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779932374) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524680060) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30337732518) (Tr.node (17179869184, 29611768136) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29513235663) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30000949119) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29551983162) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32757198399)`. -/
def tailBranch77555 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32757198399) (Tr.node (17179869184, 30912447528) (Tr.node (17179869184,
    30120117763) (Tr.node (17179869184, 29585545981) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502620743) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779923675) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524679719) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30337727353) (Tr.node (17179869184, 29611706911) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29513157092) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30000944162) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29551981237) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32754813550)`. -/
def tailBranch77569 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32754813550) (Tr.node (17179869184, 30912109387) (Tr.node (17179869184,
    30120066750) (Tr.node (17179869184, 29585445750) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502619823) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779921368) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524679713) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30337686974) (Tr.node (17179869184, 29611662153) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29513068037) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30000939207) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29551980864) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32749808279)`. -/
def tailBranch77583 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32749808279) (Tr.node (17179869184, 30911436565) (Tr.node (17179869184,
    30119971140) (Tr.node (17179869184, 29585363232) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502619615) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779912677) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524679372) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30337578168) (Tr.node (17179869184, 29611600967) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29512989492) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30000939090) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29551980490) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32744813111)`. -/
def tailBranch77597 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32744813111) (Tr.node (17179869184, 30910316054) (Tr.node (17179869184,
    30119817101) (Tr.node (17179869184, 29585263055) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502618695) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779893526) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524679031) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30337469435) (Tr.node (17179869184, 29611556229) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29512900470) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30000936724) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29551978567) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32739828003)`. -/
def tailBranch77611 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32739828003) (Tr.node (17179869184, 30909196653) (Tr.node (17179869184,
    30119663138) (Tr.node (17179869184, 29585162902) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502617775) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779874381) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524678691) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30337360772) (Tr.node (17179869184, 29611511504) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29512811464) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30000934360) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29551976645) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32737449453)`. -/
def tailBranch77625 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32737449453) (Tr.node (17179869184, 30908525056) (Tr.node (17179869184,
    30119437033) (Tr.node (17179869184, 29585043398) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502616856) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779865693) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524677140) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30337252182) (Tr.node (17179869184, 29611450379) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29512711333) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30000934243) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29551976271) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32732490496)`. -/
def tailBranch77639 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32732490496) (Tr.node (17179869184, 30908186943) (Tr.node (17179869184,
    30119211040) (Tr.node (17179869184, 29584902846) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502616647) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779846565) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524673507) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30337042517) (Tr.node (17179869184, 29611405675) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29512611221) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30000931883) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29551976244) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32724029700)`. -/
def tailBranch77653 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32724029700) (Tr.node (17179869184, 30907517058) (Tr.node (17179869184,
    30119057240) (Tr.node (17179869184, 29584783396) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502616645) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779812939) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524671957) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30336934013) (Tr.node (17179869184, 29611374821) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29512499336) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30000929524) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29551975364) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32715585808)`. -/
def tailBranch77667 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32715585808) (Tr.node (17179869184, 30906847835) (Tr.node (17179869184,
    30118903515) (Tr.node (17179869184, 29584663975) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502616643) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779779324) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524670408) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30336825581) (Tr.node (17179869184, 29611343975) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29512387472) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30000927165) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29551974485) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32710644406)`. -/
def tailBranch77681 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32710644406) (Tr.node (17179869184, 30906510179) (Tr.node (17179869184,
    30118808031) (Tr.node (17179869184, 29584523537) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502616342) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779727176) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524670067) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30336717219) (Tr.node (17179869184, 29611313137) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29512287409) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30000915537) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29551974458) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32708264387)`. -/
def tailBranch77695 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32708264387) (Tr.node (17179869184, 30906172856) (Tr.node (17179869184,
    30118654489) (Tr.node (17179869184, 29584383133) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502616340) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779693577) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524668518) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30336676774) (Tr.node (17179869184, 29611268496) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29512198484) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30000903914) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29551974431) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32703348586)`. -/
def tailBranch77709 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32703348586) (Tr.node (17179869184, 30906054084) (Tr.node (17179869184,
    30118559074) (Tr.node (17179869184, 29584263790) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502616039) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779674460) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524664891) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30336568609) (Tr.node (17179869184, 29611223867) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29512120038) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30000876026) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29551974404) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32698442530)`. -/
def tailBranch77723 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32698442530) (Tr.node (17179869184, 30905935429) (Tr.node (17179869184,
    30118463705) (Tr.node (17179869184, 29584144476) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502615738) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779655349) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524661264) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30336460515) (Tr.node (17179869184, 29611179250) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29512041606) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30000848148) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29551974378) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32696068409)`. -/
def tailBranch77737 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32696068409) (Tr.node (17179869184, 30905816890) (Tr.node (17179869184,
    30118310452) (Tr.node (17179869184, 29584004186) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502615438) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779646651) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524659716) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30336252346) (Tr.node (17179869184, 29611134646) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29511963188) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30000797040) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29551973500) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32691187588)`. -/
def tailBranch77751 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32691187588) (Tr.node (17179869184, 30905481696) (Tr.node (17179869184,
    30118085729) (Tr.node (17179869184, 29583841234) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502615137) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779644317) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524656091) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30336044312) (Tr.node (17179869184, 29611073729) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29511894581) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30000769177) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29551970578) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32686316385)`. -/
def tailBranch77765 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32686316385) (Tr.node (17179869184, 30905363231) (Tr.node (17179869184,
    30117861116) (Tr.node (17179869184, 29583653936) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502615135) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779635627) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524649522) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30335936321) (Tr.node (17179869184, 29610993975) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29511816193) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30000718119) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29551969701) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32681454761)`. -/
def tailBranch77779 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32681454761) (Tr.node (17179869184, 30905244883) (Tr.node (17179869184,
    30117636612) (Tr.node (17179869184, 29583466683) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502615133) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779626940) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524642953) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30335828400) (Tr.node (17179869184, 29610914243) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29511737818) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30000667081) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29551968824) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32673236257)`. -/
def tailBranch77793 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32673236257) (Tr.node (17179869184, 30905232772) (Tr.node (17179869184,
    30117327263) (Tr.node (17179869184, 29583253417) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502614832) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779618256) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524639330) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30335787871) (Tr.node (17179869184, 29610853367) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29511649018) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30000585930) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29551968797) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32668387953)`. -/
def tailBranch77807 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32668387953) (Tr.node (17179869184, 30905217529) (Tr.node (17179869184,
    30116919601) (Tr.node (17179869184, 29583012459) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502613732) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779599207) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524637781) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30335782352) (Tr.node (17179869184, 29610792509) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29511570669) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30000534921) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29551968770) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch77821 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32666017655) (Tr.node (17179869184, 30335741910) (Tr.node
    (17179869184, 29610747950) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29511481902) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30000507074) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551967894) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30905090426) (Tr.node (17179869184, 29779590526) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524637438) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30116400198) (Tr.node (17179869184, 29502611329) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29582771559) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch77835 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32663651982) (Tr.node (17179869184, 30335701493) (Tr.node
    (17179869184, 29610703404) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29511393151) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30000479238) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551967018) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30904963446) (Tr.node (17179869184, 29779581848) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524637095) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30115881048) (Tr.node (17179869184, 29502608926) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29582530719) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch77849 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32661290916) (Tr.node (17179869184, 30335594194) (Tr.node
    (17179869184, 29610672607) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29511293339) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30000467585) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551964105) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30904836590) (Tr.node (17179869184, 29779579509) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524636752) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30115236893) (Tr.node (17179869184, 29502607826) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29582317641) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch77863 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32660515291) (Tr.node (17179869184, 30335388143) (Tr.node
    (17179869184, 29610653024) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29511193545) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30000465174) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551963229) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30904709858) (Tr.node (17179869184, 29779570839) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524636747) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30114593052) (Tr.node (17179869184, 29502605424) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29582076925) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch77877 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32660463599) (Tr.node (17179869184, 30335182226) (Tr.node
    (17179869184, 29610622247) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29511093768) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30000465080) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551963202) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30904694465) (Tr.node (17179869184, 29779562172) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524636404) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30113811014) (Tr.node (17179869184, 29502603023) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29581806901) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch77891 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32660412007) (Tr.node (17179869184, 30334976442) (Tr.node
    (17179869184, 29610591480) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29510994010) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30000464986) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551963175) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30904679087) (Tr.node (17179869184, 29779553508) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524636062) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30113029358) (Tr.node (17179869184, 29502600622) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29581536943) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch77905 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32660234107) (Tr.node (17179869184, 30334640521) (Tr.node
    (17179869184, 29610547016) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29510882558) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30000464892) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551962300) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30904663725) (Tr.node (17179869184, 29779551168) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524635719) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30112386329) (Tr.node (17179869184, 29502596421) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29581296389) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch77919 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32660183280) (Tr.node (17179869184, 30334434930) (Tr.node
    (17179869184, 29610516262) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29510758769) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30000460215) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551962273) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30904537963) (Tr.node (17179869184, 29779548829) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524635714) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30111868293) (Tr.node (17179869184, 29502592221) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29581026570) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch77933 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32660007112) (Tr.node (17179869184, 30334327727) (Tr.node
    (17179869184, 29610485517) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29510647355) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30000444079) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551961908) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30904195896) (Tr.node (17179869184, 29779540179) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524635372) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30111461651) (Tr.node (17179869184, 29502585721) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29580786126) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch77947 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32659831283) (Tr.node (17179869184, 30334220593) (Tr.node
    (17179869184, 29610454780) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29510535960) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30000427949) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551961543) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30903854160) (Tr.node (17179869184, 29779531532) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524635030) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30111055207) (Tr.node (17179869184, 29502579223) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29580545741) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch77961 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32659781853) (Tr.node (17179869184, 30334179952) (Tr.node
    (17179869184, 29610435216) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29510436280) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30000393514) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551961178) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30903191503) (Tr.node (17179869184, 29779512602) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524633488) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30110648960) (Tr.node (17179869184, 29502569927) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29580333013) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch77975 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32659732517) (Tr.node (17179869184, 30334073010) (Tr.node
    (17179869184, 29610424307) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29510324926) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30000377391) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551961151) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30902103550) (Tr.node (17179869184, 29779479423) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524631947) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30110242911) (Tr.node (17179869184, 29502557337) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29580146240) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch77989 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32658993817) (Tr.node (17179869184, 30334032388) (Tr.node
    (17179869184, 29610404756) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29510213593) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30000342992) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551960280) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30901016647) (Tr.node (17179869184, 29779428037) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524628346) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30109726360) (Tr.node (17179869184, 29502548044) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29579959512) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch78003 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32658256525) (Tr.node (17179869184, 30333991793) (Tr.node
    (17179869184, 29610385211) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29510102279) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30000308606) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551959410) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30899930794) (Tr.node (17179869184, 29779376668) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524624745) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30109210060) (Tr.node (17179869184, 29502538752) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29579772830) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch78017 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32657520636) (Tr.node (17179869184, 30333985973) (Tr.node
    (17179869184, 29610374307) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29509978660) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30000249144) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551959382) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30899269614) (Tr.node (17179869184, 29779343511) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524623204) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30108694011) (Tr.node (17179869184, 29502532257) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29579610380) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch78031 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32657470058) (Tr.node (17179869184, 30333980156) (Tr.node
    (17179869184, 29610369538) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29509867384) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30000189704) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551958512) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30898186309) (Tr.node (17179869184, 29779324588) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524622861) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30108054550) (Tr.node (17179869184, 29502528058) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29579470468) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch78045 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32657305508) (Tr.node (17179869184, 30333977790) (Tr.node
    (17179869184, 29610358642) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29509767797) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30000130288) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551958485) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30896578306) (Tr.node (17179869184, 29779305671) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524622856) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30107538944) (Tr.node (17179869184, 29502525656) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29579308103) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch78059 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32657141270) (Tr.node (17179869184, 30333975426) (Tr.node
    (17179869184, 29610347749) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29509668228) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30000070895) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551958458) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30894971849) (Tr.node (17179869184, 29779286761) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524622851) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30107023588) (Tr.node (17179869184, 29502523254) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29579145777) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch78073 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32656977342) (Tr.node (17179869184, 30333945411) (Tr.node
    (17179869184, 29610328244) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29509579693) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29999979706) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551958431) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30893890756) (Tr.node (17179869184, 29779253662) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524622509) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30106618563) (Tr.node (17179869184, 29502522150) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29578983491) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch78087 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32656928727) (Tr.node (17179869184, 30333943042) (Tr.node
    (17179869184, 29610297644) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29509491173) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29999849965) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551958403) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30893230619) (Tr.node (17179869184, 29779234760) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524622504) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30106103762) (Tr.node (17179869184, 29502521846) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29578821244) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch78101 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32656880203) (Tr.node (17179869184, 30333937305) (Tr.node
    (17179869184, 29610253469) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29509413032) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29999758833) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551957535) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30892887627) (Tr.node (17179869184, 29779226098) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524622499) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30105699079) (Tr.node (17179869184, 29502520742) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29578681481) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch78115 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32656831770) (Tr.node (17179869184, 30333931571) (Tr.node
    (17179869184, 29610209306) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29509334904) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29999667737) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551956668) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30892544963) (Tr.node (17179869184, 29779217438) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524622494) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30105294592) (Tr.node (17179869184, 29502519639) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29578541752) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch78129 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32656671888) (Tr.node (17179869184, 30333925841) (Tr.node
    (17179869184, 29610178725) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29509266502) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29999538179) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551953787) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30891887422) (Tr.node (17179869184, 29779215067) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524622153) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30104986810) (Tr.node (17179869184, 29502518536) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29578422811) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch78143 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32656624145) (Tr.node (17179869184, 30333923502) (Tr.node
    (17179869184, 29610159231) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29509207175) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29999363441) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551952919) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30891545161) (Tr.node (17179869184, 29779215048) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524622148) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30104679176) (Tr.node (17179869184, 29502518231) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29578283155) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch78157 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32656465780) (Tr.node (17179869184, 30333893822) (Tr.node
    (17179869184, 29610148335) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29509138799) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29999188770) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551950040) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30891415846) (Tr.node (17179869184, 29779213452) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524621807) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30104275374) (Tr.node (17179869184, 29502518228) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29578164266) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch78171 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32656307711) (Tr.node (17179869184, 30333864161) (Tr.node
    (17179869184, 29610137442) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29509070435) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29999014166) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551947161) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30891286653) (Tr.node (17179869184, 29779211857) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524621466) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30103871767) (Tr.node (17179869184, 29502518225) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29578045407) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch78185 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32655287570) (Tr.node (17179869184, 30333861811) (Tr.node
    (17179869184, 29610126552) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29509011136) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29998884760) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551941102) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30890945871) (Tr.node (17179869184, 29779204767) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524621124) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30103359151) (Tr.node (17179869184, 29502518028) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29577945626) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch78199 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32652662568) (Tr.node (17179869184, 30333832216) (Tr.node
    (17179869184, 29610115665) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29508942798) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29998793767) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551938224) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30890605414) (Tr.node (17179869184, 29779188274) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524621120) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30102955884) (Tr.node (17179869184, 29502518025) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29577845870) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch78213 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32650042432) (Tr.node (17179869184, 30333829860) (Tr.node
    (17179869184, 29610096209) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29508883519) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29998664477) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551935347) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30889954046) (Tr.node (17179869184, 29779158473) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524620597) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30102552811) (Tr.node (17179869184, 29502518022) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29577727107) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch78227 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32647427143) (Tr.node (17179869184, 30333827507) (Tr.node
    (17179869184, 29610076758) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29508824251) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29998535237) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551932470) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30889303298) (Tr.node (17179869184, 29779128683) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524620075) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30102149931) (Tr.node (17179869184, 29502518020) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29577608372) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch78241 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32646407725) (Tr.node (17179869184, 30333821925) (Tr.node
    (17179869184, 29610065876) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29508764993) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29998361064) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551931602) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30888653167) (Tr.node (17179869184, 29779081702) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524620070) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30101638470) (Tr.node (17179869184, 29502517716) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29577489666) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch78255 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32643805683) (Tr.node (17179869184, 30333816347) (Tr.node
    (17179869184, 29610061089) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29508714142) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29998135310) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551931574) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30887594671) (Tr.node (17179869184, 29779013649) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524620065) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30101005609) (Tr.node (17179869184, 29502517412) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29577389994) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch78269 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32638902624) (Tr.node (17179869184, 30333814013) (Tr.node
    (17179869184, 29610059927) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29508654906) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29997961254) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551931219) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30886945432) (Tr.node (17179869184, 29778920646) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524619543) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30100373053) (Tr.node (17179869184, 29502517109) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29577271350) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch78283 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32634008570) (Tr.node (17179869184, 30333811680) (Tr.node
    (17179869184, 29610058766) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29508595681) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29997787264) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551930864) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30886296807) (Tr.node (17179869184, 29778827673) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524619022) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30099740801) (Tr.node (17179869184, 29502516805) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29577152735) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch78297 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32626114751) (Tr.node (17179869184, 30333806136) (Tr.node
    (17179869184, 29610058765) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29508544855) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29997658193) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551930836) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30885956881) (Tr.node (17179869184, 29778734730) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524617133) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30099230157) (Tr.node (17179869184, 29502515707) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29577013519) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch78311 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32614522438) (Tr.node (17179869184, 30333803814) (Tr.node
    (17179869184, 29610058764) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29508485652) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29997484356) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551930482) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30885617277) (Tr.node (17179869184, 29778613007) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524613027) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30098828046) (Tr.node (17179869184, 29502515404) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29576894957) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch78325 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32606651331) (Tr.node (17179869184, 30333774683) (Tr.node
    (17179869184, 29610057466) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29508417439) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29997355368) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551928639) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30885486848) (Tr.node (17179869184, 29778458652) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524611139) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30098521432) (Tr.node (17179869184, 29502515401) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29576776424) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch78339 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32598794574) (Tr.node (17179869184, 30333745571) (Tr.node
    (17179869184, 29610056167) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29508349237) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29997226430) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551926796) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30885356543) (Tr.node (17179869184, 29778304346) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524609250) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30098214965) (Tr.node (17179869184, 29502515398) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29576657919) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch78353 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32590952115) (Tr.node (17179869184, 30333716477) (Tr.node
    (17179869184, 29610051120) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29508290063) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29997097542) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551926442) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30885018383) (Tr.node (17179869184, 29778182721) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524607363) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30097990919) (Tr.node (17179869184, 29502515202) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29576518853) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch78367 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32583123902) (Tr.node (17179869184, 30333714139) (Tr.node
    (17179869184, 29610049822) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29508230899) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29997006741) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551924600) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30884680542) (Tr.node (17179869184, 29778089876) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524606841) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30097836351) (Tr.node (17179869184, 29502515199) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29576400401) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch78381 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32571665895) (Tr.node (17179869184, 30333711802) (Tr.node
    (17179869184, 29610044779) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29508162737) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29996877967) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551924246) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30884038858) (Tr.node (17179869184, 29778021916) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524604954) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30097738353) (Tr.node (17179869184, 29502515197) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29576300901) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch78395 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32560228626) (Tr.node (17179869184, 30333709466) (Tr.node
    (17179869184, 29610039738) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29508094587) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29996749244) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551923891) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30883397777) (Tr.node (17179869184, 29777953977) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524603068) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30097640403) (Tr.node (17179869184, 29502515194) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29576201425) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch78409 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32544505313) (Tr.node (17179869184, 30333704065) (Tr.node
    (17179869184, 29610034698) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29508035451) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29996620569) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551922052) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30882357859) (Tr.node (17179869184, 29777861239) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524602545) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30097586114) (Tr.node (17179869184, 29502514998) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29576083069) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch78423 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32523834505) (Tr.node (17179869184, 30333701740) (Tr.node
    (17179869184, 29610029660) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29507967327) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29996447414) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551920213) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30880824122) (Tr.node (17179869184, 29777768530) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524600660) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30097488281) (Tr.node (17179869184, 29502514995) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29575983637) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch78437 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32508159466) (Tr.node (17179869184, 30333672914) (Tr.node
    (17179869184, 29610024622) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29507899214) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29996223229) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551915733) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30879785734) (Tr.node (17179869184, 29777700642) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524600138) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30097434027) (Tr.node (17179869184, 29502514800) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29575865342) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch78451 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32492512595) (Tr.node (17179869184, 30333644106) (Tr.node
    (17179869184, 29610019587) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29507831114) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29995999129) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551911254) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30878748318) (Tr.node (17179869184, 29777632776) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524599616) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30097379798) (Tr.node (17179869184, 29502514605) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29575747076) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch78465 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32481142545) (Tr.node (17179869184, 30333559414) (Tr.node
    (17179869184, 29610018287) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29507753399) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29995717511) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551906776) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30877219895) (Tr.node (17179869184, 29777540174) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524599611) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30097356344) (Tr.node (17179869184, 29502513727) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29575647707) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch78479 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32469792853) (Tr.node (17179869184, 30333389540) (Tr.node
    (17179869184, 29610016987) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29507685321) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29995371862) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551898506) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30875106814) (Tr.node (17179869184, 29777419018) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524599605) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30097350942) (Tr.node (17179869184, 29502513532) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29575529503) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch78493 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32454246221) (Tr.node (17179869184, 30333105298) (Tr.node
    (17179869184, 29610011958) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29507617255) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29995090436) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551890238) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30872995704) (Tr.node (17179869184, 29777326466) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524599084) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30097327522) (Tr.node (17179869184, 29502512654) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29575430178) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch78507 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32438727327) (Tr.node (17179869184, 30332821236) (Tr.node
    (17179869184, 29610006931) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29507549201) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29994809118) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551881971) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30870886563) (Tr.node (17179869184, 29777233944) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524598563) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30097304114) (Tr.node (17179869184, 29502511776) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29575330876) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch78521 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32427424472) (Tr.node (17179869184, 30332651557) (Tr.node
    (17179869184, 29609995751) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29507490136) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29994585344) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551868766) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30869362333) (Tr.node (17179869184, 29777166150) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524598557) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30097280716) (Tr.node (17179869184, 29502509726) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29575248797) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch78535 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32411968779) (Tr.node (17179869184, 30332367934) (Tr.node
    (17179869184, 29609975999) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29507439422) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29994361656) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551849472) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30867257704) (Tr.node (17179869184, 29777119236) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524598225) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30097226749) (Tr.node (17179869184, 29502508849) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29575149548) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch78549 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32400699222) (Tr.node (17179869184, 30332084490) (Tr.node
    (17179869184, 29609964823) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29507396419) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29994080708) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551836271) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30865155031) (Tr.node (17179869184, 29777072336) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524598220) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30097203362) (Tr.node (17179869184, 29502506800) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29575031510) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch78563 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32389449628) (Tr.node (17179869184, 30331801223) (Tr.node
    (17179869184, 29609953651) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29507353424) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29993799867) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551823073) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30863054312) (Tr.node (17179869184, 29777025451) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524598215) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30097179986) (Tr.node (17179869184, 29502504751) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29574913500) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch78577 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32374091743) (Tr.node (17179869184, 30331631785) (Tr.node
    (17179869184, 29609933920) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29507317500) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29993576394) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551814811) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30861534255) (Tr.node (17179869184, 29776978582) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524597883) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30097126131) (Tr.node (17179869184, 29502503873) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29574795519) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch78591 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32354005313) (Tr.node (17179869184, 30331546997) (Tr.node
    (17179869184, 29609903220) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29507274521) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29993295792) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551806551) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30860015607) (Tr.node (17179869184, 29776948718) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524597878) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30097029304) (Tr.node (17179869184, 29502503678) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29574677566) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch78605 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32333954277) (Tr.node (17179869184, 30331517794) (Tr.node
    (17179869184, 29609883498) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29507231550) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29992951614) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551793363) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30858982221) (Tr.node (17179869184, 29776901885) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524597873) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30096877051) (Tr.node (17179869184, 29502503675) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29574578419) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch78619 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32313938511) (Tr.node (17179869184, 30331488609) (Tr.node
    (17179869184, 29609863781) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29507188586) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29992607568) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551780179) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30857949792) (Tr.node (17179869184, 29776855066) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524597868) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30096724870) (Tr.node (17179869184, 29502503672) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29574479297) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch78633 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32298665227) (Tr.node (17179869184, 30331459443) (Tr.node
    (17179869184, 29609852613) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29507152684) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29992327241) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551760926) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30857308183) (Tr.node (17179869184, 29776825222) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524597537) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30096504910) (Tr.node (17179869184, 29502503670) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29574361438) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch78647 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32278728426) (Tr.node (17179869184, 30331456856) (Tr.node
    (17179869184, 29609832910) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29507123207) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29991983484) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551747746) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30856964410) (Tr.node (17179869184, 29776808539) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524597532) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30096285055) (Tr.node (17179869184, 29502503371) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29574223234) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch78661 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32263500940) (Tr.node (17179869184, 30331427752) (Tr.node
    (17179869184, 29609802269) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29507099521) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29991639857) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551739489) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30856620954) (Tr.node (17179869184, 29776778718) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524597014) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30096065304) (Tr.node (17179869184, 29502502290) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29574063076) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch78675 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32248300052) (Tr.node (17179869184, 30331398666) (Tr.node
    (17179869184, 29609771636) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29507075839) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29991296362) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551731235) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30856277815) (Tr.node (17179869184, 29776748907) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524596496) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30095845657) (Tr.node (17179869184, 29502501209) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29573902956) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch78689 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32228484883) (Tr.node (17179869184, 30331314555) (Tr.node
    (17179869184, 29609741012) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29507057312) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29991016394) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551718066) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30855639516) (Tr.node (17179869184, 29776702194) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524594629) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30095693720) (Tr.node (17179869184, 29502498859) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29573719288) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch78703 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32213329380) (Tr.node (17179869184, 30331146993) (Tr.node
    (17179869184, 29609721322) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29507033640) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29990673186) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551698842) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30854615982) (Tr.node (17179869184, 29776634811) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524594111) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30095597004) (Tr.node (17179869184, 29502494752) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29573535663) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch78717 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32198200211) (Tr.node (17179869184, 30330867663) (Tr.node
    (17179869184, 29609710157) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29507015118) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29990260361) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551679622) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30853117635) (Tr.node (17179869184, 29776543002) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524594106) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30095543057) (Tr.node (17179869184, 29502492402) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29573326901) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch78731 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32183097286) (Tr.node (17179869184, 30330588507) (Tr.node
    (17179869184, 29609698995) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29506996600) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29989847692) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551660407) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30851620665) (Tr.node (17179869184, 29776451222) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524594101) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30095489135) (Tr.node (17179869184, 29502490052) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29573118188) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch78745 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32171990666) (Tr.node (17179869184, 30330169553) (Tr.node
    (17179869184, 29609693951) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29506978084) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29989435181) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551634004) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30850125069) (Tr.node (17179869184, 29776383890) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524593584) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30095465537) (Tr.node (17179869184, 29502488971) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29572882751) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch78759 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32160903245) (Tr.node (17179869184, 30329750861) (Tr.node
    (17179869184, 29609688908) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29506954431) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29989092420) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551614795) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30848067728) (Tr.node (17179869184, 29776337214) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524593578) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30095459898) (Tr.node (17179869184, 29502487890) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29572674132) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch78773 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32145893210) (Tr.node (17179869184, 30329472071) (Tr.node
    (17179869184, 29609687581) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29506925014) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29988680251) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551595591) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30845360541) (Tr.node (17179869184, 29776269932) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524593250) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30095454261) (Tr.node (17179869184, 29502485542) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29572490699) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch78787 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32130909033) (Tr.node (17179869184, 30329193454) (Tr.node
    (17179869184, 29609686255) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29506895602) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29988268238) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551576390) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30842655831) (Tr.node (17179869184, 29776202671) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524592922) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30095448627) (Tr.node (17179869184, 29502483194) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29572307310) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch78801 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32111441859) (Tr.node (17179869184, 30328775736) (Tr.node
    (17179869184, 29609686251) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29506871959) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29987780541) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551563234) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30839215049) (Tr.node (17179869184, 29776135432) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524592917) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30095425107) (Tr.node (17179869184, 29502479094) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29572123965) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch78815 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32096501904) (Tr.node (17179869184, 30328191071) (Tr.node
    (17179869184, 29609686248) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29506842559) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29987368815) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551554981) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30836514648) (Tr.node (17179869184, 29776043877) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524592589) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30095419473) (Tr.node (17179869184, 29502472759) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29571964153) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch78829 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32077109655) (Tr.node (17179869184, 30327411721) (Tr.node
    (17179869184, 29609684924) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29506806775) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29986881518) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551541832) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30833080861) (Tr.node (17179869184, 29775924281) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524591107) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30095395987) (Tr.node (17179869184, 29502463703) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29571804380) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch78843 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32057750584) (Tr.node (17179869184, 30326632854) (Tr.node
    (17179869184, 29609683600) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29506770998) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29986394407) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551528686) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30829650206) (Tr.node (17179869184, 29775804723) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524589625) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30095372513) (Tr.node (17179869184, 29502454648) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29571644644) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch78857 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32038424577) (Tr.node (17179869184, 30325631950) (Tr.node
    (17179869184, 29609678578) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29506741610) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29985983094) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551520437) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30825401281) (Tr.node (17179869184, 29775713239) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524588144) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30095366875) (Tr.node (17179869184, 29502442392) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29571506796) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch78871 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32014119823) (Tr.node (17179869184, 30324853922) (Tr.node
    (17179869184, 29609667480) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29506712228) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29985641123) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551515947) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30821156224) (Tr.node (17179869184, 29775621784) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524586662) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30095343434) (Tr.node (17179869184, 29502433340) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29571389212) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch78885 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31994851574) (Tr.node (17179869184, 30324076376) (Tr.node
    (17179869184, 29609647937) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29506676472) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29985362051) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551507703) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30817733517) (Tr.node (17179869184, 29775502358) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524583198) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30095290047) (Tr.node (17179869184, 29502424289) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29571290275) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch78899 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31975616067) (Tr.node (17179869184, 30323299312) (Tr.node
    (17179869184, 29609628399) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29506640722) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29985083085) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551499460) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30814313920) (Tr.node (17179869184, 29775382971) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524579734) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30095236686) (Tr.node (17179869184, 29502415240) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29571191362) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch78913 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31951452875) (Tr.node (17179869184, 30322301328) (Tr.node
    (17179869184, 29609617306) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29506611353) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29984804225) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551494972) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30811625680) (Tr.node (17179869184, 29775231929) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524578253) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30095183350) (Tr.node (17179869184, 29502402993) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29571073872) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch78927 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31932274605) (Tr.node (17179869184, 30321055145) (Tr.node
    (17179869184, 29609612282) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29506587736) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29984462847) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551493106) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30808212986) (Tr.node (17179869184, 29775080935) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524577924) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30095088046) (Tr.node (17179869184, 29502393946) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29570975002) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch78941 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31908201944) (Tr.node (17179869184, 30319533588) (Tr.node
    (17179869184, 29609607260) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29506569244) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29984184176) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551492729) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30803991057) (Tr.node (17179869184, 29774894614) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524576444) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30094938737) (Tr.node (17179869184, 29502384901) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29570876155) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch78955 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31884169911) (Tr.node (17179869184, 30318012972) (Tr.node
    (17179869184, 29609602239) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29506550755) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29983905610) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551492351) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30799772950) (Tr.node (17179869184, 29774708353) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524574964) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30094789498) (Tr.node (17179869184, 29502375857) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29570777332) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch78969 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31865072966) (Tr.node (17179869184, 30316493296) (Tr.node
    (17179869184, 29609600909) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29506527152) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29983564670) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551491974) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30794662946) (Tr.node (17179869184, 29774483107) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524571506) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30094694284) (Tr.node (17179869184, 29502366815) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29570659969) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch78983 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31846008144) (Tr.node (17179869184, 30315249707) (Tr.node
    (17179869184, 29609600905) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29506497815) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29983155113) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551491956) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30788577417) (Tr.node (17179869184, 29774296952) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524568049) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30094545213) (Tr.node (17179869184, 29502354580) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29570561189) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch78997 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31831283967) (Tr.node (17179869184, 30313732086) (Tr.node
    (17179869184, 29609599864) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29506468484) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29982670712) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551491579) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30782497383) (Tr.node (17179869184, 29774071862) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524564592) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30094450065) (Tr.node (17179869184, 29502345540) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29570443886) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch79011 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31816584474) (Tr.node (17179869184, 30312215402) (Tr.node
    (17179869184, 29609598823) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29506439157) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29982186494) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551491202) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30776422834) (Tr.node (17179869184, 29773846843) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524561136) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30094354962) (Tr.node (17179869184, 29502336501) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29570326612) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch79025 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31797630679) (Tr.node (17179869184, 30310398190) (Tr.node
    (17179869184, 29609594390) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29506415568) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29981702458) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551490826) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30769293482) (Tr.node (17179869184, 29773660841) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524559656) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30094259904) (Tr.node (17179869184, 29502324273) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29570227894) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch79039 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31782973620) (Tr.node (17179869184, 30308883198) (Tr.node
    (17179869184, 29609593350) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29506397092) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29981218606) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551490807) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30763228957) (Tr.node (17179869184, 29773435978) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524559327) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30094206608) (Tr.node (17179869184, 29502315237) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29570146129) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch79053 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31772050188) (Tr.node (17179869184, 30307642637) (Tr.node
    (17179869184, 29609593345) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29506383102) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29980809714) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551490431) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30758141499) (Tr.node (17179869184, 29773211185) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524557848) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30094183053) (Tr.node (17179869184, 29502303014) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29570079712) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch79067 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31761144947) (Tr.node (17179869184, 30306402839) (Tr.node
    (17179869184, 29609593341) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29506369115) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29980400977) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551490055) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30753058615) (Tr.node (17179869184, 29772986464) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524556369) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30094159509) (Tr.node (17179869184, 29502290792) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29570013312) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch79081 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31753405657) (Tr.node (17179869184, 30305163805) (Tr.node
    (17179869184, 29609592022) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29506350650) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29979917731) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551488198) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30747012248) (Tr.node (17179869184, 29772719280) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524556040) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30094153705) (Tr.node (17179869184, 29502281759) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29569946927) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch79095 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31748282981) (Tr.node (17179869184, 30303653067) (Tr.node
    (17179869184, 29609587043) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29506327087) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29979434668) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551486342) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30741937654) (Tr.node (17179869184, 29772405991) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524556035) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30094130194) (Tr.node (17179869184, 29502269542) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29569894279) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch79109 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31743168793) (Tr.node (17179869184, 30301844097) (Tr.node
    (17179869184, 29609582064) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29506297809) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29978870988) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551485966) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30737748243) (Tr.node (17179869184, 29772138961) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524556030) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30094124390) (Tr.node (17179869184, 29502253661) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29569853770) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch79123 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31738063066) (Tr.node (17179869184, 30300036239) (Tr.node
    (17179869184, 29609577087) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29506268536) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29978307520) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551485590) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30733562585) (Tr.node (17179869184, 29771872016) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524556026) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30094118589) (Tr.node (17179869184, 29502237783) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29569813272) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch79137 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31732965770) (Tr.node (17179869184, 30298229489) (Tr.node
    (17179869184, 29609566114) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29506239268) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29977657351) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551485571) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30728503263) (Tr.node (17179869184, 29771647586) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524555697) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30094118588) (Tr.node (17179869184, 29502221907) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29569783315) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch79151 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31729921989) (Tr.node (17179869184, 30296098890) (Tr.node
    (17179869184, 29609546809) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29506215720) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29976914352) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551484791) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30722489317) (Tr.node (17179869184, 29771380824) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524554223) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30094118587) (Tr.node (17179869184, 29502209696) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29569742838) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch79165 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31728401067) (Tr.node (17179869184, 30294294165) (Tr.node
    (17179869184, 29609535840) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29506197267) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29976171634) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551484773) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30717438214) (Tr.node (17179869184, 29771156522) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524553894) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30094112542) (Tr.node (17179869184, 29502200668) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29569690268) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch79179 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31726882645) (Tr.node (17179869184, 30292490545) (Tr.node
    (17179869184, 29609524873) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29506178818) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29975429194) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551484754) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30712391619) (Tr.node (17179869184, 29770932291) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524553565) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30094106500) (Tr.node (17179869184, 29502191642) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29569637710) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch79193 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31726358774) (Tr.node (17179869184, 30290985061) (Tr.node
    (17179869184, 29609513910) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29506155283) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29974779903) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551483975) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30708220907) (Tr.node (17179869184, 29770746796) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524553560) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30094106499) (Tr.node (17179869184, 29502182617) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29569597257) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch79207 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31726311684) (Tr.node (17179869184, 30289183838) (Tr.node
    (17179869184, 29609494634) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29506126047) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29974217455) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551483957) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30704841319) (Tr.node (17179869184, 29770596344) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524553232) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30094100468) (Tr.node (17179869184, 29502176294) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29569556813) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch79221 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31725790721) (Tr.node (17179869184, 30287060783) (Tr.node
    (17179869184, 29609483675) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29506090494) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29973735560) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551483938) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30700678768) (Tr.node (17179869184, 29770477252) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524551760) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30094100467) (Tr.node (17179869184, 29502172192) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29569526883) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch79235 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31725270609) (Tr.node (17179869184, 30284939026) (Tr.node
    (17179869184, 29609472718) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29506054947) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29973253847) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551483920) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30696519919) (Tr.node (17179869184, 29770358198) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524550289) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30094100466) (Tr.node (17179869184, 29502168090) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29569496960) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch79236 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75651 tailBranch79235

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch79249 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31725223034) (Tr.node (17179869184, 30282469874) (Tr.node
    (17179869184, 29609453463) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29506019407) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29972692096) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551483142) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30692364764) (Tr.node (17179869184, 29770207909) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524546858) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30094094749) (Tr.node (17179869184, 29502165730) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29569475963) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch79250 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75665 tailBranch79249

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch79263 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31724705792) (Tr.node (17179869184, 30280002230) (Tr.node
    (17179869184, 29609423592) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505990188) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29972130556) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551480491) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30688995197) (Tr.node (17179869184, 29770057668) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524545386) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30094089034) (Tr.node (17179869184, 29502163370) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29569462311) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch79264 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75679 tailBranch79263

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch79277 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31724658016) (Tr.node (17179869184, 30277883946) (Tr.node
    (17179869184, 29609404344) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505966670) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29971649327) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551474854) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30685628619) (Tr.node (17179869184, 29769907474) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524541957) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30094083322) (Tr.node (17179869184, 29502159271) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29569441326) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch79278 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75693 tailBranch79277

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch79291 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31724610319) (Tr.node (17179869184, 30275766953) (Tr.node
    (17179869184, 29609385102) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505943157) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29971168279) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551469218) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30682265024) (Tr.node (17179869184, 29769757328) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524538528) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30094077612) (Tr.node (17179869184, 29502155173) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29569420345) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch79292 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75707 tailBranch79291

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch79305 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31724532263) (Tr.node (17179869184, 30273971907) (Tr.node
    (17179869184, 29609355261) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505924723) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29970761240) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551459488) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30678126765) (Tr.node (17179869184, 29769607228) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524535100) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30094077612) (Tr.node (17179869184, 29502152814) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29569390470) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch79306 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75721 tailBranch79305

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch79319 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31723930770) (Tr.node (17179869184, 30272471924) (Tr.node
    (17179869184, 29609325429) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505910750) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29970421984) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551444555) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30673135217) (Tr.node (17179869184, 29769488353) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524528901) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30094071663) (Tr.node (17179869184, 29502150456) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29569350135) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch79320 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75735 tailBranch79319

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch79333 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31722317537) (Tr.node (17179869184, 30271240218) (Tr.node
    (17179869184, 29609282696) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505892324) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29970144297) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551434828) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30667212179) (Tr.node (17179869184, 29769369514) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524525473) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30094071663) (Tr.node (17179869184, 29502146360) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29569309811) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch79334 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75749 tailBranch79333

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch79347 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31720706904) (Tr.node (17179869184, 30270009261) (Tr.node
    (17179869184, 29609239975) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505873901) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29969866714) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551425103) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30661294371) (Tr.node (17179869184, 29769250713) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524522047) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30094071662) (Tr.node (17179869184, 29502142265) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29569269495) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch79348 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75763 tailBranch79347

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch79361 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31719098863) (Tr.node (17179869184, 30268512353) (Tr.node
    (17179869184, 29609210160) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505859934) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29969527887) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551410182) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30656314456) (Tr.node (17179869184, 29769159449) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524518621) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30094065992) (Tr.node (17179869184, 29502138170) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29569229190) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch79362 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75777 tailBranch79361

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch79375 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31718497546) (Tr.node (17179869184, 30267282737) (Tr.node
    (17179869184, 29609190931) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505845969) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29969121769) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551400460) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30651338930) (Tr.node (17179869184, 29769092083) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524517150) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30094065992) (Tr.node (17179869184, 29502131865) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29569176883) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch79376 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75791 tailBranch79375

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch79389 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31718416670) (Tr.node (17179869184, 30266053867) (Tr.node
    (17179869184, 29609179972) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505835842) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29968783172) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551390741) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30647217520) (Tr.node (17179869184, 29769000884) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524516819) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30094060333) (Tr.node (17179869184, 29502125560) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29569136594) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch79390 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75805 tailBranch79389

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch79403 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31718335924) (Tr.node (17179869184, 30264825743) (Tr.node
    (17179869184, 29609169017) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505825717) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29968444701) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551381023) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30643099737) (Tr.node (17179869184, 29768909714) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524516488) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30094054676) (Tr.node (17179869184, 29502119256) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29569096315) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch79404 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75819 tailBranch79403

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch79417 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31718255307) (Tr.node (17179869184, 30263837800) (Tr.node
    (17179869184, 29609149809) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505818813) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29968106357) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551375391) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30639753085) (Tr.node (17179869184, 29768818573) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524516484) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30094054676) (Tr.node (17179869184, 29502110269) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29569044052) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch79418 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75833 tailBranch79417

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch79431 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31718214012) (Tr.node (17179869184, 30262850455) (Tr.node
    (17179869184, 29609130606) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505811909) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29967829266) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551372736) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30637096546) (Tr.node (17179869184, 29768727460) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524516154) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30094048803) (Tr.node (17179869184, 29502103967) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29568978253) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch79432 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75847 tailBranch79431

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch79445 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31718134091) (Tr.node (17179869184, 30262076688) (Tr.node
    (17179869184, 29609111409) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505801791) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29967552279) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551371951) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30635049519) (Tr.node (17179869184, 29768660172) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524516150) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30094025564) (Tr.node (17179869184, 29502099875) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29568897369) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch79446 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75861 tailBranch79445

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch79459 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31718054298) (Tr.node (17179869184, 30261303390) (Tr.node
    (17179869184, 29609092216) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505791674) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29967275395) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551371166) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30633004288) (Tr.node (17179869184, 29768592904) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524516146) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30094002335) (Tr.node (17179869184, 29502095783) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29568816505) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch79460 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75875 tailBranch79459

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch79473 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31718013822) (Tr.node (17179869184, 30260318109) (Tr.node
    (17179869184, 29609062494) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505784773) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29967053534) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551370381) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30631487499) (Tr.node (17179869184, 29768501893) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524515658) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30093996460) (Tr.node (17179869184, 29502093425) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29568750747) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch79474 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75889 tailBranch79473

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch79487 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31717973411) (Tr.node (17179869184, 30259545625) (Tr.node
    (17179869184, 29609019957) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505777873) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29966880573) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551370360) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30630419601) (Tr.node (17179869184, 29768383575) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524515170) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30093990588) (Tr.node (17179869184, 29502089334) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29568685004) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch79488 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75903 tailBranch79487

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch79501 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31717894856) (Tr.node (17179869184, 30258959871) (Tr.node
    (17179869184, 29608977430) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505770975) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29966750402) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551369576) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30629352638) (Tr.node (17179869184, 29768292613) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524514682) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30093990587) (Tr.node (17179869184, 29502083039) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29568604204) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch79502 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75917 tailBranch79501

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch79515 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31717816426) (Tr.node (17179869184, 30258374470) (Tr.node
    (17179869184, 29608934916) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505764077) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29966620279) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551368792) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30628286606) (Tr.node (17179869184, 29768201679) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524514194) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30093990586) (Tr.node (17179869184, 29502076745) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29568523424) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch79516 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75931 tailBranch79515

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch79529 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31717776812) (Tr.node (17179869184, 30257603624) (Tr.node
    (17179869184, 29608905216) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505753972) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29966447545) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551368772) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30627589108) (Tr.node (17179869184, 29768083490) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524514190) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30093990585) (Tr.node (17179869184, 29502067775) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29568426053) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch79530 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75945 tailBranch79529

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch79543 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31717319015) (Tr.node (17179869184, 30257018825) (Tr.node
    (17179869184, 29608862728) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505740048) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29966274876) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551367988) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30626525290) (Tr.node (17179869184, 29767934497) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524513862) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30093985039) (Tr.node (17179869184, 29502055656) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29568345308) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch79544 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75959 tailBranch79543

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch79557 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31715990344) (Tr.node (17179869184, 30256249027) (Tr.node
    (17179869184, 29608833042) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505721699) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29966144869) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551367968) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30625828721) (Tr.node (17179869184, 29767785551) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524513533) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30093962577) (Tr.node (17179869184, 29502046688) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29568247987) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch79558 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75973 tailBranch79557

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch79571 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31714663761) (Tr.node (17179869184, 30255479693) (Tr.node
    (17179869184, 29608803363) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505703352) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29966014911) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551367947) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30625132759) (Tr.node (17179869184, 29767636652) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524513205) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30093940125) (Tr.node (17179869184, 29502037721) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29568150690) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch79572 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75987 tailBranch79571

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch79585 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31713339258) (Tr.node (17179869184, 30254895742) (Tr.node
    (17179869184, 29608760917) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505689435) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29965921520) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551367590) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30624725672) (Tr.node (17179869184, 29767453453) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524511746) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30093889449) (Tr.node (17179869184, 29502025609) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29568053415) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch79586 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch76001 tailBranch79585

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch79599 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31712881308) (Tr.node (17179869184, 30254127453) (Tr.node
    (17179869184, 29608731251) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505671096) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29965858650) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551367234) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30624318938) (Tr.node (17179869184, 29767232428) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524511418) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30093799257) (Tr.node (17179869184, 29502009880) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29567972735) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch79600 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch76015 tailBranch79599

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch79613 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31712424074) (Tr.node (17179869184, 30253149844) (Tr.node
    (17179869184, 29608712078) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505647727) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29965820264) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551367213) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30623625355) (Tr.node (17179869184, 29766970055) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524511089) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30093709107) (Tr.node (17179869184, 29501990065) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29567907091) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41802317817)`. -/
def tailBranch79614 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41802317817) tailBranch76029 tailBranch79613

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch79627 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31711967553) (Tr.node (17179869184, 30252172824) (Tr.node
    (17179869184, 29608692910) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505624363) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29965781892) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551367193) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30622932374) (Tr.node (17179869184, 29766707765) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524510761) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30093618997) (Tr.node (17179869184, 29501970253) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29567841463) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41802171118)`. -/
def tailBranch79628 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41802171118) tailBranch76043 tailBranch79627

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch79641 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31711925444) (Tr.node (17179869184, 30251196389) (Tr.node
    (17179869184, 29608681945) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505595365) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29965761972) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551366413) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30621877805) (Tr.node (17179869184, 29766486922) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524509304) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30093478211) (Tr.node (17179869184, 29501950445) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29567775851) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41778980782)`. -/
def tailBranch79642 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41778980782) tailBranch76057 tailBranch79641

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch79655 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31711855860) (Tr.node (17179869184, 30250220541) (Tr.node
    (17179869184, 29608662790) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505572008) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29965754501) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551366392) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30621185744) (Tr.node (17179869184, 29766224809) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524507847) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30093337490) (Tr.node (17179869184, 29501934725) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29567723708) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41778865018)`. -/
def tailBranch79656 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41778865018) tailBranch76071 tailBranch79655

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch79669 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31711321027) (Tr.node (17179869184, 30249011350) (Tr.node
    (17179869184, 29608651829) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505553681) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29965747033) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551365613) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30620779695) (Tr.node (17179869184, 29766004091) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524504458) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30093247463) (Tr.node (17179869184, 29501919007) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29567683482) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41749513580)`. -/
def tailBranch79670 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41749513580) tailBranch76085 tailBranch79669

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch79683 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31710787025) (Tr.node (17179869184, 30247802883) (Tr.node
    (17179869184, 29608640872) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505535356) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29965739567) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551364833) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30620373998) (Tr.node (17179869184, 29765783442) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524501069) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30093157478) (Tr.node (17179869184, 29501903292) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29567643267) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41720383665)`. -/
def tailBranch79684 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41720383665) tailBranch76099 tailBranch79683

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch79697 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31709357193) (Tr.node (17179869184, 30246336724) (Tr.node
    (17179869184, 29608629917) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505512013) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29965738556) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551362203) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30620177882) (Tr.node (17179869184, 29765521601) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524499612) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30093017002) (Tr.node (17179869184, 29501883498) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29567591166) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41720213760)`. -/
def tailBranch79698 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41720213760) tailBranch76113 tailBranch79697

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch79711 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31706603859) (Tr.node (17179869184, 30244588341) (Tr.node
    (17179869184, 29608618965) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505488674) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29965738038) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551356632) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30619773097) (Tr.node (17179869184, 29765301078) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524499283) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30092814897) (Tr.node (17179869184, 29501859156) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29567539078) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41699975431)`. -/
def tailBranch79712 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41699975431) tailBranch76127 tailBranch79711

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch79725 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31702103325) (Tr.node (17179869184, 30243123774) (Tr.node
    (17179869184, 29608599846) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505459714) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29965737520) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551351062) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30619577172) (Tr.node (17179869184, 29765039413) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524497828) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30092540059) (Tr.node (17179869184, 29501839368) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29567473582) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41679886464)`. -/
def tailBranch79726 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41679886464) tailBranch76141 tailBranch79725

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch79739 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31697609731) (Tr.node (17179869184, 30241660084) (Tr.node
    (17179869184, 29608580731) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505430758) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29965737002) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551345494) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30619381415) (Tr.node (17179869184, 29764777831) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524496372) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30092265347) (Tr.node (17179869184, 29501819583) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29567408102) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41659944670)`. -/
def tailBranch79740 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41659944670) tailBranch76155 tailBranch79739

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch79753 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31694864391) (Tr.node (17179869184, 30240454494) (Tr.node
    (17179869184, 29608561622) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505401808) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29965731040) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551342865) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30619185827) (Tr.node (17179869184, 29764557489) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524492989) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30092063458) (Tr.node (17179869184, 29501803877) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29567327695) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41659854772)`. -/
def tailBranch79754 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41659854772) tailBranch76169 tailBranch79753

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch79767 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31692123272) (Tr.node (17179869184, 30239249625) (Tr.node
    (17179869184, 29608550677) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505378482) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29965713711) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551337299) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30618783069) (Tr.node (17179869184, 29764296082) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524491533) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30091789033) (Tr.node (17179869184, 29501788174) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29567230837) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41634890113)`. -/
def tailBranch79768 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41634890113) tailBranch76183 tailBranch79767

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch79781 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31687656353) (Tr.node (17179869184, 30238045474) (Tr.node
    (17179869184, 29608531580) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505349543) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29965679107) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551327710) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30618099667) (Tr.node (17179869184, 29764034757) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524488152) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30091514733) (Tr.node (17179869184, 29501776077) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29567134002) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41542236021)`. -/
def tailBranch79782 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41542236021) tailBranch76197 tailBranch79781

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch79795 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31683196280) (Tr.node (17179869184, 30236842042) (Tr.node
    (17179869184, 29608512489) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505320608) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29965644516) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551318124) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30617416852) (Tr.node (17179869184, 29763773513) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524484771) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30091240558) (Tr.node (17179869184, 29501763983) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29567037191) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41450241394)`. -/
def tailBranch79796 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41450241394) tailBranch76211 tailBranch79795

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch79809 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31676605189) (Tr.node (17179869184, 30235383356) (Tr.node
    (17179869184, 29608493402) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505285460) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29965627196) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551303431) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30617014712) (Tr.node (17179869184, 29763512351) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524483316) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30090882975) (Tr.node (17179869184, 29501748288) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29566956848) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41425154676)`. -/
def tailBranch79810 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41425154676) tailBranch76225 tailBranch79809

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch79823 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31667476680) (Tr.node (17179869184, 30234181213) (Tr.node
    (17179869184, 29608474321) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505243496) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29965592639) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551288742) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30616333340) (Tr.node (17179869184, 29763206730) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524482986) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30090431013) (Tr.node (17179869184, 29501728527) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29566860086) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41424914378)`. -/
def tailBranch79824 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41424914378) tailBranch76239 tailBranch79823

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch79837 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31660902133) (Tr.node (17179869184, 30233210559) (Tr.node
    (17179869184, 29608444859) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505201539) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29965534968) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551279160) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30615931680) (Tr.node (17179869184, 29762853189) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524481532) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30089873735) (Tr.node (17179869184, 29501704232) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29566763347) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41409190848)`. -/
def tailBranch79838 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41409190848) tailBranch76253 tailBranch79837

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch79851 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31654337600) (Tr.node (17179869184, 30232240483) (Tr.node
    (17179869184, 29608415405) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505159589) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29965477318) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551269579) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30615530365) (Tr.node (17179869184, 29762499759) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524480078) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30089316710) (Tr.node (17179869184, 29501679940) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29566666630) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41393576131)`. -/
def tailBranch79852 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41393576131) tailBranch76267 tailBranch79851

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch79865 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31647783051) (Tr.node (17179869184, 30231270984) (Tr.node
    (17179869184, 29608373338) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505110229) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29965442784) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551260001) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30615334664) (Tr.node (17179869184, 29762194394) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524478624) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30088865276) (Tr.node (17179869184, 29501660187) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29566551995) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41324686109)`. -/
def tailBranch79866 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41324686109) tailBranch76281 tailBranch79865

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch79879 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31638722455) (Tr.node (17179869184, 30230302062) (Tr.node
    (17179869184, 29608316426) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505060876) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29965425464) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551245328) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30615139130) (Tr.node (17179869184, 29761841199) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524475250) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30088308810) (Tr.node (17179869184, 29501644501) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29566455320) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41166203321)`. -/
def tailBranch79880 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41166203321) tailBranch76295 tailBranch79879

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch79893 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31626760449) (Tr.node (17179869184, 30229333715) (Tr.node
    (17179869184, 29608242439) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505018946) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29965390963) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551235752) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30614739254) (Tr.node (17179869184, 29761536010) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524469160) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30087636448) (Tr.node (17179869184, 29501628818) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29566340743) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41008795001)`. -/
def tailBranch79894 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41008795001) tailBranch76309 tailBranch79893

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch79907 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31614816553) (Tr.node (17179869184, 30228365942) (Tr.node
    (17179869184, 29608168472) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504977023) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29965356474) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551226179) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30614339719) (Tr.node (17179869184, 29761230915) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524463070) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30086964391) (Tr.node (17179869184, 29501613137) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29566226193) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40852446677)`. -/
def tailBranch79908 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40852446677) tailBranch76323 tailBranch79907

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch79921 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31599589773) (Tr.node (17179869184, 30227603508) (Tr.node
    (17179869184, 29608075214) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504941913) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29965321999) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551211517) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30613664552) (Tr.node (17179869184, 29760970269) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524453472) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30086292641) (Tr.node (17179869184, 29501593398) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29566092241) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40783983280)`. -/
def tailBranch79922 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40783983280) tailBranch76337 tailBranch79921

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch79935 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31587677259) (Tr.node (17179869184, 30226637012) (Tr.node
    (17179869184, 29608001282) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504906809) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29965264534) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551190690) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30613265493) (Tr.node (17179869184, 29760709703) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524439570) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30085737036) (Tr.node (17179869184, 29501569136) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29565937378) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40715974792)`. -/
def tailBranch79936 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40715974792) tailBranch76351 tailBranch79935

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch79949 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31572501634) (Tr.node (17179869184, 30225875367) (Tr.node
    (17179869184, 29607927369) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504877911) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29965178264) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551176033) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30612866774) (Tr.node (17179869184, 29760404921) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524429974) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30085065952) (Tr.node (17179869184, 29501549403) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29565803483) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40699045548)`. -/
def tailBranch79950 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40699045548) tailBranch76365 tailBranch79949

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch79963 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31557348848) (Tr.node (17179869184, 30225114173) (Tr.node
    (17179869184, 29607853476) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504849017) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29965092025) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551161379) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30612468394) (Tr.node (17179869184, 29760100234) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524420380) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30084395172) (Tr.node (17179869184, 29501529673) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29565669620) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40682227316)`. -/
def tailBranch79964 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40682227316) tailBranch76379 tailBranch79963

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch79977 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31538561302) (Tr.node (17179869184, 30224533056) (Tr.node
    (17179869184, 29607796641) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504825721) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29964971203) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551146729) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30612273025) (Tr.node (17179869184, 29759795641) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524414293) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30083598254) (Tr.node (17179869184, 29501514002) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29565555183) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40665518650)`. -/
def tailBranch79978 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40665518650) tailBranch76393 tailBranch79977

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch79991 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31519801944) (Tr.node (17179869184, 30223952283) (Tr.node
    (17179869184, 29607754621) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504807421) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29964810011) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551125923) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30611875523) (Tr.node (17179869184, 29759443460) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524408208) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30082928029) (Tr.node (17179869184, 29501494279) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29565440773) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40665510789)`. -/
def tailBranch79992 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40665510789) tailBranch76407 tailBranch79991

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch80005 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31504706915) (Tr.node (17179869184, 30223526973) (Tr.node
    (17179869184, 29607697820) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504789123) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29964602678) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551097888) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30611478358) (Tr.node (17179869184, 29759040269) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524402124) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30082373435) (Tr.node (17179869184, 29501470040) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29565307014) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40649224561)`. -/
def tailBranch80006 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40649224561) tailBranch76421 tailBranch80005

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch80019 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31489634466) (Tr.node (17179869184, 30223101914) (Tr.node
    (17179869184, 29607641035) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504770828) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29964395422) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551069859) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30611081529) (Tr.node (17179869184, 29758637204) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524396041) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30081819093) (Tr.node (17179869184, 29501445805) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29565173286) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40633042400)`. -/
def tailBranch80020 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40633042400) tailBranch76435 tailBranch80019

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch80033 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31477809958) (Tr.node (17179869184, 30222522367) (Tr.node
    (17179869184, 29607567265) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504747552) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29964136303) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551033533) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30610413030) (Tr.node (17179869184, 29758285319) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524386459) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30081265003) (Tr.node (17179869184, 29501416592) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29565018719) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40633023417)`. -/
def tailBranch80034 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40633023417) tailBranch76449 tailBranch80033

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch80047 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31462787564) (Tr.node (17179869184, 30221943162) (Tr.node
    (17179869184, 29607510505) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504718696) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29963877280) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29550987839) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30609403053) (Tr.node (17179869184, 29757882519) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524372588) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30080596156) (Tr.node (17179869184, 29501381939) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29564841814) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40617240155)`. -/
def tailBranch80048 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40617240155) tailBranch76463 tailBranch80047

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch80061 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31450993776) (Tr.node (17179869184, 30221186012) (Tr.node
    (17179869184, 29607468523) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504695426) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29963560698) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29550951526) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30608393929) (Tr.node (17179869184, 29757479844) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524363009) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30080042518) (Tr.node (17179869184, 29501341384) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29564641077) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40557026794)`. -/
def tailBranch80062 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40557026794) tailBranch76477 tailBranch80061

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch80075 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31439217526) (Tr.node (17179869184, 30220429309) (Tr.node
    (17179869184, 29607426552) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504672161) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29963244232) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29550915221) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30607385658) (Tr.node (17179869184, 29757077294) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524353432) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30079489130) (Tr.node (17179869184, 29501300834) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29564440387) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40497188596)`. -/
def tailBranch80076 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40497188596) tailBranch76491 tailBranch80075

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch80089 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31424272116) (Tr.node (17179869184, 30219471356) (Tr.node
    (17179869184, 29607369846) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504643322) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29962985454) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29550869560) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30605967904) (Tr.node (17179869184, 29756620493) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524347351) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30078935993) (Tr.node (17179869184, 29501253923) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29564239744) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40366305594)`. -/
def tailBranch80090 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40366305594) tailBranch76505 tailBranch80089

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch80103 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31412526345) (Tr.node (17179869184, 30218288731) (Tr.node
    (17179869184, 29607327894) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504608315) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29962778528) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29550823908) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30604961016) (Tr.node (17179869184, 29756163833) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524343976) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30078268520) (Tr.node (17179869184, 29501200188) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29564062989) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40236228031)`. -/
def tailBranch80104 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40236228031) tailBranch76519 tailBranch80103

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch80117 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31400797962) (Tr.node (17179869184, 30216858093) (Tr.node
    (17179869184, 29607298470) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504579485) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29962617631) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29550767839) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30603546024) (Tr.node (17179869184, 29755649568) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524340602) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30077715834) (Tr.node (17179869184, 29501139168) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29563862446) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40176788700)`. -/
def tailBranch80118 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40176788700) tailBranch76533 tailBranch80117

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch80131 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31389086916) (Tr.node (17179869184, 30215428296) (Tr.node
    (17179869184, 29607269053) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504550660) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29962456794) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29550711782) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30602132222) (Tr.node (17179869184, 29755135461) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524337228) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30077163397) (Tr.node (17179869184, 29501078158) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29563661950) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40117710704)`. -/
def tailBranch80132 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40117710704) tailBranch76547 tailBranch80131

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch80145 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31374244597) (Tr.node (17179869184, 30213999339) (Tr.node
    (17179869184, 29607249939) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504527410) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29962296015) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29550666155) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30601127245) (Tr.node (17179869184, 29754679190) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524335767) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30076714744) (Tr.node (17179869184, 29501017158) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29563436189) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40101156232)`. -/
def tailBranch80146 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40101156232) tailBranch76561 tailBranch80145

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch80159 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31355911345) (Tr.node (17179869184, 30212299763) (Tr.node
    (17179869184, 29607230830) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504509135) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29962089447) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29550610123) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30600460980) (Tr.node (17179869184, 29754165420) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524335430) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30076266294) (Tr.node (17179869184, 29500948418) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29563235781) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40043117265)`. -/
def tailBranch80160 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40043117265) tailBranch76575 tailBranch80159

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch80173 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31341107820) (Tr.node (17179869184, 30210872332) (Tr.node
    (17179869184, 29607211726) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504485894) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29961882954) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29550554103) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30600063667) (Tr.node (17179869184, 29753590777) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524333970) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30075714704) (Tr.node (17179869184, 29500871479) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29563035421) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40026588004)`. -/
def tailBranch80174 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40026588004) tailBranch76589 tailBranch80173

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch80187 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31326326049) (Tr.node (17179869184, 30209445738) (Tr.node
    (17179869184, 29607192627) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504462657) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29961676537) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29550498095) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30599666687) (Tr.node (17179869184, 29753016311) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524332510) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30075163362) (Tr.node (17179869184, 29500794552) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29562835107) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40010156840)`. -/
def tailBranch80188 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40010156840) tailBranch76603 tailBranch80187

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch80201 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31314679295) (Tr.node (17179869184, 30207749483) (Tr.node
    (17179869184, 29607173533) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504444389) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29961418717) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29550430628) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30599002604) (Tr.node (17179869184, 29752377647) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524332173) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30074498428) (Tr.node (17179869184, 29500725842) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29562658605) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39993822616)`. -/
def tailBranch80202 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39993822616) tailBranch76617 tailBranch80201

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch80215 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31299945668) (Tr.node (17179869184, 30206324410) (Tr.node
    (17179869184, 29607162509) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504430493) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29961103830) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29550350644) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30598003698) (Tr.node (17179869184, 29751671427) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524331835) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30073709385) (Tr.node (17179869184, 29500664883) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29562482144) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39993471332)`. -/
def tailBranch80216 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39993471332) tailBranch76631 tailBranch80215

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch80229 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31281773356) (Tr.node (17179869184, 30205146637) (Tr.node
    (17179869184, 29607157350) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504412233) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29960726222) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29550270677) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30597340474) (Tr.node (17179869184, 29751033137) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524331833) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30072785746) (Tr.node (17179869184, 29500596196) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29562327967) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39993122096)`. -/
def tailBranch80230 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39993122096) tailBranch76645 tailBranch80229

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch80243 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31263627592) (Tr.node (17179869184, 30203969553) (Tr.node
    (17179869184, 29607152193) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504393976) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29960348752) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29550190726) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30596677804) (Tr.node (17179869184, 29750395043) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524331831) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30071862524) (Tr.node (17179869184, 29500527520) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29562173827) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39992774885)`. -/
def tailBranch80244 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39992774885) tailBranch76659 tailBranch80243

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch80257 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31248948902) (Tr.node (17179869184, 30202547282) (Tr.node
    (17179869184, 29607147037) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504375722) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29960034166) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29550097211) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30596015688) (Tr.node (17179869184, 29749821366) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524331494) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30071074430) (Tr.node (17179869184, 29500450660) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29562040448) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39985154378)`. -/
def tailBranch80258 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39985154378) tailBranch76673 tailBranch80257

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch80271 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31234291593) (Tr.node (17179869184, 30201125843) (Tr.node
    (17179869184, 29607145540) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504352514) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29959776699) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29550017291) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30595619531) (Tr.node (17179869184, 29749308642) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524330038) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30070410670) (Tr.node (17179869184, 29500373813) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29561926322) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39948286605)`. -/
def tailBranch80272 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39948286605) tailBranch76687 tailBranch80271

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch80285 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31222716910) (Tr.node (17179869184, 30199950549) (Tr.node
    (17179869184, 29607140388) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504334266) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29959570597) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29549949894) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30595421131) (Tr.node (17179869184, 29748735338) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524329701) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30069747209) (Tr.node (17179869184, 29500305167) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29561793011) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39911628905)`. -/
def tailBranch80286 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39911628905) tailBranch76701 tailBranch80285

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch80299 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31211159038) (Tr.node (17179869184, 30198775942) (Tr.node
    (17179869184, 29607135237) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504316021) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29959364571) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29549882512) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30595222896) (Tr.node (17179869184, 29748162210) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524329364) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30069084046) (Tr.node (17179869184, 29500236532) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29561659731) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39875178899)`. -/
def tailBranch80300 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39875178899) tailBranch76715 tailBranch80299

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch80313 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31202305316) (Tr.node (17179869184, 30197823596) (Tr.node
    (17179869184, 29607124247) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504292827) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29959107425) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29549802647) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30594828113) (Tr.node (17179869184, 29747589258) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524329362) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30068421181) (Tr.node (17179869184, 29500167908) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29561505796) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39867422529)`. -/
def tailBranch80314 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39867422529) tailBranch76729 tailBranch80313

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch80327 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31195789645) (Tr.node (17179869184, 30197070004) (Tr.node
    (17179869184, 29607113260) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504264094) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29958850373) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29549709247) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30594630072) (Tr.node (17179869184, 29747016483) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524328912) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30067635089) (Tr.node (17179869184, 29500091113) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29561372574) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39867236843)`. -/
def tailBranch80328 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39867236843) tailBranch76743 tailBranch80327

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch80341 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31186965145) (Tr.node (17179869184, 30196316851) (Tr.node
    (17179869184, 29607108110) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504240907) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29958536629) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29549629413) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30594561417) (Tr.node (17179869184, 29746504475) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524328910) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30066715394) (Tr.node (17179869184, 29500005691) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29561239383) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39859665570)`. -/
def tailBranch80342 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39859665570) tailBranch76757 tailBranch80341

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch80355 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31178153388) (Tr.node (17179869184, 30195564136) (Tr.node
    (17179869184, 29607102963) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504217724) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29958222999) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29549549596) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30594492818) (Tr.node (17179869184, 29745992625) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524328908) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30065796113) (Tr.node (17179869184, 29499920283) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29561106223) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39852136244)`. -/
def tailBranch80356 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39852136244) tailBranch76771 tailBranch80355

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch80369 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31169354337) (Tr.node (17179869184, 30194986355) (Tr.node
    (17179869184, 29607091988) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504199491) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29957847127) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29549482272) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30594486506) (Tr.node (17179869184, 29745538067) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524328906) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30064733015) (Tr.node (17179869184, 29499834888) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29560952447) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39817736109)`. -/
def tailBranch80370 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39817736109) tailBranch76785 tailBranch80369

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch80383 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31162866971) (Tr.node (17179869184, 30194560242) (Tr.node
    (17179869184, 29607073010) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504181260) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29957403432) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29549426372) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30594480199) (Tr.node (17179869184, 29745026549) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524328456) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30063814495) (Tr.node (17179869184, 29499758138) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29560819344) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39737595750)`. -/
def tailBranch80384 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39737595750) tailBranch76799 tailBranch80383

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch80397 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31158334557) (Tr.node (17179869184, 30194134377) (Tr.node
    (17179869184, 29607043860) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504158091) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29957027810) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29549359078) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30594469689) (Tr.node (17179869184, 29744454749) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524326779) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30062752417) (Tr.node (17179869184, 29499681400) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29560705415) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39703372985)`. -/
def tailBranch80398 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39703372985) tailBranch76813 tailBranch80397

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch80411 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31153808650) (Tr.node (17179869184, 30193708760) (Tr.node
    (17179869184, 29607014717) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504134926) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29956652325) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29549291798) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30594459188) (Tr.node (17179869184, 29743883125) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524325102) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30061690815) (Tr.node (17179869184, 29499604674) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29560591512) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39669335710)`. -/
def tailBranch80412 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39669335710) tailBranch76827 tailBranch80411

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch80425 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31150879658) (Tr.node (17179869184, 30193132604) (Tr.node
    (17179869184, 29606973239) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504116704) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29956276976) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29549235930) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30594452944) (Tr.node (17179869184, 29743372042) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524324653) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30060773405) (Tr.node (17179869184, 29499519337) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29560495276) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39661549026)`. -/
def tailBranch80426 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39661549026) tailBranch76841 tailBranch80425

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch80439 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31149198404) (Tr.node (17179869184, 30192707400) (Tr.node
    (17179869184, 29606944109) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504093548) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29955963902) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29549168680) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30594446705) (Tr.node (17179869184, 29742861116) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524322977) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30059712819) (Tr.node (17179869184, 29499442634) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29560415212) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39628064923)`. -/
def tailBranch80440 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39628064923) tailBranch76855 tailBranch80439

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch80453 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31148418680) (Tr.node (17179869184, 30192132006) (Tr.node
    (17179869184, 29606914986) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504070396) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29955707418) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29549112832) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30594436291) (Tr.node (17179869184, 29742407276) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524319296) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30058796168) (Tr.node (17179869184, 29499374102) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29560319025) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39620272119)`. -/
def tailBranch80454 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39620272119) tailBranch76869 tailBranch80453

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch80467 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31147640070) (Tr.node (17179869184, 30191556947) (Tr.node
    (17179869184, 29606885871) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504047247) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29955451027) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29549056996) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30594425886) (Tr.node (17179869184, 29741953575) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524315616) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30057879927) (Tr.node (17179869184, 29499305580) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29560222861) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39612520656)`. -/
def tailBranch80468 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39612520656) tailBranch76883 tailBranch80467

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch80481 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31145969047) (Tr.node (17179869184, 30190982220) (Tr.node
    (17179869184, 29606856764) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504029035) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29955138337) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29549001172) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30594419709) (Tr.node (17179869184, 29741443155) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524309156) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30057096897) (Tr.node (17179869184, 29499244765) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29560142845) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39604810097)`. -/
def tailBranch80482 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39604810097) tailBranch76897 tailBranch80481

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch80495 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31144300402) (Tr.node (17179869184, 30190557760) (Tr.node
    (17179869184, 29606837808) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504015165) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29954825762) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29548933986) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30594409351) (Tr.node (17179869184, 29740989716) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524302696) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30056436515) (Tr.node (17179869184, 29499191194) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29560077489) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39572561351)`. -/
def tailBranch80496 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39572561351) tailBranch76911 tailBranch80495

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch80509 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31143523055) (Tr.node (17179869184, 30190260704) (Tr.node
    (17179869184, 29606818857) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504001298) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29954451396) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29548878182) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30594399001) (Tr.node (17179869184, 29740479627) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524299018) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30055888244) (Tr.node (17179869184, 29499130400) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29560025305) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39499450992)`. -/
def tailBranch80510 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39499450992) tailBranch76925 tailBranch80509

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch80523 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31142746812) (Tr.node (17179869184, 30189963820) (Tr.node
    (17179869184, 29606799911) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503987434) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29954077167) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29548822390) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30594388660) (Tr.node (17179869184, 29739969694) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524295340) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30055340218) (Tr.node (17179869184, 29499069614) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29559973132) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39426720428)`. -/
def tailBranch80524 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39426720428) tailBranch76939 tailBranch80523

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch80537 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31141088249) (Tr.node (17179869184, 30189540256) (Tr.node
    (17179869184, 29606788936) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503973571) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29953635680) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29548776917) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30594382574) (Tr.node (17179869184, 29739399853) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524293664) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30054792436) (Tr.node (17179869184, 29499001153) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29559907829) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39297944429)`. -/
def tailBranch80538 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39297944429) tailBranch76953 tailBranch80537

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch80551 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31140313188) (Tr.node (17179869184, 30188967748) (Tr.node
    (17179869184, 29606783767) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503963457) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29953194354) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29548731453) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30594372280) (Tr.node (17179869184, 29738890215) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524293212) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30054346082) (Tr.node (17179869184, 29498940386) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29559827928) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39225713605)`. -/
def tailBranch80552 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39225713605) tailBranch76967 tailBranch80551

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch80565 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31140088464) (Tr.node (17179869184, 30188544593) (Tr.node
    (17179869184, 29606772800) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503956499) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29952680323) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29548675701) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30594293519) (Tr.node (17179869184, 29738380732) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524293210) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30053990704) (Tr.node (17179869184, 29498886852) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29559762651) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39098580488)`. -/
def tailBranch80566 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39098580488) tailBranch76981 tailBranch80565

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch80579 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31139864057) (Tr.node (17179869184, 30188121683) (Tr.node
    (17179869184, 29606761835) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503949543) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29952166479) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29548619960) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30594214823) (Tr.node (17179869184, 29737871406) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524293207) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30053635483) (Tr.node (17179869184, 29498833326) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29559697390) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 38972094362)`. -/
def tailBranch80580 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 38972094362) tailBranch76995 tailBranch80579

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch80593 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31139094279) (Tr.node (17179869184, 30187550351) (Tr.node
    (17179869184, 29606756668) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503945153) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29951725582) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29548564230) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30594204495) (Tr.node (17179869184, 29737302319) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524292879) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30053189811) (Tr.node (17179869184, 29498786571) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29559632144) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 38776825810)`. -/
def tailBranch80594 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 38776825810) tailBranch77009 tailBranch80593

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch80607 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31137456171) (Tr.node (17179869184, 30186979347) (Tr.node
    (17179869184, 29606745712) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503938199) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29951212138) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29548508513) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30594198569) (Tr.node (17179869184, 29736670197) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524291451) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30052643532) (Tr.node (17179869184, 29498746127) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29559552328) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 38582540984)`. -/
def tailBranch80608 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 38582540984) tailBranch77023 tailBranch80607

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch80621 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31135820364) (Tr.node (17179869184, 30186557010) (Tr.node
    (17179869184, 29606726820) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503931247) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29950771535) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29548463088) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30594133397) (Tr.node (17179869184, 29736101439) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524290022) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30052198213) (Tr.node (17179869184, 29498699388) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29559487109) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 38306383649)`. -/
def tailBranch80622 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 38306383649) tailBranch77037 tailBranch80621

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch80635 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31134186854) (Tr.node (17179869184, 30186134916) (Tr.node
    (17179869184, 29606707933) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503924296) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29950331092) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29548417672) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30594068277) (Tr.node (17179869184, 29735532855) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524288594) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30051753093) (Tr.node (17179869184, 29498652656) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29559421905) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 38031603663)`. -/
def tailBranch80636 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 38031603663) tailBranch77051 tailBranch80635

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch80649 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31133418427) (Tr.node (17179869184, 30185713065) (Tr.node
    (17179869184, 29606696981) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503914198) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29949957825) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29548381492) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30594003211) (Tr.node (17179869184, 29734901353) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524285295) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30051207637) (Tr.node (17179869184, 29498605932) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29559342153) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37839467127)`. -/
def tailBranch80650 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37839467127) tailBranch77065 tailBranch80649

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch80663 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31133191629) (Tr.node (17179869184, 30185143650) (Tr.node
    (17179869184, 29606678106) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503900367) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29949646138) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29548336098) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30593997237) (Tr.node (17179869184, 29734203672) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524283868) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30050662423) (Tr.node (17179869184, 29498552463) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29559246395) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37714633271)`. -/
def tailBranch80664 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37714633271) tailBranch77079 tailBranch80663

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch80677 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31132426328) (Tr.node (17179869184, 30184722205) (Tr.node
    (17179869184, 29606667159) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503890271) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29949334564) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29548280449) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30593987194) (Tr.node (17179869184, 29733506204) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524283539) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30050217811) (Tr.node (17179869184, 29498505753) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29559166676) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37642198939)`. -/
def tailBranch80678 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37642198939) tailBranch77093 tailBranch80677

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch80691 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31131662095) (Tr.node (17179869184, 30184301002) (Tr.node
    (17179869184, 29606656214) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503880177) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29949023102) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29548224812) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30593977158) (Tr.node (17179869184, 29732808948) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524283210) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30049773396) (Tr.node (17179869184, 29498459049) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29559086976) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37570118810)`. -/
def tailBranch80692 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37570118810) tailBranch77107 tailBranch80691

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch80705 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31131435188) (Tr.node (17179869184, 30183732751) (Tr.node
    (17179869184, 29606645272) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503866355) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29948650445) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29548179442) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30593971244) (Tr.node (17179869184, 29732042347) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524282881) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30049229002) (Tr.node (17179869184, 29498418643) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29558991293) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37535624757)`. -/
def tailBranch80706 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37535624757) tailBranch77121 tailBranch80705

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch80719 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31131428852) (Tr.node (17179869184, 30182995681) (Tr.node
    (17179869184, 29606626425) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503848222) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29948211158) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29548143289) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30593961253) (Tr.node (17179869184, 29731345497) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524281455) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30048684848) (Tr.node (17179869184, 29498378244) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29558895632) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37524855622)`. -/
def tailBranch80720 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37524855622) tailBranch77135 tailBranch80719

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch80733 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31131203099) (Tr.node (17179869184, 30182068099) (Tr.node
    (17179869184, 29606615487) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503834404) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29947699819) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29548107143) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30593955371) (Tr.node (17179869184, 29730579385) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524278163) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30048240941) (Tr.node (17179869184, 29498331565) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29558815980) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37514138387)`. -/
def tailBranch80734 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37514138387) tailBranch77149 tailBranch80733

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch80747 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130977659) (Tr.node (17179869184, 30181141049) (Tr.node
    (17179869184, 29606604552) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503820588) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29947188664) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29548071005) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30593949493) (Tr.node (17179869184, 29729813506) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524274872) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30047797230) (Tr.node (17179869184, 29498284893) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29558736347) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37503472554)`. -/
def tailBranch80748 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37503472554) tailBranch77163 tailBranch80747

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch80761 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130971174) (Tr.node (17179869184, 30180405040) (Tr.node
    (17179869184, 29606585724) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503806775) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29946600102) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29548043029) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30593943620) (Tr.node (17179869184, 29728975175) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524271581) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30047253893) (Tr.node (17179869184, 29498231492) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29558671244) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37502930838)`. -/
def tailBranch80762 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37502930838) tailBranch77177 tailBranch80761

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch80775 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130964698) (Tr.node (17179869184, 30179669453) (Tr.node
    (17179869184, 29606556877) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503796688) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29945928740) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29548006907) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30593933748) (Tr.node (17179869184, 29728209741) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524265657) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30046600950) (Tr.node (17179869184, 29498178099) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29558619203) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37499798650)`. -/
def tailBranch80776 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37499798650) tailBranch77191 tailBranch80775

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch80789 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130867420) (Tr.node (17179869184, 30178744224) (Tr.node
    (17179869184, 29606538057) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503789742) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29945340574) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29547961606) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30593927906) (Tr.node (17179869184, 29727444541) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524256333) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30045948297) (Tr.node (17179869184, 29498117530) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29558578759) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37499279262)`. -/
def tailBranch80790 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37499279262) tailBranch77205 tailBranch80789

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch80803 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130770276) (Tr.node (17179869184, 30177819525) (Tr.node
    (17179869184, 29606519242) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503782796) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29944752620) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29547916313) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30593922069) (Tr.node (17179869184, 29726679574) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524247011) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30045295932) (Tr.node (17179869184, 29498056970) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29558538325) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37498762318)`. -/
def tailBranch80804 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37498762318) tailBranch77219 tailBranch80803

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch80817 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130673266) (Tr.node (17179869184, 30176683962) (Tr.node
    (17179869184, 29606490424) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503778406) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29944242252) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29547860811) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30593858719) (Tr.node (17179869184, 29725914839) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524241089) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30044753417) (Tr.node (17179869184, 29497988785) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29558508018) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37495755268)`. -/
def tailBranch80818 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37495755268) tailBranch77233 tailBranch80817

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch80831 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130576390) (Tr.node (17179869184, 30175549048) (Tr.node
    (17179869184, 29606461614) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503775987) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29943654750) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29547794068) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30593852870) (Tr.node (17179869184, 29725219520) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524231771) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30044101680) (Tr.node (17179869184, 29497920611) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29558467604) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37478414075)`. -/
def tailBranch80832 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37478414075) tailBranch77247 tailBranch80831

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch80845 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130570299) (Tr.node (17179869184, 30174625704) (Tr.node
    (17179869184, 29606442809) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503771599) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29943067461) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29547738587) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30593789692) (Tr.node (17179869184, 29724455272) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524225851) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30043330820) (Tr.node (17179869184, 29497844365) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29558427200) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37435224331)`. -/
def tailBranch80846 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37435224331) tailBranch77261 tailBranch80845

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch80859 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130564217) (Tr.node (17179869184, 30173702887) (Tr.node
    (17179869184, 29606424009) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503767212) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29942480383) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29547683117) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30593726566) (Tr.node (17179869184, 29723691257) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524219933) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30042560300) (Tr.node (17179869184, 29497768132) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29558386805) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37392234079)`. -/
def tailBranch80860 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37392234079) tailBranch77275 tailBranch80859

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch80873 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130558143) (Tr.node (17179869184, 30172570167) (Tr.node
    (17179869184, 29606395227) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503764793) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29941810928) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29547627659) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30593720688) (Tr.node (17179869184, 29722996531) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524214015) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30041909325) (Tr.node (17179869184, 29497683380) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29558356520) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37312568161)`. -/
def tailBranch80874 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37312568161) tailBranch77289 tailBranch80873

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch80887 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130342318) (Tr.node (17179869184, 30171648288) (Tr.node
    (17179869184, 29606376434) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503762375) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29941053755) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29547582411) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30593714815) (Tr.node (17179869184, 29722233001) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524210725) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30041367731) (Tr.node (17179869184, 29497607169) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29558316146) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37185493764)`. -/
def tailBranch80888 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37185493764) tailBranch77303 tailBranch80887

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch80901 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130336178) (Tr.node (17179869184, 30170726934) (Tr.node
    (17179869184, 29606347671) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503761343) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29940384751) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29547526978) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30593705318) (Tr.node (17179869184, 29721397465) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524204810) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30040925381) (Tr.node (17179869184, 29497530970) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29558285873) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37000576351)`. -/
def tailBranch80902 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37000576351) tailBranch77317 tailBranch80901

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch80915 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130330046) (Tr.node (17179869184, 30169806104) (Tr.node
    (17179869184, 29606318915) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503760312) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29939715988) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29547471556) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30593695829) (Tr.node (17179869184, 29720562182) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524198896) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30040483227) (Tr.node (17179869184, 29497454783) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29558255606) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 36816497568)`. -/
def tailBranch80916 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 36816497568) tailBranch77331 tailBranch80915

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch80929 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130116079) (Tr.node (17179869184, 30169073802) (Tr.node
    (17179869184, 29606300133) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503757895) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29939047465) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29547404927) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30593690012) (Tr.node (17179869184, 29719651741) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524192983) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30040130131) (Tr.node (17179869184, 29497370090) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29558233981) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 36565069206)`. -/
def tailBranch80930 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 36565069206) tailBranch77345 tailBranch80929

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch80943 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130109882) (Tr.node (17179869184, 30168154133) (Tr.node
    (17179869184, 29606271395) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503753515) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29938291479) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29547349526) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30593627679) (Tr.node (17179869184, 29718741577) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524183685) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30039856023) (Tr.node (17179869184, 29497276442) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29558203730) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 36382363349)`. -/
def tailBranch80944 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 36382363349) tailBranch77359 tailBranch80943

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch80957 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130103693) (Tr.node (17179869184, 30167026027) (Tr.node
    (17179869184, 29606242665) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503746592) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29937535764) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29547304315) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30593621851) (Tr.node (17179869184, 29717753113) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524177774) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30039503274) (Tr.node (17179869184, 29497173393) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29558182113) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 36256965421)`. -/
def tailBranch80958 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 36256965421) tailBranch77373 tailBranch80957

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch80971 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130097512) (Tr.node (17179869184, 30165898562) (Tr.node
    (17179869184, 29606213942) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503739670) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29936780320) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29547259113) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30593616027) (Tr.node (17179869184, 29716764950) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524171863) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30039150681) (Tr.node (17179869184, 29497070361) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29558160500) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 36132126061)`. -/
def tailBranch80972 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 36132126061) tailBranch77387 tailBranch80971

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch80985 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130005929) (Tr.node (17179869184, 30164980234) (Tr.node
    (17179869184, 29606195172) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503735291) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29936112666) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29547213920) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30593553982) (Tr.node (17179869184, 29715855567) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524162572) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30038876870) (Tr.node (17179869184, 29496957485) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29558146068) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 36007840313)`. -/
def tailBranch80986 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 36007840313) tailBranch77401 tailBranch80985

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch80999 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31129914470) (Tr.node (17179869184, 30164249407) (Tr.node
    (17179869184, 29606184242) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503732875) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29935357797) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29547158572) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30593491986) (Tr.node (17179869184, 29715021647) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524153282) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30038671836) (Tr.node (17179869184, 29496844626) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29558137368) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35829168689)`. -/
def tailBranch81000 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35829168689) tailBranch77415 tailBranch80999

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81013 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31129908475) (Tr.node (17179869184, 30163684518) (Tr.node
    (17179869184, 29606179043) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503730460) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29934690591) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29547092044) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30593430040) (Tr.node (17179869184, 29714259880) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524147374) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30038466893) (Tr.node (17179869184, 29496741639) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29558122943) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35705756599)`. -/
def tailBranch81014 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35705756599) tailBranch77429 tailBranch81013

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81027 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31129902488) (Tr.node (17179869184, 30163119949) (Tr.node
    (17179869184, 29606173845) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503728044) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29934023625) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29547025530) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30593368144) (Tr.node (17179869184, 29713498344) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524141467) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30038262040) (Tr.node (17179869184, 29496638669) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29558108522) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35582884607)`. -/
def tailBranch81028 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35582884607) tailBranch77443 tailBranch81027

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45367261911)`. -/
def tailBranch81029 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45367261911) tailBranch81028 tailBranch79236

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81041 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31129695072) (Tr.node (17179869184, 30162699669) (Tr.node
    (17179869184, 29606162927) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503727012) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29933269632) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29546946819) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30593362259) (Tr.node (17179869184, 29712805614) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524132184) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30038057277) (Tr.node (17179869184, 29496525866) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29558094104) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35504360313)`. -/
def tailBranch81042 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35504360313) tailBranch77457 tailBranch81041

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45108774239)`. -/
def tailBranch81043 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45108774239) tailBranch81042 tailBranch79250

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch81055 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31129002071) (Tr.node (17179869184, 30162402297) (Tr.node
    (17179869184, 29606157731) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503726783) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29932515910) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29546880331) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30593353216) (Tr.node (17179869184, 29712178394) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524122903) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30037911166) (Tr.node (17179869184, 29496422926) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29558085409) .nil .nil) .nil)))

end TernaryGoldbach.MinorArcs.G2TailNum
