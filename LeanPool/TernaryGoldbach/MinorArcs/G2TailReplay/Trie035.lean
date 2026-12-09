/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Trie031
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Trie032
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Trie033
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Trie034
public import LeanPool.TernaryGoldbach.MinorArcs.T2Kernel

/-! # Shared branches of the rounded tail weights -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.G2TailNum

open TernaryGoldbach.MinorArcs.T2K (Tr)

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch121868 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30904963446) (Tr.node (17179869184, 29779581848) (Tr.node
    (17179869184, 29457363479) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524637095) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407401429) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30115881048) (Tr.node (17179869184, 29502608926) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29582530719) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29445069045) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch121869 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114188 tailBranch121868

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch121883 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30904836590) (Tr.node (17179869184, 29779579509) (Tr.node
    (17179869184, 29457363471) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524636752) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407400922) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30115236893) (Tr.node (17179869184, 29502607826) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29582317641) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29445005255) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch121884 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114203 tailBranch121883

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch121898 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30904709858) (Tr.node (17179869184, 29779570839) (Tr.node
    (17179869184, 29457363376) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524636747) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407400729) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30114593052) (Tr.node (17179869184, 29502605424) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29582076925) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29444946563) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch121899 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114218 tailBranch121898

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch121913 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30904694465) (Tr.node (17179869184, 29779562172) (Tr.node
    (17179869184, 29457362879) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524636404) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407400701) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30113811014) (Tr.node (17179869184, 29502603023) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29581806901) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29444892754) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch121914 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114233 tailBranch121913

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch121928 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30904679087) (Tr.node (17179869184, 29779553508) (Tr.node
    (17179869184, 29457362382) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524636062) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407400673) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30113029358) (Tr.node (17179869184, 29502600622) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29581536943) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29444838952) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch121929 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114248 tailBranch121928

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch121943 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30904663725) (Tr.node (17179869184, 29779551168) (Tr.node
    (17179869184, 29457361885) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524635719) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407400662) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30112386329) (Tr.node (17179869184, 29502596421) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29581296389) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29444780282) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch121944 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114263 tailBranch121943

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch121958 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30904537963) (Tr.node (17179869184, 29779548829) (Tr.node
    (17179869184, 29457361790) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524635714) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407400634) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30111868293) (Tr.node (17179869184, 29502592221) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29581026570) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29444716535) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch121959 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114278 tailBranch121958

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch121973 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30904195896) (Tr.node (17179869184, 29779540179) (Tr.node
    (17179869184, 29457361695) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524635372) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407400441) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30111461651) (Tr.node (17179869184, 29502585721) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29580786126) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29444652795) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch121974 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114293 tailBranch121973

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch121988 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30903854160) (Tr.node (17179869184, 29779531532) (Tr.node
    (17179869184, 29457361600) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524635030) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407400248) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30111055207) (Tr.node (17179869184, 29502579223) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29580545741) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29444589063) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch121989 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114308 tailBranch121988

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122003 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30903191503) (Tr.node (17179869184, 29779512602) (Tr.node
    (17179869184, 29457361593) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524633488) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407400055) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30110648960) (Tr.node (17179869184, 29502569927) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29580333013) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29444520048) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122004 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114323 tailBranch122003

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122018 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30902103550) (Tr.node (17179869184, 29779479423) (Tr.node
    (17179869184, 29457361357) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524631947) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407400027) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30110242911) (Tr.node (17179869184, 29502557337) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29580146240) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29444456331) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122019 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114338 tailBranch122018

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122033 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30901016647) (Tr.node (17179869184, 29779428037) (Tr.node
    (17179869184, 29457361349) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524628346) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407400016) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30109726360) (Tr.node (17179869184, 29502548044) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29579959512) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29444387332) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122034 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114353 tailBranch122033

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122048 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30899930794) (Tr.node (17179869184, 29779376668) (Tr.node
    (17179869184, 29457361341) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524624745) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407400005) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30109210060) (Tr.node (17179869184, 29502538752) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29579772830) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29444318343) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122049 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114368 tailBranch122048

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122063 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30899269614) (Tr.node (17179869184, 29779343511) (Tr.node
    (17179869184, 29457361246) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524623204) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407399977) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30108694011) (Tr.node (17179869184, 29502532257) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29579610380) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29444254648) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122064 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114383 tailBranch122063

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122078 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30898186309) (Tr.node (17179869184, 29779324588) (Tr.node
    (17179869184, 29457361152) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524622861) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407399784) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30108054550) (Tr.node (17179869184, 29502528058) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29579470468) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29444196035) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122079 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114398 tailBranch122078

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122093 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30896578306) (Tr.node (17179869184, 29779305671) (Tr.node
    (17179869184, 29457360657) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524622856) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407399757) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30107538944) (Tr.node (17179869184, 29502525656) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29579308103) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29444132357) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122094 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114413 tailBranch122093

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122108 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30894971849) (Tr.node (17179869184, 29779286761) (Tr.node
    (17179869184, 29457360161) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524622851) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407399729) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30107023588) (Tr.node (17179869184, 29502523254) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29579145777) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29444068686) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122109 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114428 tailBranch122108

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122123 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30893890756) (Tr.node (17179869184, 29779253662) (Tr.node
    (17179869184, 29457360067) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524622509) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407399536) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30106618563) (Tr.node (17179869184, 29502522150) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29578983491) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29444010094) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122124 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114443 tailBranch122123

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122138 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30893230619) (Tr.node (17179869184, 29779234760) (Tr.node
    (17179869184, 29457359572) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524622504) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407399343) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30106103762) (Tr.node (17179869184, 29502521846) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29578821244) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29443956368) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122139 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114458 tailBranch122138

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122153 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30892887627) (Tr.node (17179869184, 29779226098) (Tr.node
    (17179869184, 29457359477) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524622499) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407398838) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30105699079) (Tr.node (17179869184, 29502520742) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29578681481) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29443897791) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122154 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114473 tailBranch122153

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122168 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30892544963) (Tr.node (17179869184, 29779217438) (Tr.node
    (17179869184, 29457359382) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524622494) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407398333) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30105294592) (Tr.node (17179869184, 29502519639) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29578541752) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29443839221) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122169 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114488 tailBranch122168

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122183 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30891887422) (Tr.node (17179869184, 29779215067) (Tr.node
    (17179869184, 29457359375) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524622153) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407397368) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30104986810) (Tr.node (17179869184, 29502518536) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29578422811) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29443775592) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122184 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114503 tailBranch122183

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122198 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30891545161) (Tr.node (17179869184, 29779215048) (Tr.node
    (17179869184, 29457359141) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524622148) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407396864) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30104679176) (Tr.node (17179869184, 29502518231) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29578283155) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29443711971) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122199 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114518 tailBranch122198

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122213 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30891415846) (Tr.node (17179869184, 29779213452) (Tr.node
    (17179869184, 29457358906) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524621807) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407396671) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30104275374) (Tr.node (17179869184, 29502518228) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29578164266) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29443653421) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122214 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114533 tailBranch122213

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122228 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30891286653) (Tr.node (17179869184, 29779211857) (Tr.node
    (17179869184, 29457358672) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524621466) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407396478) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30103871767) (Tr.node (17179869184, 29502518225) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29578045407) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29443594878) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122229 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114548 tailBranch122228

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122243 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30890945871) (Tr.node (17179869184, 29779204767) (Tr.node
    (17179869184, 29457357899) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524621124) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407396450) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30103359151) (Tr.node (17179869184, 29502518028) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29577945626) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29443536343) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122244 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114563 tailBranch122243

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122258 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30890605414) (Tr.node (17179869184, 29779188274) (Tr.node
    (17179869184, 29457357665) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524621120) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407396258) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30102955884) (Tr.node (17179869184, 29502518025) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29577845870) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29443482664) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122259 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114578 tailBranch122258

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122273 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30889954046) (Tr.node (17179869184, 29779158473) (Tr.node
    (17179869184, 29457357657) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524620597) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407396065) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30102552811) (Tr.node (17179869184, 29502518022) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29577727107) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29443433631) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122274 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114593 tailBranch122273

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122288 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30889303298) (Tr.node (17179869184, 29779128683) (Tr.node
    (17179869184, 29457357649) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524620075) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407395873) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30102149931) (Tr.node (17179869184, 29502518020) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29577608372) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29443384605) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122289 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114608 tailBranch122288

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122290 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118449 tailBranch122289

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122303 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30888653167) (Tr.node (17179869184, 29779081702) (Tr.node
    (17179869184, 29457357555) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524620070) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407395681) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30101638470) (Tr.node (17179869184, 29502517716) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29577489666) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29443340012) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122304 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114623 tailBranch122303

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122305 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118464 tailBranch122304

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122318 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30887594671) (Tr.node (17179869184, 29779013649) (Tr.node
    (17179869184, 29457357547) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524620065) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407395176) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30101005609) (Tr.node (17179869184, 29502517412) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29577389994) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29443290997) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122319 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114638 tailBranch122318

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122320 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118479 tailBranch122319

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122333 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30886945432) (Tr.node (17179869184, 29778920646) (Tr.node
    (17179869184, 29457357454) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524619543) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407394213) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30100373053) (Tr.node (17179869184, 29502517109) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29577271350) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29443237354) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122334 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114653 tailBranch122333

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122335 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118494 tailBranch122334

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122348 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30886296807) (Tr.node (17179869184, 29778827673) (Tr.node
    (17179869184, 29457357360) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524619022) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407393251) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30099740801) (Tr.node (17179869184, 29502516805) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29577152735) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29443183718) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122349 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114668 tailBranch122348

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122350 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118509 tailBranch122349

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122363 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30885956881) (Tr.node (17179869184, 29778734730) (Tr.node
    (17179869184, 29457356868) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524617133) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407391682) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30099230157) (Tr.node (17179869184, 29502515707) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29577013519) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29443130088) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122364 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114683 tailBranch122363

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122365 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118524 tailBranch122364

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122378 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30885617277) (Tr.node (17179869184, 29778613007) (Tr.node
    (17179869184, 29457356774) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524613027) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407390114) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30098828046) (Tr.node (17179869184, 29502515404) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29576894957) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29443076465) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122379 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114698 tailBranch122378

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122380 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118539 tailBranch122379

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122393 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30885486848) (Tr.node (17179869184, 29778458652) (Tr.node
    (17179869184, 29457356680) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524611139) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407388545) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30098521432) (Tr.node (17179869184, 29502515401) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29576776424) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29443018009) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122394 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114713 tailBranch122393

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122395 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118554 tailBranch122394

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122408 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30885356543) (Tr.node (17179869184, 29778304346) (Tr.node
    (17179869184, 29457356586) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524609250) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407386977) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30098214965) (Tr.node (17179869184, 29502515398) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29576657919) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29442959560) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122409 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114728 tailBranch122408

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122410 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118569 tailBranch122409

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122423 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30885018383) (Tr.node (17179869184, 29778182721) (Tr.node
    (17179869184, 29457356578) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524607363) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407384657) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30097990919) (Tr.node (17179869184, 29502515202) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29576518853) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29442905955) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122424 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114743 tailBranch122423

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122425 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118584 tailBranch122424

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122438 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30884680542) (Tr.node (17179869184, 29778089876) (Tr.node
    (17179869184, 29457356346) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524606841) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407383089) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30097836351) (Tr.node (17179869184, 29502515199) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29576400401) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29442856983) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122439 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114758 tailBranch122438

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122440 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118599 tailBranch122439

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122453 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30884038858) (Tr.node (17179869184, 29778021916) (Tr.node
    (17179869184, 29457355577) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524604954) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407382127) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30097738353) (Tr.node (17179869184, 29502515197) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29576300901) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29442812435) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122454 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114773 tailBranch122453

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122455 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118614 tailBranch122454

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122468 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30883397777) (Tr.node (17179869184, 29777953977) (Tr.node
    (17179869184, 29457354809) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524603068) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407381164) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30097640403) (Tr.node (17179869184, 29502515194) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29576201425) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29442767892) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122469 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114788 tailBranch122468

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122470 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118629 tailBranch122469

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122483 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30882357859) (Tr.node (17179869184, 29777861239) (Tr.node
    (17179869184, 29457354040) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524602545) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407380660) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30097586114) (Tr.node (17179869184, 29502514998) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29576083069) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29442727560) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122484 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114803 tailBranch122483

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122485 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118644 tailBranch122484

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122498 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30880824122) (Tr.node (17179869184, 29777768530) (Tr.node
    (17179869184, 29457353807) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524600660) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407380467) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30097488281) (Tr.node (17179869184, 29502514995) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29575983637) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29442691230) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122499 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114818 tailBranch122498

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122500 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118659 tailBranch122499

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122513 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30879785734) (Tr.node (17179869184, 29777700642) (Tr.node
    (17179869184, 29457353039) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524600138) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407379963) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30097434027) (Tr.node (17179869184, 29502514800) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29575865342) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29442654905) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122514 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114833 tailBranch122513

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122515 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118674 tailBranch122514

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122528 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30878748318) (Tr.node (17179869184, 29777632776) (Tr.node
    (17179869184, 29457352271) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524599616) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407379459) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30097379798) (Tr.node (17179869184, 29502514605) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29575747076) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29442618584) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122529 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114848 tailBranch122528

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122530 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118689 tailBranch122529

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122543 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30877219895) (Tr.node (17179869184, 29777540174) (Tr.node
    (17179869184, 29457350658) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524599611) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407378955) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30097356344) (Tr.node (17179869184, 29502513727) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29575647707) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29442586053) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122544 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114863 tailBranch122543

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122545 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118704 tailBranch122544

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122558 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30875106814) (Tr.node (17179869184, 29777419018) (Tr.node
    (17179869184, 29457349890) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524599605) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407378762) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30097350942) (Tr.node (17179869184, 29502513532) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29575529503) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29442557102) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122559 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114878 tailBranch122558

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122560 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118719 tailBranch122559

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122573 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30872995704) (Tr.node (17179869184, 29777326466) (Tr.node
    (17179869184, 29457349658) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524599084) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407378258) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30097327522) (Tr.node (17179869184, 29502512654) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29575430178) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29442531522) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122574 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114893 tailBranch122573

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122575 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118734 tailBranch122574

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122588 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30870886563) (Tr.node (17179869184, 29777233944) (Tr.node
    (17179869184, 29457349425) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524598563) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407377754) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30097304114) (Tr.node (17179869184, 29502511776) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29575330876) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29442505945) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122589 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114908 tailBranch122588

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122590 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118749 tailBranch122589

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122603 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30869362333) (Tr.node (17179869184, 29777166150) (Tr.node
    (17179869184, 29457349417) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524598557) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407377562) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30097280716) (Tr.node (17179869184, 29502509726) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29575248797) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29442483529) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122604 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114923 tailBranch122603

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122605 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118764 tailBranch122604

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122618 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30867257704) (Tr.node (17179869184, 29777119236) (Tr.node
    (17179869184, 29457349409) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524598225) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407377533) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30097226749) (Tr.node (17179869184, 29502508849) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29575149548) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29442464064) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122619 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114938 tailBranch122618

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122620 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118779 tailBranch122619

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122633 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30865155031) (Tr.node (17179869184, 29777072336) (Tr.node
    (17179869184, 29457349176) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524598220) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407377340) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30097203362) (Tr.node (17179869184, 29502506800) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29575031510) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29442447342) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122634 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114953 tailBranch122633

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122635 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118794 tailBranch122634

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122648 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30863054312) (Tr.node (17179869184, 29777025451) (Tr.node
    (17179869184, 29457348944) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524598215) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407377147) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30097179986) (Tr.node (17179869184, 29502504751) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29574913500) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29442430622) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122649 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114968 tailBranch122648

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122650 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118809 tailBranch122649

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122663 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30861534255) (Tr.node (17179869184, 29776978582) (Tr.node
    (17179869184, 29457348177) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524597883) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407377119) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30097126131) (Tr.node (17179869184, 29502503873) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29574795519) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29442416436) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122664 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114983 tailBranch122663

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122665 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118824 tailBranch122664

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122678 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30860015607) (Tr.node (17179869184, 29776948718) (Tr.node
    (17179869184, 29457346568) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524597878) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407377091) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30097029304) (Tr.node (17179869184, 29502503678) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29574677566) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29442399720) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122679 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114998 tailBranch122678

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122680 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118839 tailBranch122679

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122693 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30858982221) (Tr.node (17179869184, 29776901885) (Tr.node
    (17179869184, 29457345802) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524597873) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407376898) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30096877051) (Tr.node (17179869184, 29502503675) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29574578419) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29442380269) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122694 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115013 tailBranch122693

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122695 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118854 tailBranch122694

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122708 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30857949792) (Tr.node (17179869184, 29776855066) (Tr.node
    (17179869184, 29457345036) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524597868) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407376705) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30096724870) (Tr.node (17179869184, 29502503672) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29574479297) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29442360821) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122709 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115028 tailBranch122708

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122710 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118869 tailBranch122709

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122723 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30857308183) (Tr.node (17179869184, 29776825222) (Tr.node
    (17179869184, 29457344270) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524597537) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407376677) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30096504910) (Tr.node (17179869184, 29502503670) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29574361438) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29442338431) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122724 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115043 tailBranch122723

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122725 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118884 tailBranch122724

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122738 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30856964410) (Tr.node (17179869184, 29776808539) (Tr.node
    (17179869184, 29457344037) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524597532) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407376484) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30096285055) (Tr.node (17179869184, 29502503371) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29574223234) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29442316043) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122739 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115058 tailBranch122738

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122740 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118899 tailBranch122739

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122753 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30856620954) (Tr.node (17179869184, 29776778718) (Tr.node
    (17179869184, 29457343805) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524597014) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407376291) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30096065304) (Tr.node (17179869184, 29502502290) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29574063076) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29442290509) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122754 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115073 tailBranch122753

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122755 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118914 tailBranch122754

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122768 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30856277815) (Tr.node (17179869184, 29776748907) (Tr.node
    (17179869184, 29457343572) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524596496) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407376099) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30095845657) (Tr.node (17179869184, 29502501209) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29573902956) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29442264978) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122769 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115088 tailBranch122768

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122770 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118929 tailBranch122769

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122783 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30855639516) (Tr.node (17179869184, 29776702194) (Tr.node
    (17179869184, 29457342807) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524594629) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407376070) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30095693720) (Tr.node (17179869184, 29502498859) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29573719288) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29442239450) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122784 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115103 tailBranch122783

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122785 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118944 tailBranch122784

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122798 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30854615982) (Tr.node (17179869184, 29776634811) (Tr.node
    (17179869184, 29457342574) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524594111) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407375878) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30095597004) (Tr.node (17179869184, 29502494752) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29573535663) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29442210571) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122799 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115118 tailBranch122798

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122800 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118959 tailBranch122799

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122813 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30853117635) (Tr.node (17179869184, 29776543002) (Tr.node
    (17179869184, 29457342566) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524594106) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407375685) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30095543057) (Tr.node (17179869184, 29502492402) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29573326901) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29442185048) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122814 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115133 tailBranch122813

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122815 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118974 tailBranch122814

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122828 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30851620665) (Tr.node (17179869184, 29776451222) (Tr.node
    (17179869184, 29457342558) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524594101) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407375493) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30095489135) (Tr.node (17179869184, 29502490052) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29573118188) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29442159529) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122829 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115148 tailBranch122828

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122830 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch118989 tailBranch122829

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122843 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30850125069) (Tr.node (17179869184, 29776383890) (Tr.node
    (17179869184, 29457342467) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524593584) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407375464) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30095465537) (Tr.node (17179869184, 29502488971) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29572882751) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29442130661) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122844 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115163 tailBranch122843

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122845 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch119004 tailBranch122844

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122858 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30848067728) (Tr.node (17179869184, 29776337214) (Tr.node
    (17179869184, 29457341985) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524593578) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407375454) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30095459898) (Tr.node (17179869184, 29502487890) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29572674132) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29442098239) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122859 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115178 tailBranch122858

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122860 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch119019 tailBranch122859

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122873 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30845360541) (Tr.node (17179869184, 29776269932) (Tr.node
    (17179869184, 29457340805) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524593250) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407375317) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30095454261) (Tr.node (17179869184, 29502485542) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29572490699) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29442062057) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122874 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115193 tailBranch122873

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122875 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch119034 tailBranch122874

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122888 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30842655831) (Tr.node (17179869184, 29776202671) (Tr.node
    (17179869184, 29457339625) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524592922) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407375180) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30095448627) (Tr.node (17179869184, 29502483194) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29572307310) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29442025880) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122889 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115208 tailBranch122888

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122890 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch119049 tailBranch122889

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122903 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30839215049) (Tr.node (17179869184, 29776135432) (Tr.node
    (17179869184, 29457339143) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524592917) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407374770) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30095425107) (Tr.node (17179869184, 29502479094) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29572123965) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29441985739) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122904 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115223 tailBranch122903

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122905 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch119064 tailBranch122904

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122918 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30836514648) (Tr.node (17179869184, 29776043877) (Tr.node
    (17179869184, 29457337963) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524592589) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407374632) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30095419473) (Tr.node (17179869184, 29502472759) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29571964153) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29441945602) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122919 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115238 tailBranch122918

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122920 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch119079 tailBranch122919

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122933 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30833080861) (Tr.node (17179869184, 29775924281) (Tr.node
    (17179869184, 29457337481) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524591107) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407374622) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30095395987) (Tr.node (17179869184, 29502463703) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29571804380) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29441909437) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122934 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115253 tailBranch122933

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122935 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch119094 tailBranch122934

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122948 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30829650206) (Tr.node (17179869184, 29775804723) (Tr.node
    (17179869184, 29457336999) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524589625) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407374612) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30095372513) (Tr.node (17179869184, 29502454648) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29571644644) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29441873276) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122949 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115268 tailBranch122948

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122950 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch119109 tailBranch122949

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122963 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30825401281) (Tr.node (17179869184, 29775713239) (Tr.node
    (17179869184, 29457335821) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524588144) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407374583) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30095366875) (Tr.node (17179869184, 29502442392) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29571506796) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29441833155) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122964 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115283 tailBranch122963

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122965 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch119124 tailBranch122964

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122978 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30821156224) (Tr.node (17179869184, 29775621784) (Tr.node
    (17179869184, 29457333639) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524586662) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407374573) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30095343434) (Tr.node (17179869184, 29502433340) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29571389212) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29441788869) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122979 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115298 tailBranch122978

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122980 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch119139 tailBranch122979

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122993 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30817733517) (Tr.node (17179869184, 29775502358) (Tr.node
    (17179869184, 29457332460) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524583198) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407374436) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30095290047) (Tr.node (17179869184, 29502424289) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29571290275) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29441740214) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122994 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115313 tailBranch122993

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch122995 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch119154 tailBranch122994

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123008 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30814313920) (Tr.node (17179869184, 29775382971) (Tr.node
    (17179869184, 29457331282) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524579734) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407374299) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30095236686) (Tr.node (17179869184, 29502415240) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29571191362) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29441691565) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123009 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115328 tailBranch123008

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123010 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch119169 tailBranch123009

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123023 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30811625680) (Tr.node (17179869184, 29775231929) (Tr.node
    (17179869184, 29457330104) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524578253) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407373890) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30095183350) (Tr.node (17179869184, 29502402993) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29571073872) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29441647295) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123024 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115343 tailBranch123023

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123025 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch119184 tailBranch123024

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123038 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30808212986) (Tr.node (17179869184, 29775080935) (Tr.node
    (17179869184, 29457327924) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524577924) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407373064) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30095088046) (Tr.node (17179869184, 29502393946) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29570975002) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29441607195) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123039 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115358 tailBranch123038

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123040 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch119199 tailBranch123039

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123053 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30803991057) (Tr.node (17179869184, 29774894614) (Tr.node
    (17179869184, 29457326746) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524576444) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407372238) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30094938737) (Tr.node (17179869184, 29502384901) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29570876155) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29441567100) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123054 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115373 tailBranch123053

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123055 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch119214 tailBranch123054

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123068 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30799772950) (Tr.node (17179869184, 29774708353) (Tr.node
    (17179869184, 29457325568) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524574964) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407371412) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30094789498) (Tr.node (17179869184, 29502375857) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29570777332) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29441527010) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123069 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115388 tailBranch123068

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123070 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch119229 tailBranch123069

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123083 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30794662946) (Tr.node (17179869184, 29774483107) (Tr.node
    (17179869184, 29457323389) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524571506) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407370586) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30094694284) (Tr.node (17179869184, 29502366815) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29570659969) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29441490882) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123084 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115403 tailBranch123083

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123085 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch119244 tailBranch123084

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123098 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30788577417) (Tr.node (17179869184, 29774296952) (Tr.node
    (17179869184, 29457321211) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524568049) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407370177) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30094545213) (Tr.node (17179869184, 29502354580) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29570561189) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29441450803) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123099 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115418 tailBranch123098

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123100 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch119259 tailBranch123099

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123113 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30782497383) (Tr.node (17179869184, 29774071862) (Tr.node
    (17179869184, 29457317726) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524564592) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407370040) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30094450065) (Tr.node (17179869184, 29502345540) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29570443886) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29441410728) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123114 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115433 tailBranch123113

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123115 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch119274 tailBranch123114

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123128 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30776422834) (Tr.node (17179869184, 29773846843) (Tr.node
    (17179869184, 29457314242) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524561136) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407369903) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30094354962) (Tr.node (17179869184, 29502336501) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29570326612) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29441370658) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123129 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115448 tailBranch123128

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123130 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch119289 tailBranch123129

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123143 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30769293482) (Tr.node (17179869184, 29773660841) (Tr.node
    (17179869184, 29457312065) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524559656) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407369893) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30094259904) (Tr.node (17179869184, 29502324273) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29570227894) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29441334546) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123144 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115463 tailBranch123143

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123145 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch119304 tailBranch123144

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123158 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30763228957) (Tr.node (17179869184, 29773435978) (Tr.node
    (17179869184, 29457309887) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524559327) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407369865) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30094206608) (Tr.node (17179869184, 29502315237) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29570146129) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29441294486) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123159 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115478 tailBranch123158

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123160 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch119319 tailBranch123159

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123173 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30758141499) (Tr.node (17179869184, 29773211185) (Tr.node
    (17179869184, 29457306405) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524557848) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407369854) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30094183053) (Tr.node (17179869184, 29502303014) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29570079712) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29441250274) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123174 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115493 tailBranch123173

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123175 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch119334 tailBranch123174

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123188 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30753058615) (Tr.node (17179869184, 29772986464) (Tr.node
    (17179869184, 29457302923) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524556369) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407369844) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30094159509) (Tr.node (17179869184, 29502290792) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29570013312) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29441206068) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123189 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115508 tailBranch123188

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123190 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch119349 tailBranch123189

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123203 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30747012248) (Tr.node (17179869184, 29772719280) (Tr.node
    (17179869184, 29457300746) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524556040) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407369816) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30094153705) (Tr.node (17179869184, 29502281759) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29569946927) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29441161867) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123204 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115523 tailBranch123203

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123205 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch119364 tailBranch123204

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123218 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30741937654) (Tr.node (17179869184, 29772405991) (Tr.node
    (17179869184, 29457299569) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524556035) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407369788) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30094130194) (Tr.node (17179869184, 29502269542) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29569894279) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29441121825) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123219 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115538 tailBranch123218

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123220 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch119379 tailBranch123219

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123233 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30737748243) (Tr.node (17179869184, 29772138961) (Tr.node
    (17179869184, 29457299086) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524556030) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407369598) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30094124390) (Tr.node (17179869184, 29502253661) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29569853770) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29441085736) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123234 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115553 tailBranch123233

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123235 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch119394 tailBranch123234

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123248 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30733562585) (Tr.node (17179869184, 29771872016) (Tr.node
    (17179869184, 29457298602) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524556026) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407369408) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30094118589) (Tr.node (17179869184, 29502237783) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29569813272) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29441049651) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123249 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115568 tailBranch123248

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123250 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch119409 tailBranch123249

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123263 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30728503263) (Tr.node (17179869184, 29771647586) (Tr.node
    (17179869184, 29457297425) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524555697) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407369380) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30094118588) (Tr.node (17179869184, 29502221907) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29569783315) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29441009624) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123264 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115583 tailBranch123263

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123265 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch119424 tailBranch123264

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123278 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30722489317) (Tr.node (17179869184, 29771380824) (Tr.node
    (17179869184, 29457295251) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524554223) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407369352) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30094118587) (Tr.node (17179869184, 29502209696) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29569742838) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29440973547) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123279 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115598 tailBranch123278

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123280 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch119439 tailBranch123279

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123293 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30717438214) (Tr.node (17179869184, 29771156522) (Tr.node
    (17179869184, 29457293077) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524553894) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407369342) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30094112542) (Tr.node (17179869184, 29502200668) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29569690268) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29440941214) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123294 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115613 tailBranch123293

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123295 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch119454 tailBranch123294

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123308 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30712391619) (Tr.node (17179869184, 29770932291) (Tr.node
    (17179869184, 29457290903) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524553565) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407369331) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30094106500) (Tr.node (17179869184, 29502191642) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29569637710) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29440908884) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123309 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115628 tailBranch123308

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123310 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch119469 tailBranch123309

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123323 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30708220907) (Tr.node (17179869184, 29770746796) (Tr.node
    (17179869184, 29457287428) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524553560) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407369303) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30094106499) (Tr.node (17179869184, 29502182617) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29569597257) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29440876558) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123324 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115643 tailBranch123323

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123325 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch119484 tailBranch123324

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123338 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30704841319) (Tr.node (17179869184, 29770596344) (Tr.node
    (17179869184, 29457282351) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524553232) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407369114) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30094100468) (Tr.node (17179869184, 29502176294) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29569556813) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29440847769) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123339 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115658 tailBranch123338

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123340 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch119499 tailBranch123339

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123353 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30700678768) (Tr.node (17179869184, 29770477252) (Tr.node
    (17179869184, 29457277274) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524551760) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407368924) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30094100467) (Tr.node (17179869184, 29502172192) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29569526883) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29440822310) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123354 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115673 tailBranch123353

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123355 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch119514 tailBranch123354

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123368 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30696519919) (Tr.node (17179869184, 29770358198) (Tr.node
    (17179869184, 29457272197) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524550289) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407368734) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30094100466) (Tr.node (17179869184, 29502168090) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29569496960) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29440796854) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123369 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115688 tailBranch123368

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123370 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch119529 tailBranch123369

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123383 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30692364764) (Tr.node (17179869184, 29770207909) (Tr.node
    (17179869184, 29457265216) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524546858) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407368545) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30094094749) (Tr.node (17179869184, 29502165730) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29569475963) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29440774522) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123384 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115703 tailBranch123383

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123385 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch119544 tailBranch123384

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123398 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30688995197) (Tr.node (17179869184, 29770057668) (Tr.node
    (17179869184, 29457260141) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524545386) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407368517) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30094089034) (Tr.node (17179869184, 29502163370) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29569462311) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29440749073) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123399 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115718 tailBranch123398

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123400 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch119559 tailBranch123399

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123413 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30685628619) (Tr.node (17179869184, 29769907474) (Tr.node
    (17179869184, 29457253162) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524541957) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407368506) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30094083322) (Tr.node (17179869184, 29502159271) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29569441326) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29440720303) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123414 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115733 tailBranch123413

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123415 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch119574 tailBranch123414

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123428 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30682265024) (Tr.node (17179869184, 29769757328) (Tr.node
    (17179869184, 29457246185) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524538528) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407368496) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30094077612) (Tr.node (17179869184, 29502155173) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29569420345) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29440691536) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123429 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115748 tailBranch123428

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123430 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch119589 tailBranch123429

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123443 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30678126765) (Tr.node (17179869184, 29769607228) (Tr.node
    (17179869184, 29457237002) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524535100) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407368360) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30094077612) (Tr.node (17179869184, 29502152814) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29569390470) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29440666095) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123444 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115763 tailBranch123443

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123445 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch119604 tailBranch123444

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123458 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30673135217) (Tr.node (17179869184, 29769488353) (Tr.node
    (17179869184, 29457225312) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524528901) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407367954) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30094071663) (Tr.node (17179869184, 29502150456) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29569350135) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29440640657) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123459 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115778 tailBranch123458

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123460 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch119619 tailBranch123459

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123473 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30667212179) (Tr.node (17179869184, 29769369514) (Tr.node
    (17179869184, 29457213624) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524525473) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407367136) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30094071663) (Tr.node (17179869184, 29502146360) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29569309811) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29440611902) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123474 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115793 tailBranch123473

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123475 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch119634 tailBranch123474

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123488 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30661294371) (Tr.node (17179869184, 29769250713) (Tr.node
    (17179869184, 29457201937) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524522047) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407366317) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30094071662) (Tr.node (17179869184, 29502142265) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29569269495) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29440583150) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123489 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115808 tailBranch123488

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123490 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch119649 tailBranch123489

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123503 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30656314456) (Tr.node (17179869184, 29769159449) (Tr.node
    (17179869184, 29457187444) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524518621) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407365498) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30094065992) (Tr.node (17179869184, 29502138170) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29569229190) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29440550879) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123504 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115823 tailBranch123503

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123505 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch119664 tailBranch123504

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123518 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30651338930) (Tr.node (17179869184, 29769092083) (Tr.node
    (17179869184, 29457175761) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524517150) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407365092) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30094065992) (Tr.node (17179869184, 29502131865) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29569176883) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29440522133) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123519 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115838 tailBranch123518

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123520 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch119679 tailBranch123519

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123533 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30647217520) (Tr.node (17179869184, 29769000884) (Tr.node
    (17179869184, 29457161272) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524516819) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407364956) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30094060333) (Tr.node (17179869184, 29502125560) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29569136594) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29440493391) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123534 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115853 tailBranch123533

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123535 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch119694 tailBranch123534

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123548 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30643099737) (Tr.node (17179869184, 29768909714) (Tr.node
    (17179869184, 29457146786) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524516488) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407364820) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30094054676) (Tr.node (17179869184, 29502119256) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29569096315) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29440464653) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123549 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115868 tailBranch123548

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123550 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch119709 tailBranch123549

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123563 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30639753085) (Tr.node (17179869184, 29768818573) (Tr.node
    (17179869184, 29457132301) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524516484) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407364810) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30094054676) (Tr.node (17179869184, 29502110269) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29569044052) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29440439233) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123564 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115883 tailBranch123563

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123565 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch119724 tailBranch123564

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123578 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30637096546) (Tr.node (17179869184, 29768727460) (Tr.node
    (17179869184, 29457120623) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524516154) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407364782) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30094048803) (Tr.node (17179869184, 29502103967) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29568978253) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29440410502) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123579 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115898 tailBranch123578

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123580 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch119739 tailBranch123579

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123593 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30635049519) (Tr.node (17179869184, 29768660172) (Tr.node
    (17179869184, 29457111448) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524516150) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407364772) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30094025564) (Tr.node (17179869184, 29502099875) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29568897369) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29440381774) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123594 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115913 tailBranch123593

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123595 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch119754 tailBranch123594

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123608 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30633004288) (Tr.node (17179869184, 29768592904) (Tr.node
    (17179869184, 29457102275) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524516146) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407364762) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30094002335) (Tr.node (17179869184, 29502095783) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29568816505) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29440353050) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123609 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115928 tailBranch123608

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123610 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch119769 tailBranch123609

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123623 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30631487499) (Tr.node (17179869184, 29768501893) (Tr.node
    (17179869184, 29457095302) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524515658) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407364751) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30093996460) (Tr.node (17179869184, 29502093425) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29568750747) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29440320814) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123624 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115943 tailBranch123623

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123625 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch119784 tailBranch123624

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123638 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30630419601) (Tr.node (17179869184, 29768383575) (Tr.node
    (17179869184, 29457086132) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524515170) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407364615) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30093990588) (Tr.node (17179869184, 29502089334) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29568685004) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29440284863) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123639 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115958 tailBranch123638

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123640 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch119799 tailBranch123639

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123653 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30629352638) (Tr.node (17179869184, 29768292613) (Tr.node
    (17179869184, 29457079161) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524514682) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407364605) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30093990587) (Tr.node (17179869184, 29502083039) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29568604204) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29440252634) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123654 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115973 tailBranch123653

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123655 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch119814 tailBranch123654

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123668 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30628286606) (Tr.node (17179869184, 29768201679) (Tr.node
    (17179869184, 29457072191) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524514194) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407364595) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30093990586) (Tr.node (17179869184, 29502076745) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29568523424) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29440220409) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123669 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch115988 tailBranch123668

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123670 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch119829 tailBranch123669

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123683 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30627589108) (Tr.node (17179869184, 29768083490) (Tr.node
    (17179869184, 29457063025) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524514190) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407364459) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30093990585) (Tr.node (17179869184, 29502067775) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29568426053) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29440191700) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123684 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116003 tailBranch123683

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123685 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch119844 tailBranch123684

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123698 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30626525290) (Tr.node (17179869184, 29767934497) (Tr.node
    (17179869184, 29457053860) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524513862) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407364449) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30093985039) (Tr.node (17179869184, 29502055656) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29568345308) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29440159483) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123699 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116018 tailBranch123698

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123700 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch119859 tailBranch123699

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123713 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30625828721) (Tr.node (17179869184, 29767785551) (Tr.node
    (17179869184, 29457042200) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524513533) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407364313) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30093962577) (Tr.node (17179869184, 29502046688) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29568247987) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29440123557) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123714 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116033 tailBranch123713

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123715 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch119874 tailBranch123714

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123728 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30625132759) (Tr.node (17179869184, 29767636652) (Tr.node
    (17179869184, 29457030542) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524513205) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407364177) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30093940125) (Tr.node (17179869184, 29502037721) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29568150690) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29440087635) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123729 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116048 tailBranch123728

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123730 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch119889 tailBranch123729

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123743 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30624725672) (Tr.node (17179869184, 29767453453) (Tr.node
    (17179869184, 29457016090) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524511746) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407363773) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30093889449) (Tr.node (17179869184, 29502025609) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29568053415) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29440055428) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123744 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116063 tailBranch123743

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123745 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch119904 tailBranch123744

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123758 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30624318938) (Tr.node (17179869184, 29767232428) (Tr.node
    (17179869184, 29457004435) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524511418) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407363369) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30093799257) (Tr.node (17179869184, 29502009880) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29567972735) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29440019516) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123759 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116078 tailBranch123758

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123760 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch119919 tailBranch123759

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123773 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30623625355) (Tr.node (17179869184, 29766970055) (Tr.node
    (17179869184, 29456989987) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524511089) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407362554) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30093709107) (Tr.node (17179869184, 29501990065) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29567907091) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29439987317) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123774 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116093 tailBranch123773

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41802317817)`. -/
def tailBranch123775 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41802317817) tailBranch119934 tailBranch123774

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123788 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30622932374) (Tr.node (17179869184, 29766707765) (Tr.node
    (17179869184, 29456975542) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524510761) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407361739) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30093618997) (Tr.node (17179869184, 29501970253) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29567841463) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29439955121) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123789 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116108 tailBranch123788

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41802171118)`. -/
def tailBranch123790 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41802171118) tailBranch119949 tailBranch123789

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123803 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30621877805) (Tr.node (17179869184, 29766486922) (Tr.node
    (17179869184, 29456963890) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524509304) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407361335) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30093478211) (Tr.node (17179869184, 29501950445) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29567775851) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29439919222) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123804 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116123 tailBranch123803

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41778980782)`. -/
def tailBranch123805 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41778980782) tailBranch119964 tailBranch123804

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123818 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30621185744) (Tr.node (17179869184, 29766224809) (Tr.node
    (17179869184, 29456954732) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524507847) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407361199) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30093337490) (Tr.node (17179869184, 29501934725) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29567723708) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29439879419) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123819 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116138 tailBranch123818

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41778865018)`. -/
def tailBranch123820 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41778865018) tailBranch119979 tailBranch123819

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123833 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30620779695) (Tr.node (17179869184, 29766004091) (Tr.node
    (17179869184, 29456945576) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524504458) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407361189) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30093247463) (Tr.node (17179869184, 29501919007) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29567683482) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29439843528) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123834 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116153 tailBranch123833

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41749513580)`. -/
def tailBranch123835 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41749513580) tailBranch119994 tailBranch123834

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123848 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30620373998) (Tr.node (17179869184, 29765783442) (Tr.node
    (17179869184, 29456936420) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524501069) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407361178) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30093157478) (Tr.node (17179869184, 29501903292) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29567643267) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29439807641) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123849 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116168 tailBranch123848

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41720383665)`. -/
def tailBranch123850 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41720383665) tailBranch120009 tailBranch123849

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123863 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30620177882) (Tr.node (17179869184, 29765521601) (Tr.node
    (17179869184, 29456927266) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524499612) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407361043) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30093017002) (Tr.node (17179869184, 29501883498) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29567591166) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29439771759) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123864 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116183 tailBranch123863

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41720213760)`. -/
def tailBranch123865 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41720213760) tailBranch120024 tailBranch123864

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123878 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30619773097) (Tr.node (17179869184, 29765301078) (Tr.node
    (17179869184, 29456920303) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524499283) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407360907) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30092814897) (Tr.node (17179869184, 29501859156) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29567539078) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29439739585) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123879 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116198 tailBranch123878

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41699975431)`. -/
def tailBranch123880 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41699975431) tailBranch120039 tailBranch123879

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123893 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30619577172) (Tr.node (17179869184, 29765039413) (Tr.node
    (17179869184, 29456911152) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524497828) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407360771) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30092540059) (Tr.node (17179869184, 29501839368) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29567473582) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29439703712) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123894 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116213 tailBranch123893

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41679886464)`. -/
def tailBranch123895 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41679886464) tailBranch120054 tailBranch123894

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123908 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30619381415) (Tr.node (17179869184, 29764777831) (Tr.node
    (17179869184, 29456902001) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524496372) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407360635) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30092265347) (Tr.node (17179869184, 29501819583) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29567408102) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29439667843) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123909 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116228 tailBranch123908

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41659944670)`. -/
def tailBranch123910 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41659944670) tailBranch120069 tailBranch123909

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123923 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30619185827) (Tr.node (17179869184, 29764557489) (Tr.node
    (17179869184, 29456895041) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524492989) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407360625) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30092063458) (Tr.node (17179869184, 29501803877) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29567327695) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29439635679) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123924 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116243 tailBranch123923

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41659854772)`. -/
def tailBranch123925 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41659854772) tailBranch120084 tailBranch123924

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123938 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30618783069) (Tr.node (17179869184, 29764296082) (Tr.node
    (17179869184, 29456889970) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524491533) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407360489) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30091789033) (Tr.node (17179869184, 29501788174) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29567230837) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29439603519) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123939 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116258 tailBranch123938

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41634890113)`. -/
def tailBranch123940 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41634890113) tailBranch120099 tailBranch123939

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123953 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30618099667) (Tr.node (17179869184, 29764034757) (Tr.node
    (17179869184, 29456886490) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524488152) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407360479) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30091514733) (Tr.node (17179869184, 29501776077) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29567134002) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29439567664) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123954 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116273 tailBranch123953

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41542236021)`. -/
def tailBranch123955 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41542236021) tailBranch120114 tailBranch123954

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123968 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30617416852) (Tr.node (17179869184, 29763773513) (Tr.node
    (17179869184, 29456883011) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524484771) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407360469) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30091240558) (Tr.node (17179869184, 29501763983) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29567037191) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29439531813) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123969 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116288 tailBranch123968

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41450241394)`. -/
def tailBranch123970 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41450241394) tailBranch120129 tailBranch123969

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123983 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30617014712) (Tr.node (17179869184, 29763512351) (Tr.node
    (17179869184, 29456880824) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524483316) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407360442) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30090882975) (Tr.node (17179869184, 29501748288) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29566956848) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29439492068) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123984 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116303 tailBranch123983

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41425154676)`. -/
def tailBranch123985 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41425154676) tailBranch120144 tailBranch123984

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123998 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30616333340) (Tr.node (17179869184, 29763206730) (Tr.node
    (17179869184, 29456877345) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524482986) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407360256) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30090431013) (Tr.node (17179869184, 29501728527) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29566860086) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29439452328) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch123999 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116318 tailBranch123998

end TernaryGoldbach.MinorArcs.G2TailNum
