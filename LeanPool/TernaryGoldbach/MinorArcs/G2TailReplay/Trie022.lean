/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Trie021
public import LeanPool.TernaryGoldbach.MinorArcs.T2Kernel

/-! # Shared branches of the rounded tail weights -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.G2TailNum

open TernaryGoldbach.MinorArcs.T2K (Tr)

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33322723151)`. -/
def tailBranch91009 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33322723151) (Tr.node (17179869184, 30999192376) (Tr.node (17179869184,
    30138224082) (Tr.node (17179869184, 29592392268) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502717281) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29783355382) (Tr.node (17179869184, 29459168609) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524844606) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30358497872) (Tr.node (17179869184, 29622585251) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29515350644) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30002106393) (Tr.node (17179869184, 29486932551) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552364829) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33322666058)`. -/
def tailBranch91023 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33322666058) (Tr.node (17179869184, 30998002771) (Tr.node (17179869184,
    30137991048) (Tr.node (17179869184, 29592308797) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502713322) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29783249885) (Tr.node (17179869184, 29459115005) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524840253) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30357944493) (Tr.node (17179869184, 29622330585) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29515306875) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30002017465) (Tr.node (17179869184, 29486859799) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552327080) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33322289677)`. -/
def tailBranch91037 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33322289677) (Tr.node (17179869184, 30996170789) (Tr.node (17179869184,
    30137666084) (Tr.node (17179869184, 29592207123) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502711136) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29783172539) (Tr.node (17179869184, 29459067166) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524832632) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30357577019) (Tr.node (17179869184, 29622037505) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29515270492) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30001961608) (Tr.node (17179869184, 29486787058) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552289340) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33321914165)`. -/
def tailBranch91051 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33321914165) (Tr.node (17179869184, 30994340747) (Tr.node (17179869184,
    30137341284) (Tr.node (17179869184, 29592105474) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502708951) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29783095219) (Tr.node (17179869184, 29459019333) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524825013) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30357209797) (Tr.node (17179869184, 29621744509) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29515234115) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30001905773) (Tr.node (17179869184, 29486714329) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552251608) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33319787380)`. -/
def tailBranch91065 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33319787380) (Tr.node (17179869184, 30992512641) (Tr.node (17179869184,
    30136909534) (Tr.node (17179869184, 29591983848) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502704995) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29783041659) (Tr.node (17179869184, 29458965753) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524817395) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30356657837) (Tr.node (17179869184, 29621410451) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29515197745) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30001875317) (Tr.node (17179869184, 29486633692) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552222981) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33314497303)`. -/
def tailBranch91079 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33314497303) (Tr.node (17179869184, 30991326247) (Tr.node (17179869184,
    30136585013) (Tr.node (17179869184, 29591862252) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502701039) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29782964399) (Tr.node (17179869184, 29458906102) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524813044) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30356106255) (Tr.node (17179869184, 29621032663) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29515154012) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30001819539) (Tr.node (17179869184, 29486560983) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552202200) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33304651422)`. -/
def tailBranch91093 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33304651422) (Tr.node (17179869184, 30990642460) (Tr.node (17179869184,
    30136260658) (Tr.node (17179869184, 29591718910) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502698854) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29782910869) (Tr.node (17179869184, 29458852536) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524808694) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30355739560) (Tr.node (17179869184, 29620698782) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29515117653) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30001789100) (Tr.node (17179869184, 29486488285) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552188009) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33294828098)`. -/
def tailBranch91107 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33294828098) (Tr.node (17179869184, 30989959394) (Tr.node (17179869184,
    30135936467) (Tr.node (17179869184, 29591575604) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502696669) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29782857356) (Tr.node (17179869184, 29458798978) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524804345) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30355373117) (Tr.node (17179869184, 29620364997) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29515081301) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30001758672) (Tr.node (17179869184, 29486415599) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552173821) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33289556689)`. -/
def tailBranch91121 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33289556689) (Tr.node (17179869184, 30988777947) (Tr.node (17179869184,
    30135703961) (Tr.node (17179869184, 29591408789) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502694485) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29782803861) (Tr.node (17179869184, 29458751175) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524802351) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30354822945) (Tr.node (17179869184, 29620031307) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29515051639) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30001702985) (Tr.node (17179869184, 29486335014) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552164966) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33279790070)`. -/
def tailBranch91135 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33279790070) (Tr.node (17179869184, 30987597742) (Tr.node (17179869184,
    30135380149) (Tr.node (17179869184, 29591265548) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502693548) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29782769718) (Tr.node (17179869184, 29458708799) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524800357) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30354456890) (Tr.node (17179869184, 29619697712) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29515027984) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30001614491) (Tr.node (17179869184, 29486246127) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552160191) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33264182941)`. -/
def tailBranch91149 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33264182941) (Tr.node (17179869184, 30985786349) (Tr.node (17179869184,
    30135056500) (Tr.node (17179869184, 29591122343) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502691365) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29782716266) (Tr.node (17179869184, 29458671521) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524798364) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30354237396) (Tr.node (17179869184, 29619405221) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29515009656) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30001558837) (Tr.node (17179869184, 29486165566) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552158245) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33248611244)`. -/
def tailBranch91163 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33248611244) (Tr.node (17179869184, 30983976858) (Tr.node (17179869184,
    30134733015) (Tr.node (17179869184, 29590979174) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502689182) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29782662831) (Tr.node (17179869184, 29458634249) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524796372) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30354018052) (Tr.node (17179869184, 29619112813) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29514991331) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30001503205) (Tr.node (17179869184, 29486085017) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552156299) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33233074816)`. -/
def tailBranch91177 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33233074816) (Tr.node (17179869184, 30982799184) (Tr.node (17179869184,
    30134303473) (Tr.node (17179869184, 29590836041) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502688246) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29782585812) (Tr.node (17179869184, 29458601745) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524794379) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30353652971) (Tr.node (17179869184, 29618779527) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29514967692) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30001472796) (Tr.node (17179869184, 29485996173) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552155933) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33210438793)`. -/
def tailBranch91191 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33210438793) (Tr.node (17179869184, 30981622743) (Tr.node (17179869184,
    30133980265) (Tr.node (17179869184, 29590714645) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502686064) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29782480927) (Tr.node (17179869184, 29458569246) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524792388) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30353105501) (Tr.node (17179869184, 29618487274) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29514944056) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30001460038) (Tr.node (17179869184, 29485898631) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552155899) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33179412200)`. -/
def tailBranch91205 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33179412200) (Tr.node (17179869184, 30979820390) (Tr.node (17179869184,
    30133748211) (Tr.node (17179869184, 29590571588) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502683882) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29782403950) (Tr.node (17179869184, 29458541188) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524788048) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30352558404) (Tr.node (17179869184, 29618233339) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29514925739) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30001457379) (Tr.node (17179869184, 29485809812) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552155533) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33148455408)`. -/
def tailBranch91219 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33148455408) (Tr.node (17179869184, 30978019920) (Tr.node (17179869184,
    30133516274) (Tr.node (17179869184, 29590428567) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502681701) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29782326999) (Tr.node (17179869184, 29458513133) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524783709) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30352011679) (Tr.node (17179869184, 29617979476) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29514907426) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30001454721) (Tr.node (17179869184, 29485721007) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552155167) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33125937026)`. -/
def tailBranch91233 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33125937026) (Tr.node (17179869184, 30976845997) (Tr.node (17179869184,
    30133193654) (Tr.node (17179869184, 29590262130) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502677756) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29782273618) (Tr.node (17179869184, 29458485083) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524781717) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30351246686) (Tr.node (17179869184, 29617761200) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29514883805) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30001452064) (Tr.node (17179869184, 29485640513) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552155133) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33110488313)`. -/
def tailBranch91247 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33110488313) (Tr.node (17179869184, 30975050005) (Tr.node (17179869184,
    30132765539) (Tr.node (17179869184, 29590119174) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502675576) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29782220255) (Tr.node (17179869184, 29458452604) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524779726) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30350482212) (Tr.node (17179869184, 29617507492) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29514860189) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30001439343) (Tr.node (17179869184, 29485551737) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552154768) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33100758570)`. -/
def tailBranch91261 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33100758570) (Tr.node (17179869184, 30972501897) (Tr.node (17179869184,
    30132217157) (Tr.node (17179869184, 29589997904) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502674639) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29782186140) (Tr.node (17179869184, 29458415374) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524775391) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30349936330) (Tr.node (17179869184, 29617253857) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29514830594) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30001436685) (Tr.node (17179869184, 29485462974) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552152829) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33091050522)`. -/
def tailBranch91275 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33091050522) (Tr.node (17179869184, 30969956441) (Tr.node (17179869184,
    30131669052) (Tr.node (17179869184, 29589876663) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502673703) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29782152037) (Tr.node (17179869184, 29458378150) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524771056) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30349390819) (Tr.node (17179869184, 29617000293) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29514801005) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30001434029) (Tr.node (17179869184, 29485374224) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552150890) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33075732997)`. -/
def tailBranch91289 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33075732997) (Tr.node (17179869184, 30967413633) (Tr.node (17179869184,
    30130986095) (Tr.node (17179869184, 29589775305) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502671524) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29782098741) (Tr.node (17179869184, 29458340931) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524769066) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30348628223) (Tr.node (17179869184, 29616708699) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29514777399) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30001433937) (Tr.node (17179869184, 29485293775) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552148952) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33060449472)`. -/
def tailBranch91303 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33060449472) (Tr.node (17179869184, 30965622966) (Tr.node (17179869184,
    30130438478) (Tr.node (17179869184, 29589692043) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502667585) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29782064654) (Tr.node (17179869184, 29458308469) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524767075) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30348083317) (Tr.node (17179869184, 29616455269) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29514759099) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30001428937) (Tr.node (17179869184, 29485221218) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552148586) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33050783892)`. -/
def tailBranch91317 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33050783892) (Tr.node (17179869184, 30963834157) (Tr.node (17179869184,
    30130011155) (Tr.node (17179869184, 29589590741) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502665406) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29782011401) (Tr.node (17179869184, 29458271261) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524762745) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30347538780) (Tr.node (17179869184, 29616163853) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29514740803) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30001423939) (Tr.node (17179869184, 29485156141) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552146650) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33041139671)`. -/
def tailBranch91331 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33041139671) (Tr.node (17179869184, 30962047202) (Tr.node (17179869184,
    30129584048) (Tr.node (17179869184, 29589489463) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502663227) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29781958165) (Tr.node (17179869184, 29458234058) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524758415) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30346994612) (Tr.node (17179869184, 29615872519) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29514722510) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30001418944) (Tr.node (17179869184, 29485091075) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552144714) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33035797925)`. -/
def tailBranch91345 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33035797925) (Tr.node (17179869184, 30959517453) (Tr.node (17179869184,
    30129157155) (Tr.node (17179869184, 29589406255) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502659291) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29781924101) (Tr.node (17179869184, 29458191789) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524750848) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30346234557) (Tr.node (17179869184, 29615581267) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29514708844) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30001401610) (Tr.node (17179869184, 29485026018) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552139971) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33033486242)`. -/
def tailBranch91359 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33033486242) (Tr.node (17179869184, 30956118072) (Tr.node (17179869184,
    30128835356) (Tr.node (17179869184, 29589305032) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502657113) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29781870908) (Tr.node (17179869184, 29458149526) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524746519) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30345222996) (Tr.node (17179869184, 29615328093) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29514699130) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30001384283) (Tr.node (17179869184, 29484968030) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552135230) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33028175929)`. -/
def tailBranch91373 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33028175929) (Tr.node (17179869184, 30953592718) (Tr.node (17179869184,
    30128408948) (Tr.node (17179869184, 29589221860) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502653178) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29781817732) (Tr.node (17179869184, 29458112337) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524744529) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30344463811) (Tr.node (17179869184, 29615110311) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29514689417) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30001379286) (Tr.node (17179869184, 29484902994) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552126451) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33022877248)`. -/
def tailBranch91387 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33022877248) (Tr.node (17179869184, 30951069972) (Tr.node (17179869184,
    30127982754) (Tr.node (17179869184, 29589138709) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502649244) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29781764574) (Tr.node (17179869184, 29458075154) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524742539) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30343705138) (Tr.node (17179869184, 29614892590) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29514679707) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30001374291) (Tr.node (17179869184, 29484837968) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552117674) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33013391592)`. -/
def tailBranch91401 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33013391592) (Tr.node (17179869184, 30949288737) (Tr.node (17179869184,
    30127661341) (Tr.node (17179869184, 29589055579) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502647066) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29781730539) (Tr.node (17179869184, 29458042719) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524741990) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30343162139) (Tr.node (17179869184, 29614707561) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29514669998) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30001374195) (Tr.node (17179869184, 29484765495) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552112935) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33008108202)`. -/
def tailBranch91415 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33008108202) (Tr.node (17179869184, 30948119170) (Tr.node (17179869184,
    30127235631) (Tr.node (17179869184, 29588954470) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502646130) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29781677423) (Tr.node (17179869184, 29458014705) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524740002) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30342404646) (Tr.node (17179869184, 29614552550) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29514656347) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30001371594) (Tr.node (17179869184, 29484700488) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552108196) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33002836309)`. -/
def tailBranch91429 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33002836309) (Tr.node (17179869184, 30947432225) (Tr.node (17179869184,
    30126691119) (Tr.node (17179869184, 29588871377) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502645918) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29781601014) (Tr.node (17179869184, 29457990790) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524738013) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30341862246) (Tr.node (17179869184, 29614424888) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29514638086) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30001371498) (Tr.node (17179869184, 29484628038) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552106259) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32997575865)`. -/
def tailBranch91443 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32997575865) (Tr.node (17179869184, 30946745985) (Tr.node (17179869184,
    30126146880) (Tr.node (17179869184, 29588788303) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502645706) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29781524632) (Tr.node (17179869184, 29457966877) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524736026) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30341320212) (Tr.node (17179869184, 29614297261) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29514619828) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30001371403) (Tr.node (17179869184, 29484555600) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552104322) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32988203348)`. -/
def tailBranch91457 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32988203348) (Tr.node (17179869184, 30945581141) (Tr.node (17179869184,
    30125721697) (Tr.node (17179869184, 29588721463) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502645494) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29781420772) (Tr.node (17179869184, 29457946736) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524735476) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30340778542) (Tr.node (17179869184, 29614194303) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29514606183) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30001366435) (Tr.node (17179869184, 29484490620) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552102386) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32982958025)`. -/
def tailBranch91471 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32982958025) (Tr.node (17179869184, 30943813175) (Tr.node (17179869184,
    30125296727) (Tr.node (17179869184, 29588654640) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502645492) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29781344431) (Tr.node (17179869184, 29457930042) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524734927) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30340023557) (Tr.node (17179869184, 29614066756) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29514587932) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30001366339) (Tr.node (17179869184, 29484425649) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552097654) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32973636069)`. -/
def tailBranch91485 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32973636069) (Tr.node (17179869184, 30942047022) (Tr.node (17179869184,
    30124975939) (Tr.node (17179869184, 29588571637) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502645185) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29781240650) (Tr.node (17179869184, 29457913350) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524734921) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30339482484) (Tr.node (17179869184, 29613963850) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29514564410) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30001366243) (Tr.node (17179869184, 29484353246) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552095718) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32964334182)`. -/
def tailBranch91499 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32964334182) (Tr.node (17179869184, 30940282677) (Tr.node (17179869184,
    30124655312) (Tr.node (17179869184, 29588488654) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502644878) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29781136903) (Tr.node (17179869184, 29457896661) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524734916) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30338941774) (Tr.node (17179869184, 29613860974) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29514540891) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30001366147) (Tr.node (17179869184, 29484280853) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552093783) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32949840297)`. -/
def tailBranch91513 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32949840297) (Tr.node (17179869184, 30939120941) (Tr.node (17179869184,
    30124424072) (Tr.node (17179869184, 29588387758) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502643753) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29781033190) (Tr.node (17179869184, 29457876533) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524734367) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30338578984) (Tr.node (17179869184, 29613758126) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29514511437) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30001361198) (Tr.node (17179869184, 29484215911) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552089055) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32940568365)`. -/
def tailBranch91527 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32940568365) (Tr.node (17179869184, 30938435519) (Tr.node (17179869184,
    30124103813) (Tr.node (17179869184, 29588286886) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502643447) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29780897898) (Tr.node (17179869184, 29457852645) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524732385) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30338358564) (Tr.node (17179869184, 29613677241) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29514481989) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30001361101) (Tr.node (17179869184, 29484143541) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552087120) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32926148803)`. -/
def tailBranch91541 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32926148803) (Tr.node (17179869184, 30937276704) (Tr.node (17179869184,
    30123872763) (Tr.node (17179869184, 29588166372) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502642322) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29780794244) (Tr.node (17179869184, 29457832522) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524730402) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30338245105) (Tr.node (17179869184, 29613615675) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29514445942) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30001356159) (Tr.node (17179869184, 29484078617) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552085186) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32911760019)`. -/
def tailBranch91555 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32911760019) (Tr.node (17179869184, 30936119070) (Tr.node (17179869184,
    30123641829) (Tr.node (17179869184, 29588045887) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502641198) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29780690624) (Tr.node (17179869184, 29457812402) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524728420) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30338131722) (Tr.node (17179869184, 29613554125) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29514409902) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30001351219) (Tr.node (17179869184, 29484013702) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552083251) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32902527804)`. -/
def tailBranch91569 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32902527804) (Tr.node (17179869184, 30934962616) (Tr.node (17179869184,
    30123322145) (Tr.node (17179869184, 29587904035) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502638744) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29780614401) (Tr.node (17179869184, 29457792284) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524724116) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30338089950) (Tr.node (17179869184, 29613509245) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29514373868) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30001334141) (Tr.node (17179869184, 29483955825) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552078530) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32888212262)`. -/
def tailBranch91583 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32888212262) (Tr.node (17179869184, 30933213076) (Tr.node (17179869184,
    30123091400) (Tr.node (17179869184, 29587783605) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502636291) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29780561363) (Tr.node (17179869184, 29457768411) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524722134) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30338048207) (Tr.node (17179869184, 29613447735) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29514330578) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30001297647) (Tr.node (17179869184, 29483904579) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552069802) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32879009580)`. -/
def tailBranch91597 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32879009580) (Tr.node (17179869184, 30932058432) (Tr.node (17179869184,
    30122860770) (Tr.node (17179869184, 29587682835) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502635167) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29780527306) (Tr.node (17179869184, 29457740463) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524721585) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30338042982) (Tr.node (17179869184, 29613366994) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29514294556) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30001234477) (Tr.node (17179869184, 29483853340) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552055845) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32869826376)`. -/
def tailBranch91611 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32869826376) (Tr.node (17179869184, 30930904961) (Tr.node (17179869184,
    30122630255) (Tr.node (17179869184, 29587582090) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502634043) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29780493261) (Tr.node (17179869184, 29457712519) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524721036) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30338037761) (Tr.node (17179869184, 29613286275) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29514258541) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30001171332) (Tr.node (17179869184, 29483802110) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552041892) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32864600940)`. -/
def tailBranch91625 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32864600940) (Tr.node (17179869184, 30929162073) (Tr.node (17179869184,
    30122399855) (Tr.node (17179869184, 29587461759) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502633736) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29780459226) (Tr.node (17179869184, 29457680180) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524719056) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30337996173) (Tr.node (17179869184, 29613183738) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29514229121) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30001134863) (Tr.node (17179869184, 29483757102) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552033167) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32855465888)`. -/
def tailBranch91639 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32855465888) (Tr.node (17179869184, 30928010403) (Tr.node (17179869184,
    30122081156) (Tr.node (17179869184, 29587361058) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502632613) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29780406279) (Tr.node (17179869184, 29457652243) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524717077) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30337990946) (Tr.node (17179869184, 29613081230) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29514193119) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30001117781) (Tr.node (17179869184, 29483705888) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552019221) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32846350048)`. -/
def tailBranch91653 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32846350048) (Tr.node (17179869184, 30927327082) (Tr.node (17179869184,
    30121850944) (Tr.node (17179869184, 29587260383) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502632306) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29780372261) (Tr.node (17179869184, 29457628384) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524712782) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30337987445) (Tr.node (17179869184, 29613000568) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29514163709) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30001100706) (Tr.node (17179869184, 29483648069) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552010498) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32837253338)`. -/
def tailBranch91667 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32837253338) (Tr.node (17179869184, 30926644452) (Tr.node (17179869184,
    30121620847) (Tr.node (17179869184, 29587159732) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502631999) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29780338255) (Tr.node (17179869184, 29457604529) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524708488) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30337983948) (Tr.node (17179869184, 29612919929) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29514134304) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30001083638) (Tr.node (17179869184, 29483590259) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552001778) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32828175679)`. -/
def tailBranch91681 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32828175679) (Tr.node (17179869184, 30925497339) (Tr.node (17179869184,
    30121464742) (Tr.node (17179869184, 29587076940) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502631996) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29780285374) (Tr.node (17179869184, 29457584428) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524704194) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30337978756) (Tr.node (17179869184, 29612839312) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29514098324) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30001066576) (Tr.node (17179869184, 29483539066) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551997058) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32822976804)`. -/
def tailBranch91695 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32822976804) (Tr.node (17179869184, 30924351384) (Tr.node (17179869184,
    30121368268) (Tr.node (17179869184, 29586976343) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502631788) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29780232510) (Tr.node (17179869184, 29457567759) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524702215) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30337937520) (Tr.node (17179869184, 29612758718) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29514062351) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30001061605) (Tr.node (17179869184, 29483494086) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551995119) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32813946156)`. -/
def tailBranch91709 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32813946156) (Tr.node (17179869184, 30923670003) (Tr.node (17179869184,
    30121317107) (Tr.node (17179869184, 29586893587) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502631580) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29780198526) (Tr.node (17179869184, 29457554201) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524697924) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30337896311) (Tr.node (17179869184, 29612656380) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29514019146) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30001056636) (Tr.node (17179869184, 29483454917) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551993180) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32804934303)`. -/
def tailBranch91723 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32804934303) (Tr.node (17179869184, 30922989309) (Tr.node (17179869184,
    30121265972) (Tr.node (17179869184, 29586810852) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502631372) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29780164553) (Tr.node (17179869184, 29457540645) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524693634) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30337855129) (Tr.node (17179869184, 29612554071) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29513975948) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30001051669) (Tr.node (17179869184, 29483415753) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551991242) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32799754090)`. -/
def tailBranch91737 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32799754090) (Tr.node (17179869184, 30921847866) (Tr.node (17179869184,
    30121245847) (Tr.node (17179869184, 29586710338) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502631370) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29780111755) (Tr.node (17179869184, 29457527091) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524691655) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30337849914) (Tr.node (17179869184, 29612473534) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29513924862) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30001046704) (Tr.node (17179869184, 29483376595) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551990866) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32797342132)`. -/
def tailBranch91751 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32797342132) (Tr.node (17179869184, 30921168136) (Tr.node (17179869184,
    30121194781) (Tr.node (17179869184, 29586590329) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502631063) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29780058975) (Tr.node (17179869184, 29457510433) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524687367) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30337846512) (Tr.node (17179869184, 29612371289) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29513865230) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30001029700) (Tr.node (17179869184, 29483342841) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551990839) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32792190115)`. -/
def tailBranch91765 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32792190115) (Tr.node (17179869184, 30920029508) (Tr.node (17179869184,
    30121098675) (Tr.node (17179869184, 29586470349) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502631061) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29780025025) (Tr.node (17179869184, 29457493778) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524685389) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30337841316) (Tr.node (17179869184, 29612269073) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29513796394) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30001024736) (Tr.node (17179869184, 29483309091) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551989947) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32787048732)`. -/
def tailBranch91779 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32787048732) (Tr.node (17179869184, 30918892023) (Tr.node (17179869184,
    30121002617) (Tr.node (17179869184, 29586350399) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502631059) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779991086) (Tr.node (17179869184, 29457477125) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524683411) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30337836124) (Tr.node (17179869184, 29612166885) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29513727571) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30001019773) (Tr.node (17179869184, 29483275347) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551989055) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32784642515)`. -/
def tailBranch91793 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32784642515) (Tr.node (17179869184, 30918213536) (Tr.node (17179869184,
    30120847523) (Tr.node (17179869184, 29586249970) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502630851) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779971822) (Tr.node (17179869184, 29457463577) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524682860) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30337795254) (Tr.node (17179869184, 29612086421) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29513667967) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30001002803) (Tr.node (17179869184, 29483246601) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551988163) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32782241245)`. -/
def tailBranch91807 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32782241245) (Tr.node (17179869184, 30917078845) (Tr.node (17179869184,
    30120751535) (Tr.node (17179869184, 29586167324) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502629930) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779963100) (Tr.node (17179869184, 29457452813) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524682309) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30337790056) (Tr.node (17179869184, 29612025078) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29513599170) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30000997841) (Tr.node (17179869184, 29483212868) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551988135) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32777144720)`. -/
def tailBranch91821 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32777144720) (Tr.node (17179869184, 30915945290) (Tr.node (17179869184,
    30120655593) (Tr.node (17179869184, 29586066949) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502627788) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779960794) (Tr.node (17179869184, 29457444513) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524682303) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30337786715) (Tr.node (17179869184, 29611980257) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29513530385) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30000992881) (Tr.node (17179869184, 29483184130) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551987762) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32772058629)`. -/
def tailBranch91835 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32772058629) (Tr.node (17179869184, 30914812869) (Tr.node (17179869184,
    30120559699) (Tr.node (17179869184, 29585966600) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502625646) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779958489) (Tr.node (17179869184, 29457436215) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524682297) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30337783376) (Tr.node (17179869184, 29611935448) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29513461612) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30000987923) (Tr.node (17179869184, 29483155396) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551987388) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32769663118)`. -/
def tailBranch91849 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32769663118) (Tr.node (17179869184, 30914135901) (Tr.node (17179869184,
    30120463852) (Tr.node (17179869184, 29585846822) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502624725) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779949781) (Tr.node (17179869184, 29457430059) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524681956) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30337778214) (Tr.node (17179869184, 29611874166) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29513382998) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30000970997) (Tr.node (17179869184, 29483126666) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551985461) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32767272492)`. -/
def tailBranch91863 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32767272492) (Tr.node (17179869184, 30913797305) (Tr.node (17179869184,
    30120309272) (Tr.node (17179869184, 29585746517) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502622585) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779941076) (Tr.node (17179869184, 29457423904) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524680401) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30337737686) (Tr.node (17179869184, 29611829379) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29513314248) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30000954078) (Tr.node (17179869184, 29483092956) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551985088) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32762230327)`. -/
def tailBranch91877 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32762230327) (Tr.node (17179869184, 30913122080) (Tr.node (17179869184,
    30120213494) (Tr.node (17179869184, 29585646237) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502621664) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779932374) (Tr.node (17179869184, 29457419572) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524680060) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30337732518) (Tr.node (17179869184, 29611768136) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29513235663) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30000949119) (Tr.node (17179869184, 29483064234) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551983162) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32757198399)`. -/
def tailBranch91891 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32757198399) (Tr.node (17179869184, 30912447528) (Tr.node (17179869184,
    30120117763) (Tr.node (17179869184, 29585545981) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502620743) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779923675) (Tr.node (17179869184, 29457415240) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524679719) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30337727353) (Tr.node (17179869184, 29611706911) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29513157092) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30000944162) (Tr.node (17179869184, 29483035517) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551981237) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32754813550)`. -/
def tailBranch91905 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32754813550) (Tr.node (17179869184, 30912109387) (Tr.node (17179869184,
    30120066750) (Tr.node (17179869184, 29585445750) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502619823) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779921368) (Tr.node (17179869184, 29457412411) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524679713) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30337686974) (Tr.node (17179869184, 29611662153) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29513068037) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30000939207) (Tr.node (17179869184, 29483001823) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551980864) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32749808279)`. -/
def tailBranch91919 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32749808279) (Tr.node (17179869184, 30911436565) (Tr.node (17179869184,
    30119971140) (Tr.node (17179869184, 29585363232) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502619615) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779912677) (Tr.node (17179869184, 29457409583) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524679372) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30337578168) (Tr.node (17179869184, 29611600967) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29512989492) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30000939090) (Tr.node (17179869184, 29482973114) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551980490) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32744813111)`. -/
def tailBranch91933 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32744813111) (Tr.node (17179869184, 30910316054) (Tr.node (17179869184,
    30119817101) (Tr.node (17179869184, 29585263055) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502618695) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779893526) (Tr.node (17179869184, 29457405253) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524679031) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30337469435) (Tr.node (17179869184, 29611556229) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29512900470) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30000936724) (Tr.node (17179869184, 29482948989) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551978567) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32739828003)`. -/
def tailBranch91947 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32739828003) (Tr.node (17179869184, 30909196653) (Tr.node (17179869184,
    30119663138) (Tr.node (17179869184, 29585162902) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502617775) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779874381) (Tr.node (17179869184, 29457400924) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524678691) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30337360772) (Tr.node (17179869184, 29611511504) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29512811464) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30000934360) (Tr.node (17179869184, 29482924867) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551976645) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32737449453)`. -/
def tailBranch91961 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32737449453) (Tr.node (17179869184, 30908525056) (Tr.node (17179869184,
    30119437033) (Tr.node (17179869184, 29585043398) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502616856) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779865693) (Tr.node (17179869184, 29457398096) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524677140) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30337252182) (Tr.node (17179869184, 29611450379) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29512711333) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30000934243) (Tr.node (17179869184, 29482904929) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551976271) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32732490496)`. -/
def tailBranch91975 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32732490496) (Tr.node (17179869184, 30908186943) (Tr.node (17179869184,
    30119211040) (Tr.node (17179869184, 29584902846) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502616647) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779846565) (Tr.node (17179869184, 29457395269) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524673507) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30337042517) (Tr.node (17179869184, 29611405675) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29512611221) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30000931883) (Tr.node (17179869184, 29482884994) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551976244) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32724029700)`. -/
def tailBranch91989 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32724029700) (Tr.node (17179869184, 30907517058) (Tr.node (17179869184,
    30119057240) (Tr.node (17179869184, 29584783396) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502616645) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779812939) (Tr.node (17179869184, 29457392442) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524671957) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30336934013) (Tr.node (17179869184, 29611374821) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29512499336) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30000929524) (Tr.node (17179869184, 29482860885) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551975364) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32715585808)`. -/
def tailBranch92003 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32715585808) (Tr.node (17179869184, 30906847835) (Tr.node (17179869184,
    30118903515) (Tr.node (17179869184, 29584663975) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502616643) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779779324) (Tr.node (17179869184, 29457389615) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524670408) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30336825581) (Tr.node (17179869184, 29611343975) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29512387472) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30000927165) (Tr.node (17179869184, 29482836779) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551974485) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32710644406)`. -/
def tailBranch92017 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32710644406) (Tr.node (17179869184, 30906510179) (Tr.node (17179869184,
    30118808031) (Tr.node (17179869184, 29584523537) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502616342) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779727176) (Tr.node (17179869184, 29457387970) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524670067) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30336717219) (Tr.node (17179869184, 29611313137) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29512287409) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30000915537) (Tr.node (17179869184, 29482808106) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551974458) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32708264387)`. -/
def tailBranch92031 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32708264387) (Tr.node (17179869184, 30906172856) (Tr.node (17179869184,
    30118654489) (Tr.node (17179869184, 29584383133) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502616340) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779693577) (Tr.node (17179869184, 29457385144) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524668518) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30336676774) (Tr.node (17179869184, 29611268496) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29512198484) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30000903914) (Tr.node (17179869184, 29482784007) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551974431) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32703348586)`. -/
def tailBranch92045 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32703348586) (Tr.node (17179869184, 30906054084) (Tr.node (17179869184,
    30118559074) (Tr.node (17179869184, 29584263790) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502616039) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779674460) (Tr.node (17179869184, 29457380821) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524664891) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30336568609) (Tr.node (17179869184, 29611223867) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29512120038) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30000876026) (Tr.node (17179869184, 29482759912) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551974404) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32698442530)`. -/
def tailBranch92059 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32698442530) (Tr.node (17179869184, 30905935429) (Tr.node (17179869184,
    30118463705) (Tr.node (17179869184, 29584144476) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502615738) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779655349) (Tr.node (17179869184, 29457376498) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524661264) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30336460515) (Tr.node (17179869184, 29611179250) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29512041606) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30000848148) (Tr.node (17179869184, 29482735820) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551974378) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32696068409)`. -/
def tailBranch92073 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32696068409) (Tr.node (17179869184, 30905816890) (Tr.node (17179869184,
    30118310452) (Tr.node (17179869184, 29584004186) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502615438) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779646651) (Tr.node (17179869184, 29457373673) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524659716) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30336252346) (Tr.node (17179869184, 29611134646) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29511963188) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30000797040) (Tr.node (17179869184, 29482715902) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551973500) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32691187588)`. -/
def tailBranch92087 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32691187588) (Tr.node (17179869184, 30905481696) (Tr.node (17179869184,
    30118085729) (Tr.node (17179869184, 29583841234) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502615137) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779644317) (Tr.node (17179869184, 29457372028) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524656091) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30336044312) (Tr.node (17179869184, 29611073729) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29511894581) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30000769177) (Tr.node (17179869184, 29482695987) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551970578) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32686316385)`. -/
def tailBranch92101 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32686316385) (Tr.node (17179869184, 30905363231) (Tr.node (17179869184,
    30117861116) (Tr.node (17179869184, 29583653936) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502615135) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779635627) (Tr.node (17179869184, 29457369204) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524649522) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30335936321) (Tr.node (17179869184, 29610993975) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29511816193) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30000718119) (Tr.node (17179869184, 29482676074) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551969701) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32681454761)`. -/
def tailBranch92115 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32681454761) (Tr.node (17179869184, 30905244883) (Tr.node (17179869184,
    30117636612) (Tr.node (17179869184, 29583466683) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502615133) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779626940) (Tr.node (17179869184, 29457366381) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524642953) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30335828400) (Tr.node (17179869184, 29610914243) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29511737818) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30000667081) (Tr.node (17179869184, 29482656165) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551968824) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32673236257)`. -/
def tailBranch92129 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32673236257) (Tr.node (17179869184, 30905232772) (Tr.node (17179869184,
    30117327263) (Tr.node (17179869184, 29583253417) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502614832) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779618256) (Tr.node (17179869184, 29457364736) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524639330) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30335787871) (Tr.node (17179869184, 29610853367) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29511649018) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30000585930) (Tr.node (17179869184, 29482632094) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551968797) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32668387953)`. -/
def tailBranch92143 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32668387953) (Tr.node (17179869184, 30905217529) (Tr.node (17179869184,
    30116919601) (Tr.node (17179869184, 29583012459) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502613732) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779599207) (Tr.node (17179869184, 29457363953) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524637781) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30335782352) (Tr.node (17179869184, 29610792509) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29511570669) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30000534921) (Tr.node (17179869184, 29482603468) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29551968770) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch92157 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32666017655) (Tr.node (17179869184, 30335741910) (Tr.node
    (17179869184, 29610747950) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29511481902) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30000507074) (Tr.node (17179869184,
    29482574847) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551967894) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30905090426) (Tr.node (17179869184,
    29779590526) (Tr.node (17179869184, 29457363716) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524637438) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30116400198) (Tr.node (17179869184, 29502611329) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29582771559) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch92171 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32663651982) (Tr.node (17179869184, 30335701493) (Tr.node
    (17179869184, 29610703404) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29511393151) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30000479238) (Tr.node (17179869184,
    29482546229) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551967018) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30904963446) (Tr.node (17179869184,
    29779581848) (Tr.node (17179869184, 29457363479) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524637095) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30115881048) (Tr.node (17179869184, 29502608926) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29582530719) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch92185 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32661290916) (Tr.node (17179869184, 30335594194) (Tr.node
    (17179869184, 29610672607) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29511293339) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30000467585) (Tr.node (17179869184,
    29482512667) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551964105) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30904836590) (Tr.node (17179869184,
    29779579509) (Tr.node (17179869184, 29457363471) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524636752) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30115236893) (Tr.node (17179869184, 29502607826) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29582317641) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch92199 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32660515291) (Tr.node (17179869184, 30335388143) (Tr.node
    (17179869184, 29610653024) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29511193545) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30000465174) (Tr.node (17179869184,
    29482484057) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551963229) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30904709858) (Tr.node (17179869184,
    29779570839) (Tr.node (17179869184, 29457363376) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524636747) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30114593052) (Tr.node (17179869184, 29502605424) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29582076925) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch92213 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32660463599) (Tr.node (17179869184, 30335182226) (Tr.node
    (17179869184, 29610622247) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29511093768) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30000465080) (Tr.node (17179869184,
    29482450506) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551963202) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30904694465) (Tr.node (17179869184,
    29779562172) (Tr.node (17179869184, 29457362879) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524636404) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30113811014) (Tr.node (17179869184, 29502603023) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29581806901) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch92227 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32660412007) (Tr.node (17179869184, 30334976442) (Tr.node
    (17179869184, 29610591480) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29510994010) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30000464986) (Tr.node (17179869184,
    29482416960) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551963175) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30904679087) (Tr.node (17179869184,
    29779553508) (Tr.node (17179869184, 29457362382) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524636062) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30113029358) (Tr.node (17179869184, 29502600622) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29581536943) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch92241 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32660234107) (Tr.node (17179869184, 30334640521) (Tr.node
    (17179869184, 29610547016) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29510882558) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30000464892) (Tr.node (17179869184,
    29482378081) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551962300) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30904663725) (Tr.node (17179869184,
    29779551168) (Tr.node (17179869184, 29457361885) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524635719) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30112386329) (Tr.node (17179869184, 29502596421) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29581296389) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch92255 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32660183280) (Tr.node (17179869184, 30334434930) (Tr.node
    (17179869184, 29610516262) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29510758769) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30000460215) (Tr.node (17179869184,
    29482344544) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551962273) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30904537963) (Tr.node (17179869184,
    29779548829) (Tr.node (17179869184, 29457361790) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524635714) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30111868293) (Tr.node (17179869184, 29502592221) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29581026570) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch92269 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32660007112) (Tr.node (17179869184, 30334327727) (Tr.node
    (17179869184, 29610485517) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29510647355) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30000444079) (Tr.node (17179869184,
    29482315952) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551961908) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30904195896) (Tr.node (17179869184,
    29779540179) (Tr.node (17179869184, 29457361695) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524635372) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30111461651) (Tr.node (17179869184, 29502585721) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29580786126) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch92283 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32659831283) (Tr.node (17179869184, 30334220593) (Tr.node
    (17179869184, 29610454780) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29510535960) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30000427949) (Tr.node (17179869184,
    29482287365) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551961543) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30903854160) (Tr.node (17179869184,
    29779531532) (Tr.node (17179869184, 29457361600) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524635030) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30111055207) (Tr.node (17179869184, 29502579223) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29580545741) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch92297 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32659781853) (Tr.node (17179869184, 30334179952) (Tr.node
    (17179869184, 29610435216) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29510436280) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30000393514) (Tr.node (17179869184,
    29482253844) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551961178) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30903191503) (Tr.node (17179869184,
    29779512602) (Tr.node (17179869184, 29457361593) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524633488) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30110648960) (Tr.node (17179869184, 29502569927) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29580333013) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch92311 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32659732517) (Tr.node (17179869184, 30334073010) (Tr.node
    (17179869184, 29610424307) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29510324926) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30000377391) (Tr.node (17179869184,
    29482225265) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551961151) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30902103550) (Tr.node (17179869184,
    29779479423) (Tr.node (17179869184, 29457361357) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524631947) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30110242911) (Tr.node (17179869184, 29502557337) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29580146240) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch92325 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32658993817) (Tr.node (17179869184, 30334032388) (Tr.node
    (17179869184, 29610404756) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29510213593) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30000342992) (Tr.node (17179869184,
    29482201232) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551960280) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30901016647) (Tr.node (17179869184,
    29779428037) (Tr.node (17179869184, 29457361349) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524628346) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30109726360) (Tr.node (17179869184, 29502548044) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29579959512) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch92339 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32658256525) (Tr.node (17179869184, 30333991793) (Tr.node
    (17179869184, 29610385211) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29510102279) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30000308606) (Tr.node (17179869184,
    29482177202) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551959410) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30899930794) (Tr.node (17179869184,
    29779376668) (Tr.node (17179869184, 29457361341) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524624745) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30109210060) (Tr.node (17179869184, 29502538752) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29579772830) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch92353 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32657520636) (Tr.node (17179869184, 30333985973) (Tr.node
    (17179869184, 29610374307) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29509978660) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30000249144) (Tr.node (17179869184,
    29482153175) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551959382) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30899269614) (Tr.node (17179869184,
    29779343511) (Tr.node (17179869184, 29457361246) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524623204) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30108694011) (Tr.node (17179869184, 29502532257) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29579610380) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch92367 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32657470058) (Tr.node (17179869184, 30333980156) (Tr.node
    (17179869184, 29610369538) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29509867384) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30000189704) (Tr.node (17179869184,
    29482133298) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551958512) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30898186309) (Tr.node (17179869184,
    29779324588) (Tr.node (17179869184, 29457361152) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524622861) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30108054550) (Tr.node (17179869184, 29502528058) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29579470468) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch92381 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32657305508) (Tr.node (17179869184, 30333977790) (Tr.node
    (17179869184, 29610358642) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29509767797) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30000130288) (Tr.node (17179869184,
    29482117175) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551958485) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30896578306) (Tr.node (17179869184,
    29779305671) (Tr.node (17179869184, 29457360657) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524622856) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30107538944) (Tr.node (17179869184, 29502525656) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29579308103) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch92395 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32657141270) (Tr.node (17179869184, 30333975426) (Tr.node
    (17179869184, 29610347749) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29509668228) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30000070895) (Tr.node (17179869184,
    29482101055) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551958458) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30894971849) (Tr.node (17179869184,
    29779286761) (Tr.node (17179869184, 29457360161) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524622851) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30107023588) (Tr.node (17179869184, 29502523254) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29579145777) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch92409 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32656977342) (Tr.node (17179869184, 30333945411) (Tr.node
    (17179869184, 29610328244) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29509579693) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29999979706) (Tr.node (17179869184,
    29482081188) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551958431) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30893890756) (Tr.node (17179869184,
    29779253662) (Tr.node (17179869184, 29457360067) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524622509) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30106618563) (Tr.node (17179869184, 29502522150) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29578983491) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch92423 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32656928727) (Tr.node (17179869184, 30333943042) (Tr.node
    (17179869184, 29610297644) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29509491173) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29999849965) (Tr.node (17179869184,
    29482057183) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551958403) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30893230619) (Tr.node (17179869184,
    29779234760) (Tr.node (17179869184, 29457359572) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524622504) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30106103762) (Tr.node (17179869184, 29502521846) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29578821244) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch92437 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32656880203) (Tr.node (17179869184, 30333937305) (Tr.node
    (17179869184, 29610253469) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29509413032) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29999758833) (Tr.node (17179869184,
    29482033183) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551957535) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30892887627) (Tr.node (17179869184,
    29779226098) (Tr.node (17179869184, 29457359477) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524622499) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30105699079) (Tr.node (17179869184, 29502520742) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29578681481) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch92451 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32656831770) (Tr.node (17179869184, 30333931571) (Tr.node
    (17179869184, 29610209306) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29509334904) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29999667737) (Tr.node (17179869184,
    29482009185) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551956668) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30892544963) (Tr.node (17179869184,
    29779217438) (Tr.node (17179869184, 29457359382) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524622494) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30105294592) (Tr.node (17179869184, 29502519639) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29578541752) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch92465 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32656671888) (Tr.node (17179869184, 30333925841) (Tr.node
    (17179869184, 29610178725) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29509266502) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29999538179) (Tr.node (17179869184,
    29481989328) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551953787) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30891887422) (Tr.node (17179869184,
    29779215067) (Tr.node (17179869184, 29457359375) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524622153) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30104986810) (Tr.node (17179869184, 29502518536) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29578422811) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch92479 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32656624145) (Tr.node (17179869184, 30333923502) (Tr.node
    (17179869184, 29610159231) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29509207175) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29999363441) (Tr.node (17179869184,
    29481969474) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551952919) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30891545161) (Tr.node (17179869184,
    29779215048) (Tr.node (17179869184, 29457359141) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524622148) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30104679176) (Tr.node (17179869184, 29502518231) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29578283155) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch92493 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32656465780) (Tr.node (17179869184, 30333893822) (Tr.node
    (17179869184, 29610148335) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29509138799) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29999188770) (Tr.node (17179869184,
    29481945489) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551950040) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30891415846) (Tr.node (17179869184,
    29779213452) (Tr.node (17179869184, 29457358906) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524621807) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30104275374) (Tr.node (17179869184, 29502518228) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29578164266) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch92507 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32656307711) (Tr.node (17179869184, 30333864161) (Tr.node
    (17179869184, 29610137442) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29509070435) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29999014166) (Tr.node (17179869184,
    29481921507) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551947161) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30891286653) (Tr.node (17179869184,
    29779211857) (Tr.node (17179869184, 29457358672) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524621466) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30103871767) (Tr.node (17179869184, 29502518225) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29578045407) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch92521 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32655287570) (Tr.node (17179869184, 30333861811) (Tr.node
    (17179869184, 29610126552) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29509011136) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29998884760) (Tr.node (17179869184,
    29481893008) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551941102) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30890945871) (Tr.node (17179869184,
    29779204767) (Tr.node (17179869184, 29457357899) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524621124) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30103359151) (Tr.node (17179869184, 29502518028) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29577945626) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch92535 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32652662568) (Tr.node (17179869184, 30333832216) (Tr.node
    (17179869184, 29610115665) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29508942798) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29998793767) (Tr.node (17179869184,
    29481859601) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551938224) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30890605414) (Tr.node (17179869184,
    29779188274) (Tr.node (17179869184, 29457357665) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524621120) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30102955884) (Tr.node (17179869184, 29502518025) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29577845870) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch92549 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32650042432) (Tr.node (17179869184, 30333829860) (Tr.node
    (17179869184, 29610096209) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29508883519) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29998664477) (Tr.node (17179869184,
    29481831110) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551935347) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30889954046) (Tr.node (17179869184,
    29779158473) (Tr.node (17179869184, 29457357657) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524620597) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30102552811) (Tr.node (17179869184, 29502518022) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29577727107) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch92563 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32647427143) (Tr.node (17179869184, 30333827507) (Tr.node
    (17179869184, 29610076758) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29508824251) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29998535237) (Tr.node (17179869184,
    29481802622) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551932470) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30889303298) (Tr.node (17179869184,
    29779128683) (Tr.node (17179869184, 29457357649) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524620075) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30102149931) (Tr.node (17179869184, 29502518020) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29577608372) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch92577 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32646407725) (Tr.node (17179869184, 30333821925) (Tr.node
    (17179869184, 29610065876) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29508764993) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29998361064) (Tr.node (17179869184,
    29481769232) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551931602) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30888653167) (Tr.node (17179869184,
    29779081702) (Tr.node (17179869184, 29457357555) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524620070) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30101638470) (Tr.node (17179869184, 29502517716) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29577489666) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch92591 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32643805683) (Tr.node (17179869184, 30333816347) (Tr.node
    (17179869184, 29610061089) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29508714142) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29998135310) (Tr.node (17179869184,
    29481740753) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551931574) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30887594671) (Tr.node (17179869184,
    29779013649) (Tr.node (17179869184, 29457357547) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524620065) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30101005609) (Tr.node (17179869184, 29502517412) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29577389994) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch92605 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32638902624) (Tr.node (17179869184, 30333814013) (Tr.node
    (17179869184, 29610059927) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29508654906) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29997961254) (Tr.node (17179869184,
    29481712277) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551931219) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30886945432) (Tr.node (17179869184,
    29778920646) (Tr.node (17179869184, 29457357454) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524619543) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30100373053) (Tr.node (17179869184, 29502517109) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29577271350) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch92619 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32634008570) (Tr.node (17179869184, 30333811680) (Tr.node
    (17179869184, 29610058766) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29508595681) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29997787264) (Tr.node (17179869184,
    29481683806) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551930864) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30886296807) (Tr.node (17179869184,
    29778827673) (Tr.node (17179869184, 29457357360) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524619022) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30099740801) (Tr.node (17179869184, 29502516805) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29577152735) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch92633 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32626114751) (Tr.node (17179869184, 30333806136) (Tr.node
    (17179869184, 29610058765) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29508544855) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29997658193) (Tr.node (17179869184,
    29481650438) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551930836) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30885956881) (Tr.node (17179869184,
    29778734730) (Tr.node (17179869184, 29457356868) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524617133) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30099230157) (Tr.node (17179869184, 29502515707) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29577013519) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch92647 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32614522438) (Tr.node (17179869184, 30333803814) (Tr.node
    (17179869184, 29610058764) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29508485652) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29997484356) (Tr.node (17179869184,
    29481621975) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551930482) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30885617277) (Tr.node (17179869184,
    29778613007) (Tr.node (17179869184, 29457356774) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524613027) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30098828046) (Tr.node (17179869184, 29502515404) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29576894957) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch92661 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32606651331) (Tr.node (17179869184, 30333774683) (Tr.node
    (17179869184, 29610057466) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29508417439) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29997355368) (Tr.node (17179869184,
    29481588618) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551928639) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30885486848) (Tr.node (17179869184,
    29778458652) (Tr.node (17179869184, 29457356680) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524611139) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30098521432) (Tr.node (17179869184, 29502515401) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29576776424) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch92675 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32598794574) (Tr.node (17179869184, 30333745571) (Tr.node
    (17179869184, 29610056167) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29508349237) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29997226430) (Tr.node (17179869184,
    29481555267) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551926796) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30885356543) (Tr.node (17179869184,
    29778304346) (Tr.node (17179869184, 29457356586) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524609250) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30098214965) (Tr.node (17179869184, 29502515398) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29576657919) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch92689 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32590952115) (Tr.node (17179869184, 30333716477) (Tr.node
    (17179869184, 29610051120) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29508290063) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29997097542) (Tr.node (17179869184,
    29481516637) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551926442) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30885018383) (Tr.node (17179869184,
    29778182721) (Tr.node (17179869184, 29457356578) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524607363) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30097990919) (Tr.node (17179869184, 29502515202) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29576518853) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch92703 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32583123902) (Tr.node (17179869184, 30333714139) (Tr.node
    (17179869184, 29610049822) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29508230899) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29997006741) (Tr.node (17179869184,
    29481483295) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551924600) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30884680542) (Tr.node (17179869184,
    29778089876) (Tr.node (17179869184, 29457356346) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524606841) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30097836351) (Tr.node (17179869184, 29502515199) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29576400401) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch92717 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32571665895) (Tr.node (17179869184, 30333711802) (Tr.node
    (17179869184, 29610044779) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29508162737) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29996877967) (Tr.node (17179869184,
    29481444678) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551924246) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30884038858) (Tr.node (17179869184,
    29778021916) (Tr.node (17179869184, 29457355577) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524604954) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30097738353) (Tr.node (17179869184, 29502515197) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29576300901) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch92731 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32560228626) (Tr.node (17179869184, 30333709466) (Tr.node
    (17179869184, 29610039738) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29508094587) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29996749244) (Tr.node (17179869184,
    29481406067) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551923891) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30883397777) (Tr.node (17179869184,
    29777953977) (Tr.node (17179869184, 29457354809) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524603068) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30097640403) (Tr.node (17179869184, 29502515194) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29576201425) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch92745 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32544505313) (Tr.node (17179869184, 30333704065) (Tr.node
    (17179869184, 29610034698) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29508035451) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29996620569) (Tr.node (17179869184,
    29481372738) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551922052) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30882357859) (Tr.node (17179869184,
    29777861239) (Tr.node (17179869184, 29457354040) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524602545) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30097586114) (Tr.node (17179869184, 29502514998) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29576083069) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch92759 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32523834505) (Tr.node (17179869184, 30333701740) (Tr.node
    (17179869184, 29610029660) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29507967327) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29996447414) (Tr.node (17179869184,
    29481334139) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551920213) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30880824122) (Tr.node (17179869184,
    29777768530) (Tr.node (17179869184, 29457353807) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524600660) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30097488281) (Tr.node (17179869184, 29502514995) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29575983637) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch92773 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32508159466) (Tr.node (17179869184, 30333672914) (Tr.node
    (17179869184, 29610024622) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29507899214) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29996223229) (Tr.node (17179869184,
    29481300819) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551915733) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30879785734) (Tr.node (17179869184,
    29777700642) (Tr.node (17179869184, 29457353039) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524600138) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30097434027) (Tr.node (17179869184, 29502514800) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29575865342) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch92787 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32492512595) (Tr.node (17179869184, 30333644106) (Tr.node
    (17179869184, 29610019587) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29507831114) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29995999129) (Tr.node (17179869184,
    29481267504) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551911254) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30878748318) (Tr.node (17179869184,
    29777632776) (Tr.node (17179869184, 29457352271) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524599616) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30097379798) (Tr.node (17179869184, 29502514605) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29575747076) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch92801 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32481142545) (Tr.node (17179869184, 30333559414) (Tr.node
    (17179869184, 29610018287) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29507753399) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29995717511) (Tr.node (17179869184,
    29481228924) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551906776) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30877219895) (Tr.node (17179869184,
    29777540174) (Tr.node (17179869184, 29457350658) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524599611) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30097356344) (Tr.node (17179869184, 29502513727) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29575647707) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch92815 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32469792853) (Tr.node (17179869184, 30333389540) (Tr.node
    (17179869184, 29610016987) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29507685321) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29995371862) (Tr.node (17179869184,
    29481184695) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551898506) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30875106814) (Tr.node (17179869184,
    29777419018) (Tr.node (17179869184, 29457349890) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524599605) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30097350942) (Tr.node (17179869184, 29502513532) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29575529503) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch92829 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32454246221) (Tr.node (17179869184, 30333105298) (Tr.node
    (17179869184, 29610011958) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29507617255) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29995090436) (Tr.node (17179869184,
    29481134432) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551890238) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30872995704) (Tr.node (17179869184,
    29777326466) (Tr.node (17179869184, 29457349658) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524599084) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30097327522) (Tr.node (17179869184, 29502512654) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29575430178) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch92843 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32438727327) (Tr.node (17179869184, 30332821236) (Tr.node
    (17179869184, 29610006931) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29507549201) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29994809118) (Tr.node (17179869184,
    29481084176) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551881971) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30870886563) (Tr.node (17179869184,
    29777233944) (Tr.node (17179869184, 29457349425) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524598563) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30097304114) (Tr.node (17179869184, 29502511776) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29575330876) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch92857 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32427424472) (Tr.node (17179869184, 30332651557) (Tr.node
    (17179869184, 29609995751) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29507490136) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29994585344) (Tr.node (17179869184,
    29481033928) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551868766) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30869362333) (Tr.node (17179869184,
    29777166150) (Tr.node (17179869184, 29457349417) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524598557) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30097280716) (Tr.node (17179869184, 29502509726) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29575248797) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch92871 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32411968779) (Tr.node (17179869184, 30332367934) (Tr.node
    (17179869184, 29609975999) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29507439422) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29994361656) (Tr.node (17179869184,
    29480977267) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551849472) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30867257704) (Tr.node (17179869184,
    29777119236) (Tr.node (17179869184, 29457349409) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524598225) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30097226749) (Tr.node (17179869184, 29502508849) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29575149548) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch92885 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32400699222) (Tr.node (17179869184, 30332084490) (Tr.node
    (17179869184, 29609964823) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29507396419) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29994080708) (Tr.node (17179869184,
    29480927033) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551836271) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30865155031) (Tr.node (17179869184,
    29777072336) (Tr.node (17179869184, 29457349176) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524598220) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30097203362) (Tr.node (17179869184, 29502506800) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29575031510) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch92899 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32389449628) (Tr.node (17179869184, 30331801223) (Tr.node
    (17179869184, 29609953651) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29507353424) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29993799867) (Tr.node (17179869184,
    29480876806) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551823073) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30863054312) (Tr.node (17179869184,
    29777025451) (Tr.node (17179869184, 29457348944) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524598215) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30097179986) (Tr.node (17179869184, 29502504751) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29574913500) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch92913 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32374091743) (Tr.node (17179869184, 30331631785) (Tr.node
    (17179869184, 29609933920) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29507317500) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29993576394) (Tr.node (17179869184,
    29480820172) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551814811) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30861534255) (Tr.node (17179869184,
    29776978582) (Tr.node (17179869184, 29457348177) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524597883) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30097126131) (Tr.node (17179869184, 29502503873) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29574795519) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch92927 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32354005313) (Tr.node (17179869184, 30331546997) (Tr.node
    (17179869184, 29609903220) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29507274521) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29993295792) (Tr.node (17179869184,
    29480769960) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551806551) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30860015607) (Tr.node (17179869184,
    29776948718) (Tr.node (17179869184, 29457346568) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524597878) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30097029304) (Tr.node (17179869184, 29502503678) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29574677566) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch92941 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32333954277) (Tr.node (17179869184, 30331517794) (Tr.node
    (17179869184, 29609883498) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29507231550) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29992951614) (Tr.node (17179869184,
    29480725781) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551793363) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30858982221) (Tr.node (17179869184,
    29776901885) (Tr.node (17179869184, 29457345802) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524597873) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30096877051) (Tr.node (17179869184, 29502503675) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29574578419) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch92955 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32313938511) (Tr.node (17179869184, 30331488609) (Tr.node
    (17179869184, 29609863781) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29507188586) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29992607568) (Tr.node (17179869184,
    29480681609) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551780179) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30857949792) (Tr.node (17179869184,
    29776855066) (Tr.node (17179869184, 29457345036) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524597868) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30096724870) (Tr.node (17179869184, 29502503672) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29574479297) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch92969 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32298665227) (Tr.node (17179869184, 30331459443) (Tr.node
    (17179869184, 29609852613) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29507152684) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29992327241) (Tr.node (17179869184,
    29480637443) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551760926) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30857308183) (Tr.node (17179869184,
    29776825222) (Tr.node (17179869184, 29457344270) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524597537) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30096504910) (Tr.node (17179869184, 29502503670) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29574361438) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch92983 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32278728426) (Tr.node (17179869184, 30331456856) (Tr.node
    (17179869184, 29609832910) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29507123207) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29991983484) (Tr.node (17179869184,
    29480593284) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551747746) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30856964410) (Tr.node (17179869184,
    29776808539) (Tr.node (17179869184, 29457344037) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524597532) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30096285055) (Tr.node (17179869184, 29502503371) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29574223234) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch92997 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32263500940) (Tr.node (17179869184, 30331427752) (Tr.node
    (17179869184, 29609802269) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29507099521) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29991639857) (Tr.node (17179869184,
    29480543113) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551739489) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30856620954) (Tr.node (17179869184,
    29776778718) (Tr.node (17179869184, 29457343805) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524597014) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30096065304) (Tr.node (17179869184, 29502502290) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29574063076) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93011 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32248300052) (Tr.node (17179869184, 30331398666) (Tr.node
    (17179869184, 29609771636) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29507075839) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29991296362) (Tr.node (17179869184,
    29480492949) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551731235) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30856277815) (Tr.node (17179869184,
    29776748907) (Tr.node (17179869184, 29457343572) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524596496) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30095845657) (Tr.node (17179869184, 29502501209) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29573902956) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93025 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32228484883) (Tr.node (17179869184, 30331314555) (Tr.node
    (17179869184, 29609741012) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29507057312) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29991016394) (Tr.node (17179869184,
    29480448808) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551718066) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30855639516) (Tr.node (17179869184,
    29776702194) (Tr.node (17179869184, 29457342807) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524594629) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30095693720) (Tr.node (17179869184, 29502498859) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29573719288) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93039 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32213329380) (Tr.node (17179869184, 30331146993) (Tr.node
    (17179869184, 29609721322) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29507033640) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29990673186) (Tr.node (17179869184,
    29480410303) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551698842) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30854615982) (Tr.node (17179869184,
    29776634811) (Tr.node (17179869184, 29457342574) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524594111) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30095597004) (Tr.node (17179869184, 29502494752) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29573535663) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93053 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32198200211) (Tr.node (17179869184, 30330867663) (Tr.node
    (17179869184, 29609710157) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29507015118) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29990260361) (Tr.node (17179869184,
    29480366175) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551679622) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30853117635) (Tr.node (17179869184,
    29776543002) (Tr.node (17179869184, 29457342566) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524594106) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30095543057) (Tr.node (17179869184, 29502492402) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29573326901) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93067 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32183097286) (Tr.node (17179869184, 30330588507) (Tr.node
    (17179869184, 29609698995) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29506996600) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29989847692) (Tr.node (17179869184,
    29480322055) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551660407) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30851620665) (Tr.node (17179869184,
    29776451222) (Tr.node (17179869184, 29457342558) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524594101) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30095489135) (Tr.node (17179869184, 29502490052) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29573118188) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93081 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32171990666) (Tr.node (17179869184, 30330169553) (Tr.node
    (17179869184, 29609693951) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29506978084) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29989435181) (Tr.node (17179869184,
    29480271933) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551634004) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30850125069) (Tr.node (17179869184,
    29776383890) (Tr.node (17179869184, 29457342467) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524593584) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30095465537) (Tr.node (17179869184, 29502488971) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29572882751) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93095 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32160903245) (Tr.node (17179869184, 30329750861) (Tr.node
    (17179869184, 29609688908) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29506954431) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29989092420) (Tr.node (17179869184,
    29480227825) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551614795) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30848067728) (Tr.node (17179869184,
    29776337214) (Tr.node (17179869184, 29457341985) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524593578) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30095459898) (Tr.node (17179869184, 29502487890) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29572674132) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93109 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32145893210) (Tr.node (17179869184, 30329472071) (Tr.node
    (17179869184, 29609687581) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29506925014) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29988680251) (Tr.node (17179869184,
    29480183723) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551595591) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30845360541) (Tr.node (17179869184,
    29776269932) (Tr.node (17179869184, 29457340805) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524593250) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30095454261) (Tr.node (17179869184, 29502485542) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29572490699) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93123 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32130909033) (Tr.node (17179869184, 30329193454) (Tr.node
    (17179869184, 29609686255) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29506895602) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29988268238) (Tr.node (17179869184,
    29480139628) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551576390) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30842655831) (Tr.node (17179869184,
    29776202671) (Tr.node (17179869184, 29457339625) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524592922) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30095448627) (Tr.node (17179869184, 29502483194) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29572307310) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93137 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32111441859) (Tr.node (17179869184, 30328775736) (Tr.node
    (17179869184, 29609686251) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29506871959) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29987780541) (Tr.node (17179869184,
    29480095539) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551563234) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30839215049) (Tr.node (17179869184,
    29776135432) (Tr.node (17179869184, 29457339143) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524592917) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30095425107) (Tr.node (17179869184, 29502479094) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29572123965) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93151 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32096501904) (Tr.node (17179869184, 30328191071) (Tr.node
    (17179869184, 29609686248) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29506842559) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29987368815) (Tr.node (17179869184,
    29480057073) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551554981) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30836514648) (Tr.node (17179869184,
    29776043877) (Tr.node (17179869184, 29457337963) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524592589) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30095419473) (Tr.node (17179869184, 29502472759) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29571964153) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93165 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32077109655) (Tr.node (17179869184, 30327411721) (Tr.node
    (17179869184, 29609684924) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29506806775) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29986881518) (Tr.node (17179869184,
    29480018613) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551541832) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30833080861) (Tr.node (17179869184,
    29775924281) (Tr.node (17179869184, 29457337481) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524591107) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30095395987) (Tr.node (17179869184, 29502463703) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29571804380) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93179 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32057750584) (Tr.node (17179869184, 30326632854) (Tr.node
    (17179869184, 29609683600) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29506770998) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29986394407) (Tr.node (17179869184,
    29479980159) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551528686) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30829650206) (Tr.node (17179869184,
    29775804723) (Tr.node (17179869184, 29457336999) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524589625) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30095372513) (Tr.node (17179869184, 29502454648) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29571644644) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93193 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32038424577) (Tr.node (17179869184, 30325631950) (Tr.node
    (17179869184, 29609678578) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29506741610) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29985983094) (Tr.node (17179869184,
    29479946940) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551520437) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30825401281) (Tr.node (17179869184,
    29775713239) (Tr.node (17179869184, 29457335821) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524588144) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30095366875) (Tr.node (17179869184, 29502442392) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29571506796) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93207 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32014119823) (Tr.node (17179869184, 30324853922) (Tr.node
    (17179869184, 29609667480) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29506712228) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29985641123) (Tr.node (17179869184,
    29479908498) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551515947) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30821156224) (Tr.node (17179869184,
    29775621784) (Tr.node (17179869184, 29457333639) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524586662) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30095343434) (Tr.node (17179869184, 29502433340) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29571389212) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93221 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31994851574) (Tr.node (17179869184, 30324076376) (Tr.node
    (17179869184, 29609647937) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29506676472) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29985362051) (Tr.node (17179869184,
    29479875287) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551507703) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30817733517) (Tr.node (17179869184,
    29775502358) (Tr.node (17179869184, 29457332460) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524583198) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30095290047) (Tr.node (17179869184, 29502424289) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29571290275) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93235 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31975616067) (Tr.node (17179869184, 30323299312) (Tr.node
    (17179869184, 29609628399) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29506640722) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29985083085) (Tr.node (17179869184,
    29479842082) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551499460) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30814313920) (Tr.node (17179869184,
    29775382971) (Tr.node (17179869184, 29457331282) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524579734) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30095236686) (Tr.node (17179869184, 29502415240) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29571191362) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93236 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89651 tailBranch93235

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93249 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31951452875) (Tr.node (17179869184, 30322301328) (Tr.node
    (17179869184, 29609617306) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29506611353) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29984804225) (Tr.node (17179869184,
    29479803659) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551494972) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30811625680) (Tr.node (17179869184,
    29775231929) (Tr.node (17179869184, 29457330104) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524578253) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30095183350) (Tr.node (17179869184, 29502402993) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29571073872) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93250 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89665 tailBranch93249

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93263 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31932274605) (Tr.node (17179869184, 30321055145) (Tr.node
    (17179869184, 29609612282) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29506587736) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29984462847) (Tr.node (17179869184,
    29479770462) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551493106) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30808212986) (Tr.node (17179869184,
    29775080935) (Tr.node (17179869184, 29457327924) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524577924) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30095088046) (Tr.node (17179869184, 29502393946) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29570975002) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93264 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89679 tailBranch93263

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93277 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31908201944) (Tr.node (17179869184, 30319533588) (Tr.node
    (17179869184, 29609607260) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29506569244) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29984184176) (Tr.node (17179869184,
    29479732051) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551492729) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30803991057) (Tr.node (17179869184,
    29774894614) (Tr.node (17179869184, 29457326746) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524576444) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30094938737) (Tr.node (17179869184, 29502384901) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29570876155) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93278 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89693 tailBranch93277

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93291 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31884169911) (Tr.node (17179869184, 30318012972) (Tr.node
    (17179869184, 29609602239) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29506550755) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29983905610) (Tr.node (17179869184,
    29479693646) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551492351) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30799772950) (Tr.node (17179869184,
    29774708353) (Tr.node (17179869184, 29457325568) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524574964) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30094789498) (Tr.node (17179869184, 29502375857) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29570777332) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93292 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89707 tailBranch93291

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93305 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31865072966) (Tr.node (17179869184, 30316493296) (Tr.node
    (17179869184, 29609600909) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29506527152) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29983564670) (Tr.node (17179869184,
    29479649649) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551491974) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30794662946) (Tr.node (17179869184,
    29774483107) (Tr.node (17179869184, 29457323389) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524571506) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30094694284) (Tr.node (17179869184, 29502366815) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29570659969) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93306 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89721 tailBranch93305

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93319 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31846008144) (Tr.node (17179869184, 30315249707) (Tr.node
    (17179869184, 29609600905) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29506497815) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29983155113) (Tr.node (17179869184,
    29479599682) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551491956) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30788577417) (Tr.node (17179869184,
    29774296952) (Tr.node (17179869184, 29457321211) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524568049) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30094545213) (Tr.node (17179869184, 29502354580) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29570561189) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93320 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89735 tailBranch93319

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93333 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31831283967) (Tr.node (17179869184, 30313732086) (Tr.node
    (17179869184, 29609599864) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29506468484) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29982670712) (Tr.node (17179869184,
    29479555697) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551491579) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30782497383) (Tr.node (17179869184,
    29774071862) (Tr.node (17179869184, 29457317726) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524564592) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30094450065) (Tr.node (17179869184, 29502345540) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29570443886) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93334 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89749 tailBranch93333

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93347 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31816584474) (Tr.node (17179869184, 30312215402) (Tr.node
    (17179869184, 29609598823) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29506439157) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29982186494) (Tr.node (17179869184,
    29479511718) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551491202) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30776422834) (Tr.node (17179869184,
    29773846843) (Tr.node (17179869184, 29457314242) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524561136) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30094354962) (Tr.node (17179869184, 29502336501) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29570326612) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93348 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89763 tailBranch93347

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93361 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31797630679) (Tr.node (17179869184, 30310398190) (Tr.node
    (17179869184, 29609594390) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29506415568) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29981702458) (Tr.node (17179869184,
    29479467746) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551490826) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30769293482) (Tr.node (17179869184,
    29773660841) (Tr.node (17179869184, 29457312065) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524559656) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30094259904) (Tr.node (17179869184, 29502324273) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29570227894) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93362 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89777 tailBranch93361

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93375 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31782973620) (Tr.node (17179869184, 30308883198) (Tr.node
    (17179869184, 29609593350) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29506397092) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29981218606) (Tr.node (17179869184,
    29479429370) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551490807) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30763228957) (Tr.node (17179869184,
    29773435978) (Tr.node (17179869184, 29457309887) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524559327) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30094206608) (Tr.node (17179869184, 29502315237) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29570146129) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93376 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89791 tailBranch93375

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93389 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31772050188) (Tr.node (17179869184, 30307642637) (Tr.node
    (17179869184, 29609593345) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29506383102) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29980809714) (Tr.node (17179869184,
    29479396208) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551490431) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30758141499) (Tr.node (17179869184,
    29773211185) (Tr.node (17179869184, 29457306405) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524557848) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30094183053) (Tr.node (17179869184, 29502303014) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29570079712) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93390 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89805 tailBranch93389

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93403 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31761144947) (Tr.node (17179869184, 30306402839) (Tr.node
    (17179869184, 29609593341) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29506369115) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29980400977) (Tr.node (17179869184,
    29479363050) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551490055) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30753058615) (Tr.node (17179869184,
    29772986464) (Tr.node (17179869184, 29457302923) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524556369) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30094159509) (Tr.node (17179869184, 29502290792) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29570013312) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93404 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89819 tailBranch93403

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93417 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31753405657) (Tr.node (17179869184, 30305163805) (Tr.node
    (17179869184, 29609592022) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29506350650) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29979917731) (Tr.node (17179869184,
    29479324693) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551488198) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30747012248) (Tr.node (17179869184,
    29772719280) (Tr.node (17179869184, 29457300746) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524556040) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30094153705) (Tr.node (17179869184, 29502281759) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29569946927) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93418 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89833 tailBranch93417

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93431 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31748282981) (Tr.node (17179869184, 30303653067) (Tr.node
    (17179869184, 29609587043) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29506327087) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29979434668) (Tr.node (17179869184,
    29479291545) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551486342) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30741937654) (Tr.node (17179869184,
    29772405991) (Tr.node (17179869184, 29457299569) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524556035) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30094130194) (Tr.node (17179869184, 29502269542) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29569894279) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93432 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89847 tailBranch93431

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93445 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31743168793) (Tr.node (17179869184, 30301844097) (Tr.node
    (17179869184, 29609582064) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29506297809) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29978870988) (Tr.node (17179869184,
    29479253200) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551485966) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30737748243) (Tr.node (17179869184,
    29772138961) (Tr.node (17179869184, 29457299086) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524556030) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30094124390) (Tr.node (17179869184, 29502253661) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29569853770) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93446 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89861 tailBranch93445

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93459 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31738063066) (Tr.node (17179869184, 30300036239) (Tr.node
    (17179869184, 29609577087) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29506268536) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29978307520) (Tr.node (17179869184,
    29479214860) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551485590) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30733562585) (Tr.node (17179869184,
    29771872016) (Tr.node (17179869184, 29457298602) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524556026) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30094118589) (Tr.node (17179869184, 29502237783) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29569813272) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93460 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89875 tailBranch93459

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93473 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31732965770) (Tr.node (17179869184, 30298229489) (Tr.node
    (17179869184, 29609566114) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29506239268) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29977657351) (Tr.node (17179869184,
    29479181725) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551485571) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30728503263) (Tr.node (17179869184,
    29771647586) (Tr.node (17179869184, 29457297425) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524555697) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30094118588) (Tr.node (17179869184, 29502221907) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29569783315) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93474 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89889 tailBranch93473

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93487 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31729921989) (Tr.node (17179869184, 30296098890) (Tr.node
    (17179869184, 29609546809) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29506215720) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29976914352) (Tr.node (17179869184,
    29479148595) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551484791) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30722489317) (Tr.node (17179869184,
    29771380824) (Tr.node (17179869184, 29457295251) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524554223) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30094118587) (Tr.node (17179869184, 29502209696) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29569742838) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93488 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89903 tailBranch93487

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93501 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31728401067) (Tr.node (17179869184, 30294294165) (Tr.node
    (17179869184, 29609535840) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29506197267) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29976171634) (Tr.node (17179869184,
    29479120287) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551484773) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30717438214) (Tr.node (17179869184,
    29771156522) (Tr.node (17179869184, 29457293077) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524553894) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30094112542) (Tr.node (17179869184, 29502200668) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29569690268) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93502 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89917 tailBranch93501

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93515 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31726882645) (Tr.node (17179869184, 30292490545) (Tr.node
    (17179869184, 29609524873) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29506178818) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29975429194) (Tr.node (17179869184,
    29479091983) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551484754) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30712391619) (Tr.node (17179869184,
    29770932291) (Tr.node (17179869184, 29457290903) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524553565) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30094106500) (Tr.node (17179869184, 29502191642) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29569637710) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93516 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89931 tailBranch93515

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93529 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31726358774) (Tr.node (17179869184, 30290985061) (Tr.node
    (17179869184, 29609513910) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29506155283) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29974779903) (Tr.node (17179869184,
    29479068120) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551483975) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30708220907) (Tr.node (17179869184,
    29770746796) (Tr.node (17179869184, 29457287428) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524553560) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30094106499) (Tr.node (17179869184, 29502182617) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29569597257) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93530 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89945 tailBranch93529

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93543 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31726311684) (Tr.node (17179869184, 30289183838) (Tr.node
    (17179869184, 29609494634) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29506126047) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29974217455) (Tr.node (17179869184,
    29479039825) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551483957) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30704841319) (Tr.node (17179869184,
    29770596344) (Tr.node (17179869184, 29457282351) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524553232) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30094100468) (Tr.node (17179869184, 29502176294) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29569556813) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93544 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89959 tailBranch93543

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93557 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31725790721) (Tr.node (17179869184, 30287060783) (Tr.node
    (17179869184, 29609483675) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29506090494) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29973735560) (Tr.node (17179869184,
    29479006723) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551483938) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30700678768) (Tr.node (17179869184,
    29770477252) (Tr.node (17179869184, 29457277274) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524551760) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30094100467) (Tr.node (17179869184, 29502172192) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29569526883) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93558 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89973 tailBranch93557

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93571 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31725270609) (Tr.node (17179869184, 30284939026) (Tr.node
    (17179869184, 29609472718) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29506054947) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29973253847) (Tr.node (17179869184,
    29478973626) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551483920) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30696519919) (Tr.node (17179869184,
    29770358198) (Tr.node (17179869184, 29457272197) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524550289) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30094100466) (Tr.node (17179869184, 29502168090) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29569496960) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93572 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89987 tailBranch93571

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93585 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31725223034) (Tr.node (17179869184, 30282469874) (Tr.node
    (17179869184, 29609453463) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29506019407) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29972692096) (Tr.node (17179869184,
    29478945343) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551483142) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30692364764) (Tr.node (17179869184,
    29770207909) (Tr.node (17179869184, 29457265216) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524546858) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30094094749) (Tr.node (17179869184, 29502165730) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29569475963) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93586 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch90001 tailBranch93585

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93599 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31724705792) (Tr.node (17179869184, 30280002230) (Tr.node
    (17179869184, 29609423592) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505990188) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29972130556) (Tr.node (17179869184,
    29478912256) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551480491) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30688995197) (Tr.node (17179869184,
    29770057668) (Tr.node (17179869184, 29457260141) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524545386) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30094089034) (Tr.node (17179869184, 29502163370) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29569462311) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93600 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch90015 tailBranch93599

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93613 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31724658016) (Tr.node (17179869184, 30277883946) (Tr.node
    (17179869184, 29609404344) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505966670) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29971649327) (Tr.node (17179869184,
    29478879175) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551474854) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30685628619) (Tr.node (17179869184,
    29769907474) (Tr.node (17179869184, 29457253162) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524541957) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30094083322) (Tr.node (17179869184, 29502159271) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29569441326) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93614 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch90029 tailBranch93613

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93627 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31724610319) (Tr.node (17179869184, 30275766953) (Tr.node
    (17179869184, 29609385102) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505943157) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29971168279) (Tr.node (17179869184,
    29478846098) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551469218) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30682265024) (Tr.node (17179869184,
    29769757328) (Tr.node (17179869184, 29457246185) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524538528) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30094077612) (Tr.node (17179869184, 29502155173) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29569420345) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93628 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch90043 tailBranch93627

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93641 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31724532263) (Tr.node (17179869184, 30273971907) (Tr.node
    (17179869184, 29609355261) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505924723) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29970761240) (Tr.node (17179869184,
    29478807846) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551459488) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30678126765) (Tr.node (17179869184,
    29769607228) (Tr.node (17179869184, 29457237002) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524535100) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30094077612) (Tr.node (17179869184, 29502152814) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29569390470) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93642 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch90057 tailBranch93641

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93655 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31723930770) (Tr.node (17179869184, 30272471924) (Tr.node
    (17179869184, 29609325429) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505910750) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29970421984) (Tr.node (17179869184,
    29478769601) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551444555) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30673135217) (Tr.node (17179869184,
    29769488353) (Tr.node (17179869184, 29457225312) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524528901) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30094071663) (Tr.node (17179869184, 29502150456) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29569350135) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93656 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch90071 tailBranch93655

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93669 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31722317537) (Tr.node (17179869184, 30271240218) (Tr.node
    (17179869184, 29609282696) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505892324) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29970144297) (Tr.node (17179869184,
    29478725807) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551434828) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30667212179) (Tr.node (17179869184,
    29769369514) (Tr.node (17179869184, 29457213624) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524525473) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30094071663) (Tr.node (17179869184, 29502146360) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29569309811) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93670 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch90085 tailBranch93669

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93683 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31720706904) (Tr.node (17179869184, 30270009261) (Tr.node
    (17179869184, 29609239975) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505873901) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29969866714) (Tr.node (17179869184,
    29478682021) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551425103) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30661294371) (Tr.node (17179869184,
    29769250713) (Tr.node (17179869184, 29457201937) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524522047) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30094071662) (Tr.node (17179869184, 29502142265) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29569269495) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93684 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch90099 tailBranch93683

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93697 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31719098863) (Tr.node (17179869184, 30268512353) (Tr.node
    (17179869184, 29609210160) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505859934) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29969527887) (Tr.node (17179869184,
    29478643790) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551410182) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30656314456) (Tr.node (17179869184,
    29769159449) (Tr.node (17179869184, 29457187444) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524518621) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30094065992) (Tr.node (17179869184, 29502138170) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29569229190) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93698 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch90113 tailBranch93697

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93711 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31718497546) (Tr.node (17179869184, 30267282737) (Tr.node
    (17179869184, 29609190931) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505845969) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29969121769) (Tr.node (17179869184,
    29478600017) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551400460) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30651338930) (Tr.node (17179869184,
    29769092083) (Tr.node (17179869184, 29457175761) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524517150) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30094065992) (Tr.node (17179869184, 29502131865) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29569176883) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93712 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch90127 tailBranch93711

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93725 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31718416670) (Tr.node (17179869184, 30266053867) (Tr.node
    (17179869184, 29609179972) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505835842) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29968783172) (Tr.node (17179869184,
    29478561797) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551390741) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30647217520) (Tr.node (17179869184,
    29769000884) (Tr.node (17179869184, 29457161272) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524516819) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30094060333) (Tr.node (17179869184, 29502125560) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29569136594) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93726 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch90141 tailBranch93725

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93739 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31718335924) (Tr.node (17179869184, 30264825743) (Tr.node
    (17179869184, 29609169017) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505825717) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29968444701) (Tr.node (17179869184,
    29478523583) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551381023) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30643099737) (Tr.node (17179869184,
    29768909714) (Tr.node (17179869184, 29457146786) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524516488) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30094054676) (Tr.node (17179869184, 29502119256) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29569096315) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93740 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch90155 tailBranch93739

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93753 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31718255307) (Tr.node (17179869184, 30263837800) (Tr.node
    (17179869184, 29609149809) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505818813) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29968106357) (Tr.node (17179869184,
    29478490542) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551375391) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30639753085) (Tr.node (17179869184,
    29768818573) (Tr.node (17179869184, 29457132301) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524516484) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30094054676) (Tr.node (17179869184, 29502110269) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29569044052) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93754 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch90169 tailBranch93753

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93767 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31718214012) (Tr.node (17179869184, 30262850455) (Tr.node
    (17179869184, 29609130606) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505811909) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29967829266) (Tr.node (17179869184,
    29478452340) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551372736) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30637096546) (Tr.node (17179869184,
    29768727460) (Tr.node (17179869184, 29457120623) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524516154) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30094048803) (Tr.node (17179869184, 29502103967) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29568978253) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93768 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch90183 tailBranch93767

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93781 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31718134091) (Tr.node (17179869184, 30262076688) (Tr.node
    (17179869184, 29609111409) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505801791) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29967552279) (Tr.node (17179869184,
    29478408604) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551371951) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30635049519) (Tr.node (17179869184,
    29768660172) (Tr.node (17179869184, 29457111448) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524516150) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30094025564) (Tr.node (17179869184, 29502099875) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29568897369) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93782 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch90197 tailBranch93781

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93795 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31718054298) (Tr.node (17179869184, 30261303390) (Tr.node
    (17179869184, 29609092216) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505791674) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29967275395) (Tr.node (17179869184,
    29478364874) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551371166) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30633004288) (Tr.node (17179869184,
    29768592904) (Tr.node (17179869184, 29457102275) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524516146) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30094002335) (Tr.node (17179869184, 29502095783) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29568816505) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93796 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch90211 tailBranch93795

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93809 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31718013822) (Tr.node (17179869184, 30260318109) (Tr.node
    (17179869184, 29609062494) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505784773) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29967053534) (Tr.node (17179869184,
    29478326687) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551370381) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30631487499) (Tr.node (17179869184,
    29768501893) (Tr.node (17179869184, 29457095302) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524515658) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30093996460) (Tr.node (17179869184, 29502093425) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29568750747) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93810 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch90225 tailBranch93809

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93823 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31717973411) (Tr.node (17179869184, 30259545625) (Tr.node
    (17179869184, 29609019957) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505777873) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29966880573) (Tr.node (17179869184,
    29478282971) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551370360) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30630419601) (Tr.node (17179869184,
    29768383575) (Tr.node (17179869184, 29457086132) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524515170) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30093990588) (Tr.node (17179869184, 29502089334) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29568685004) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93824 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch90239 tailBranch93823

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93837 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31717894856) (Tr.node (17179869184, 30258959871) (Tr.node
    (17179869184, 29608977430) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505770975) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29966750402) (Tr.node (17179869184,
    29478239261) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551369576) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30629352638) (Tr.node (17179869184,
    29768292613) (Tr.node (17179869184, 29457079161) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524514682) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30093990587) (Tr.node (17179869184, 29502083039) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29568604204) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93838 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch90253 tailBranch93837

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93851 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31717816426) (Tr.node (17179869184, 30258374470) (Tr.node
    (17179869184, 29608934916) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505764077) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29966620279) (Tr.node (17179869184,
    29478195558) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551368792) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30628286606) (Tr.node (17179869184,
    29768201679) (Tr.node (17179869184, 29457072191) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524514194) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30093990586) (Tr.node (17179869184, 29502076745) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29568523424) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93852 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch90267 tailBranch93851

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93865 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31717776812) (Tr.node (17179869184, 30257603624) (Tr.node
    (17179869184, 29608905216) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505753972) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29966447545) (Tr.node (17179869184,
    29478151861) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551368772) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30627589108) (Tr.node (17179869184,
    29768083490) (Tr.node (17179869184, 29457063025) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524514190) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30093990585) (Tr.node (17179869184, 29502067775) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29568426053) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93866 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch90281 tailBranch93865

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93879 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31717319015) (Tr.node (17179869184, 30257018825) (Tr.node
    (17179869184, 29608862728) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505740048) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29966274876) (Tr.node (17179869184,
    29478113699) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551367988) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30626525290) (Tr.node (17179869184,
    29767934497) (Tr.node (17179869184, 29457053860) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524513862) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30093985039) (Tr.node (17179869184, 29502055656) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29568345308) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93880 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch90295 tailBranch93879

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93893 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31715990344) (Tr.node (17179869184, 30256249027) (Tr.node
    (17179869184, 29608833042) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505721699) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29966144869) (Tr.node (17179869184,
    29478070016) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551367968) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30625828721) (Tr.node (17179869184,
    29767785551) (Tr.node (17179869184, 29457042200) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524513533) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30093962577) (Tr.node (17179869184, 29502046688) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29568247987) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93894 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch90309 tailBranch93893

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93907 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31714663761) (Tr.node (17179869184, 30255479693) (Tr.node
    (17179869184, 29608803363) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505703352) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29966014911) (Tr.node (17179869184,
    29478026340) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551367947) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30625132759) (Tr.node (17179869184,
    29767636652) (Tr.node (17179869184, 29457030542) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524513205) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30093940125) (Tr.node (17179869184, 29502037721) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29568150690) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93908 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch90323 tailBranch93907

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93921 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31713339258) (Tr.node (17179869184, 30254895742) (Tr.node
    (17179869184, 29608760917) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505689435) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29965921520) (Tr.node (17179869184,
    29477976773) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551367590) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30624725672) (Tr.node (17179869184,
    29767453453) (Tr.node (17179869184, 29457016090) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524511746) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30093889449) (Tr.node (17179869184, 29502025609) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29568053415) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93922 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch90337 tailBranch93921

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93935 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31712881308) (Tr.node (17179869184, 30254127453) (Tr.node
    (17179869184, 29608731251) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505671096) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29965858650) (Tr.node (17179869184,
    29477933108) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551367234) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30624318938) (Tr.node (17179869184,
    29767232428) (Tr.node (17179869184, 29457004435) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524511418) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30093799257) (Tr.node (17179869184, 29502009880) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29567972735) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93936 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch90351 tailBranch93935

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93949 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31712424074) (Tr.node (17179869184, 30253149844) (Tr.node
    (17179869184, 29608712078) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505647727) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29965820264) (Tr.node (17179869184,
    29477894970) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551367213) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30623625355) (Tr.node (17179869184,
    29766970055) (Tr.node (17179869184, 29456989987) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524511089) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30093709107) (Tr.node (17179869184, 29501990065) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29567907091) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41802317817)`. -/
def tailBranch93950 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41802317817) tailBranch90365 tailBranch93949

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93963 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31711967553) (Tr.node (17179869184, 30252172824) (Tr.node
    (17179869184, 29608692910) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505624363) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29965781892) (Tr.node (17179869184,
    29477856838) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551367193) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30622932374) (Tr.node (17179869184,
    29766707765) (Tr.node (17179869184, 29456975542) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524510761) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30093618997) (Tr.node (17179869184, 29501970253) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29567841463) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41802171118)`. -/
def tailBranch93964 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41802171118) tailBranch90379 tailBranch93963

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93977 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31711925444) (Tr.node (17179869184, 30251196389) (Tr.node
    (17179869184, 29608681945) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505595365) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29965761972) (Tr.node (17179869184,
    29477813195) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551366413) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30621877805) (Tr.node (17179869184,
    29766486922) (Tr.node (17179869184, 29456963890) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524509304) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30093478211) (Tr.node (17179869184, 29501950445) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29567775851) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41778980782)`. -/
def tailBranch93978 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41778980782) tailBranch90393 tailBranch93977

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch93991 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31711855860) (Tr.node (17179869184, 30250220541) (Tr.node
    (17179869184, 29608662790) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505572008) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29965754501) (Tr.node (17179869184,
    29477769557) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551366392) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30621185744) (Tr.node (17179869184,
    29766224809) (Tr.node (17179869184, 29456954732) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524507847) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30093337490) (Tr.node (17179869184, 29501934725) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29567723708) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41778865018)`. -/
def tailBranch93992 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41778865018) tailBranch90407 tailBranch93991

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch94005 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31711321027) (Tr.node (17179869184, 30249011350) (Tr.node
    (17179869184, 29608651829) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505553681) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29965747033) (Tr.node (17179869184,
    29477731441) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551365613) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30620779695) (Tr.node (17179869184,
    29766004091) (Tr.node (17179869184, 29456945576) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524504458) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30093247463) (Tr.node (17179869184, 29501919007) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29567683482) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41749513580)`. -/
def tailBranch94006 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41749513580) tailBranch90421 tailBranch94005

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch94019 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31710787025) (Tr.node (17179869184, 30247802883) (Tr.node
    (17179869184, 29608640872) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505535356) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29965739567) (Tr.node (17179869184,
    29477693330) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551364833) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30620373998) (Tr.node (17179869184,
    29765783442) (Tr.node (17179869184, 29456936420) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524501069) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30093157478) (Tr.node (17179869184, 29501903292) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29567643267) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41720383665)`. -/
def tailBranch94020 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41720383665) tailBranch90435 tailBranch94019

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch94033 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31709357193) (Tr.node (17179869184, 30246336724) (Tr.node
    (17179869184, 29608629917) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505512013) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29965738556) (Tr.node (17179869184,
    29477649713) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551362203) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30620177882) (Tr.node (17179869184,
    29765521601) (Tr.node (17179869184, 29456927266) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524499612) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30093017002) (Tr.node (17179869184, 29501883498) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29567591166) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41720213760)`. -/
def tailBranch94034 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41720213760) tailBranch90449 tailBranch94033

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch94047 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31706603859) (Tr.node (17179869184, 30244588341) (Tr.node
    (17179869184, 29608618965) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505488674) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29965738038) (Tr.node (17179869184,
    29477611613) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551356632) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30619773097) (Tr.node (17179869184,
    29765301078) (Tr.node (17179869184, 29456920303) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524499283) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30092814897) (Tr.node (17179869184, 29501859156) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29567539078) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41699975431)`. -/
def tailBranch94048 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41699975431) tailBranch90463 tailBranch94047

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch94061 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31702103325) (Tr.node (17179869184, 30243123774) (Tr.node
    (17179869184, 29608599846) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505459714) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29965737520) (Tr.node (17179869184,
    29477568010) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551351062) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30619577172) (Tr.node (17179869184,
    29765039413) (Tr.node (17179869184, 29456911152) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524497828) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30092540059) (Tr.node (17179869184, 29501839368) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29567473582) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41679886464)`. -/
def tailBranch94062 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41679886464) tailBranch90477 tailBranch94061

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch94075 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31697609731) (Tr.node (17179869184, 30241660084) (Tr.node
    (17179869184, 29608580731) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505430758) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29965737002) (Tr.node (17179869184,
    29477524414) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551345494) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30619381415) (Tr.node (17179869184,
    29764777831) (Tr.node (17179869184, 29456902001) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524496372) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30092265347) (Tr.node (17179869184, 29501819583) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29567408102) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41659944670)`. -/
def tailBranch94076 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41659944670) tailBranch90491 tailBranch94075

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch94089 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31694864391) (Tr.node (17179869184, 30240454494) (Tr.node
    (17179869184, 29608561622) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505401808) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29965731040) (Tr.node (17179869184,
    29477474949) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551342865) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30619185827) (Tr.node (17179869184,
    29764557489) (Tr.node (17179869184, 29456895041) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524492989) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30092063458) (Tr.node (17179869184, 29501803877) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29567327695) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41659854772)`. -/
def tailBranch94090 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41659854772) tailBranch90505 tailBranch94089

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch94103 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31692123272) (Tr.node (17179869184, 30239249625) (Tr.node
    (17179869184, 29608550677) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505378482) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29965713711) (Tr.node (17179869184,
    29477419246) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551337299) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30618783069) (Tr.node (17179869184,
    29764296082) (Tr.node (17179869184, 29456889970) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524491533) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30091789033) (Tr.node (17179869184, 29501788174) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29567230837) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41634890113)`. -/
def tailBranch94104 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41634890113) tailBranch90519 tailBranch94103

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch94117 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31687656353) (Tr.node (17179869184, 30238045474) (Tr.node
    (17179869184, 29608531580) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505349543) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29965679107) (Tr.node (17179869184,
    29477363551) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551327710) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30618099667) (Tr.node (17179869184,
    29764034757) (Tr.node (17179869184, 29456886490) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524488152) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30091514733) (Tr.node (17179869184, 29501776077) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29567134002) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41542236021)`. -/
def tailBranch94118 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41542236021) tailBranch90533 tailBranch94117

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch94131 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31683196280) (Tr.node (17179869184, 30236842042) (Tr.node
    (17179869184, 29608512489) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505320608) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29965644516) (Tr.node (17179869184,
    29477307864) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551318124) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30617416852) (Tr.node (17179869184,
    29763773513) (Tr.node (17179869184, 29456883011) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524484771) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30091240558) (Tr.node (17179869184, 29501763983) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29567037191) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41450241394)`. -/
def tailBranch94132 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41450241394) tailBranch90547 tailBranch94131

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch94145 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31676605189) (Tr.node (17179869184, 30235383356) (Tr.node
    (17179869184, 29608493402) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505285460) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29965627196) (Tr.node (17179869184,
    29477258426) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551303431) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30617014712) (Tr.node (17179869184,
    29763512351) (Tr.node (17179869184, 29456880824) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524483316) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30090882975) (Tr.node (17179869184, 29501748288) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29566956848) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41425154676)`. -/
def tailBranch94146 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41425154676) tailBranch90561 tailBranch94145

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch94159 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31667476680) (Tr.node (17179869184, 30234181213) (Tr.node
    (17179869184, 29608474321) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505243496) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29965592639) (Tr.node (17179869184,
    29477214861) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551288742) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30616333340) (Tr.node (17179869184,
    29763206730) (Tr.node (17179869184, 29456877345) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524482986) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30090431013) (Tr.node (17179869184, 29501728527) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29566860086) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41424914378)`. -/
def tailBranch94160 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41424914378) tailBranch90575 tailBranch94159

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch94173 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31660902133) (Tr.node (17179869184, 30233210559) (Tr.node
    (17179869184, 29608444859) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505201539) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29965534968) (Tr.node (17179869184,
    29477176799) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551279160) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30615931680) (Tr.node (17179869184,
    29762853189) (Tr.node (17179869184, 29456872280) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524481532) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30089873735) (Tr.node (17179869184, 29501704232) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29566763347) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41409190848)`. -/
def tailBranch94174 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41409190848) tailBranch90589 tailBranch94173

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch94187 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31654337600) (Tr.node (17179869184, 30232240483) (Tr.node
    (17179869184, 29608415405) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505159589) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29965477318) (Tr.node (17179869184,
    29477138741) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551269579) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30615530365) (Tr.node (17179869184,
    29762499759) (Tr.node (17179869184, 29456867214) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524480078) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30089316710) (Tr.node (17179869184, 29501679940) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29566666630) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41393576131)`. -/
def tailBranch94188 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41393576131) tailBranch90603 tailBranch94187

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch94201 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31647783051) (Tr.node (17179869184, 30231270984) (Tr.node
    (17179869184, 29608373338) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505110229) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29965442784) (Tr.node (17179869184,
    29477105811) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551260001) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30615334664) (Tr.node (17179869184,
    29762194394) (Tr.node (17179869184, 29456860265) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524478624) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30088865276) (Tr.node (17179869184, 29501660187) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29566551995) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41324686109)`. -/
def tailBranch94202 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41324686109) tailBranch90617 tailBranch94201

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch94215 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31638722455) (Tr.node (17179869184, 30230302062) (Tr.node
    (17179869184, 29608316426) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505060876) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29965425464) (Tr.node (17179869184,
    29477067766) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551245328) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30615139130) (Tr.node (17179869184,
    29761841199) (Tr.node (17179869184, 29456851134) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524475250) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30088308810) (Tr.node (17179869184, 29501644501) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29566455320) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41166203321)`. -/
def tailBranch94216 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41166203321) tailBranch90631 tailBranch94215

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch94229 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31626760449) (Tr.node (17179869184, 30229333715) (Tr.node
    (17179869184, 29608242439) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505018946) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29965390963) (Tr.node (17179869184,
    29477024238) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551235752) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30614739254) (Tr.node (17179869184,
    29761536010) (Tr.node (17179869184, 29456839525) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524469160) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30087636448) (Tr.node (17179869184, 29501628818) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29566340743) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41008795001)`. -/
def tailBranch94230 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41008795001) tailBranch90645 tailBranch94229

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch94243 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31614816553) (Tr.node (17179869184, 30228365942) (Tr.node
    (17179869184, 29608168472) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504977023) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29965356474) (Tr.node (17179869184,
    29476980716) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551226179) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30614339719) (Tr.node (17179869184,
    29761230915) (Tr.node (17179869184, 29456827918) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524463070) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30086964391) (Tr.node (17179869184, 29501613137) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29566226193) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40852446677)`. -/
def tailBranch94244 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40852446677) tailBranch90659 tailBranch94243

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch94257 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31599589773) (Tr.node (17179869184, 30227603508) (Tr.node
    (17179869184, 29608075214) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504941913) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29965321999) (Tr.node (17179869184,
    29476942686) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551211517) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30613664552) (Tr.node (17179869184,
    29760970269) (Tr.node (17179869184, 29456816312) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524453472) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30086292641) (Tr.node (17179869184, 29501593398) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29566092241) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40783983280)`. -/
def tailBranch94258 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40783983280) tailBranch90673 tailBranch94257

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch94271 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31587677259) (Tr.node (17179869184, 30226637012) (Tr.node
    (17179869184, 29608001282) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504906809) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29965264534) (Tr.node (17179869184,
    29476899178) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551190690) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30613265493) (Tr.node (17179869184,
    29760709703) (Tr.node (17179869184, 29456801934) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524439570) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30085737036) (Tr.node (17179869184, 29501569136) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29565937378) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40715974792)`. -/
def tailBranch94272 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40715974792) tailBranch90687 tailBranch94271

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch94285 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31572501634) (Tr.node (17179869184, 30225875367) (Tr.node
    (17179869184, 29607927369) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504877911) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29965178264) (Tr.node (17179869184,
    29476861159) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551176033) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30612866774) (Tr.node (17179869184,
    29760404921) (Tr.node (17179869184, 29456784488) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524429974) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30085065952) (Tr.node (17179869184, 29501549403) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29565803483) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40699045548)`. -/
def tailBranch94286 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40699045548) tailBranch90701 tailBranch94285

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch94299 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31557348848) (Tr.node (17179869184, 30225114173) (Tr.node
    (17179869184, 29607853476) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504849017) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29965092025) (Tr.node (17179869184,
    29476823145) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551161379) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30612468394) (Tr.node (17179869184,
    29760100234) (Tr.node (17179869184, 29456767044) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524420380) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30084395172) (Tr.node (17179869184, 29501529673) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29565669620) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40682227316)`. -/
def tailBranch94300 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40682227316) tailBranch90715 tailBranch94299

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch94313 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31538561302) (Tr.node (17179869184, 30224533056) (Tr.node
    (17179869184, 29607796641) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504825721) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29964971203) (Tr.node (17179869184,
    29476790246) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551146729) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30612273025) (Tr.node (17179869184,
    29759795641) (Tr.node (17179869184, 29456752671) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524414293) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30083598254) (Tr.node (17179869184, 29501514002) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29565555183) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40665518650)`. -/
def tailBranch94314 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40665518650) tailBranch90729 tailBranch94313

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch94327 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31519801944) (Tr.node (17179869184, 30223952283) (Tr.node
    (17179869184, 29607754621) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504807421) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29964810011) (Tr.node (17179869184,
    29476762093) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551125923) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30611875523) (Tr.node (17179869184,
    29759443460) (Tr.node (17179869184, 29456741071) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524408208) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30082928029) (Tr.node (17179869184, 29501494279) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29565440773) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40665510789)`. -/
def tailBranch94328 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40665510789) tailBranch90743 tailBranch94327

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch94341 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31504706915) (Tr.node (17179869184, 30223526973) (Tr.node
    (17179869184, 29607697820) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504789123) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29964602678) (Tr.node (17179869184,
    29476733943) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551097888) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30611478358) (Tr.node (17179869184,
    29759040269) (Tr.node (17179869184, 29456726703) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524402124) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30082373435) (Tr.node (17179869184, 29501470040) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29565307014) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40649224561)`. -/
def tailBranch94342 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40649224561) tailBranch90757 tailBranch94341

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch94355 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31489634466) (Tr.node (17179869184, 30223101914) (Tr.node
    (17179869184, 29607641035) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504770828) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29964395422) (Tr.node (17179869184,
    29476705798) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551069859) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30611081529) (Tr.node (17179869184,
    29758637204) (Tr.node (17179869184, 29456712336) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524396041) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30081819093) (Tr.node (17179869184, 29501445805) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29565173286) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40633042400)`. -/
def tailBranch94356 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40633042400) tailBranch90771 tailBranch94355

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch94369 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31477809958) (Tr.node (17179869184, 30222522367) (Tr.node
    (17179869184, 29607567265) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504747552) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29964136303) (Tr.node (17179869184,
    29476677657) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551033533) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30610413030) (Tr.node (17179869184,
    29758285319) (Tr.node (17179869184, 29456697972) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524386459) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30081265003) (Tr.node (17179869184, 29501416592) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29565018719) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40633023417)`. -/
def tailBranch94370 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40633023417) tailBranch90785 tailBranch94369

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch94383 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31462787564) (Tr.node (17179869184, 30221943162) (Tr.node
    (17179869184, 29607510505) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504718696) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29963877280) (Tr.node (17179869184,
    29476653886) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29550987839) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30609403053) (Tr.node (17179869184,
    29757882519) (Tr.node (17179869184, 29456683609) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524372588) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30080596156) (Tr.node (17179869184, 29501381939) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29564841814) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40617240155)`. -/
def tailBranch94384 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40617240155) tailBranch90799 tailBranch94383

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch94397 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31450993776) (Tr.node (17179869184, 30221186012) (Tr.node
    (17179869184, 29607468523) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504695426) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29963560698) (Tr.node (17179869184,
    29476625754) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29550951526) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30608393929) (Tr.node (17179869184,
    29757479844) (Tr.node (17179869184, 29456666185) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524363009) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30080042518) (Tr.node (17179869184, 29501341384) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29564641077) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40557026794)`. -/
def tailBranch94398 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40557026794) tailBranch90813 tailBranch94397

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch94411 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31439217526) (Tr.node (17179869184, 30220429309) (Tr.node
    (17179869184, 29607426552) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504672161) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29963244232) (Tr.node (17179869184,
    29476597625) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29550915221) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30607385658) (Tr.node (17179869184,
    29757077294) (Tr.node (17179869184, 29456648763) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524353432) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30079489130) (Tr.node (17179869184, 29501300834) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29564440387) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40497188596)`. -/
def tailBranch94412 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40497188596) tailBranch90827 tailBranch94411

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch94425 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31424272116) (Tr.node (17179869184, 30219471356) (Tr.node
    (17179869184, 29607369846) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504643322) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29962985454) (Tr.node (17179869184,
    29476573864) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29550869560) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30605967904) (Tr.node (17179869184,
    29756620493) (Tr.node (17179869184, 29456634405) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524347351) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30078935993) (Tr.node (17179869184, 29501253923) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29564239744) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40366305594)`. -/
def tailBranch94426 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40366305594) tailBranch90841 tailBranch94425

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch94439 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31412526345) (Tr.node (17179869184, 30218288731) (Tr.node
    (17179869184, 29607327894) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504608315) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29962778528) (Tr.node (17179869184,
    29476545745) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29550823908) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30604961016) (Tr.node (17179869184,
    29756163833) (Tr.node (17179869184, 29456622815) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524343976) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30078268520) (Tr.node (17179869184, 29501200188) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29564062989) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40236228031)`. -/
def tailBranch94440 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40236228031) tailBranch90855 tailBranch94439

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch94453 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31400797962) (Tr.node (17179869184, 30216858093) (Tr.node
    (17179869184, 29607298470) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504579485) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29962617631) (Tr.node (17179869184,
    29476521989) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29550767839) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30603546024) (Tr.node (17179869184,
    29755649568) (Tr.node (17179869184, 29456613695) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524340602) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30077715834) (Tr.node (17179869184, 29501139168) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29563862446) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40176788700)`. -/
def tailBranch94454 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40176788700) tailBranch90869 tailBranch94453

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch94467 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31389086916) (Tr.node (17179869184, 30215428296) (Tr.node
    (17179869184, 29607269053) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504550660) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29962456794) (Tr.node (17179869184,
    29476498238) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29550711782) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30602132222) (Tr.node (17179869184,
    29755135461) (Tr.node (17179869184, 29456604577) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524337228) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30077163397) (Tr.node (17179869184, 29501078158) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29563661950) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40117710704)`. -/
def tailBranch94468 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40117710704) tailBranch90883 tailBranch94467

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch94481 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31374244597) (Tr.node (17179869184, 30213999339) (Tr.node
    (17179869184, 29607249939) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504527410) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29962296015) (Tr.node (17179869184,
    29476478480) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29550666155) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30601127245) (Tr.node (17179869184,
    29754679190) (Tr.node (17179869184, 29456597633) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524335767) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30076714744) (Tr.node (17179869184, 29501017158) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29563436189) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40101156232)`. -/
def tailBranch94482 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40101156232) tailBranch90897 tailBranch94481

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch94495 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31355911345) (Tr.node (17179869184, 30212299763) (Tr.node
    (17179869184, 29607230830) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504509135) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29962089447) (Tr.node (17179869184,
    29476458725) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29550610123) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30600460980) (Tr.node (17179869184,
    29754165420) (Tr.node (17179869184, 29456592566) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524335430) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30076266294) (Tr.node (17179869184, 29500948418) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29563235781) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40043117265)`. -/
def tailBranch94496 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40043117265) tailBranch90911 tailBranch94495

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch94509 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31341107820) (Tr.node (17179869184, 30210872332) (Tr.node
    (17179869184, 29607211726) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504485894) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29961882954) (Tr.node (17179869184,
    29476434985) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29550554103) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30600063667) (Tr.node (17179869184,
    29753590777) (Tr.node (17179869184, 29456587500) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524333970) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30075714704) (Tr.node (17179869184, 29500871479) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29563035421) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40026588004)`. -/
def tailBranch94510 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40026588004) tailBranch90925 tailBranch94509

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch94523 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31326326049) (Tr.node (17179869184, 30209445738) (Tr.node
    (17179869184, 29607192627) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504462657) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29961676537) (Tr.node (17179869184,
    29476411249) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29550498095) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30599666687) (Tr.node (17179869184,
    29753016311) (Tr.node (17179869184, 29456582434) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524332510) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30075163362) (Tr.node (17179869184, 29500794552) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29562835107) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40010156840)`. -/
def tailBranch94524 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40010156840) tailBranch90939 tailBranch94523

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch94537 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31314679295) (Tr.node (17179869184, 30207749483) (Tr.node
    (17179869184, 29607173533) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504444389) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29961418717) (Tr.node (17179869184,
    29476387516) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29550430628) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30599002604) (Tr.node (17179869184,
    29752377647) (Tr.node (17179869184, 29456578950) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524332173) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30074498428) (Tr.node (17179869184, 29500725842) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29562658605) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39993822616)`. -/
def tailBranch94538 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39993822616) tailBranch90953 tailBranch94537

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch94551 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31299945668) (Tr.node (17179869184, 30206324410) (Tr.node
    (17179869184, 29607162509) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504430493) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29961103830) (Tr.node (17179869184,
    29476367771) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29550350644) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30598003698) (Tr.node (17179869184,
    29751671427) (Tr.node (17179869184, 29456576751) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524331835) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30073709385) (Tr.node (17179869184, 29500664883) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29562482144) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39993471332)`. -/
def tailBranch94552 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39993471332) tailBranch90967 tailBranch94551

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch94565 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31281773356) (Tr.node (17179869184, 30205146637) (Tr.node
    (17179869184, 29607157350) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504412233) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29960726222) (Tr.node (17179869184,
    29476344045) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29550270677) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30597340474) (Tr.node (17179869184,
    29751033137) (Tr.node (17179869184, 29456573268) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524331833) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30072785746) (Tr.node (17179869184, 29500596196) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29562327967) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39993122096)`. -/
def tailBranch94566 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39993122096) tailBranch90981 tailBranch94565

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch94579 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31263627592) (Tr.node (17179869184, 30203969553) (Tr.node
    (17179869184, 29607152193) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504393976) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29960348752) (Tr.node (17179869184,
    29476320323) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29550190726) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30596677804) (Tr.node (17179869184,
    29750395043) (Tr.node (17179869184, 29456569786) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524331831) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30071862524) (Tr.node (17179869184, 29500527520) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29562173827) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39992774885)`. -/
def tailBranch94580 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39992774885) tailBranch90995 tailBranch94579

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch94593 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31248948902) (Tr.node (17179869184, 30202547282) (Tr.node
    (17179869184, 29607147037) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504375722) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29960034166) (Tr.node (17179869184,
    29476292258) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29550097211) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30596015688) (Tr.node (17179869184,
    29749821366) (Tr.node (17179869184, 29456564725) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524331494) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30071074430) (Tr.node (17179869184, 29500450660) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29562040448) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39985154378)`. -/
def tailBranch94594 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39985154378) tailBranch91009 tailBranch94593

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch94607 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31234291593) (Tr.node (17179869184, 30201125843) (Tr.node
    (17179869184, 29607145540) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504352514) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29959776699) (Tr.node (17179869184,
    29476259486) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29550017291) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30595619531) (Tr.node (17179869184,
    29749308642) (Tr.node (17179869184, 29456557792) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524330038) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30070410670) (Tr.node (17179869184, 29500373813) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29561926322) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39948286605)`. -/
def tailBranch94608 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39948286605) tailBranch91023 tailBranch94607

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch94621 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31222716910) (Tr.node (17179869184, 30199950549) (Tr.node
    (17179869184, 29607140388) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504334266) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29959570597) (Tr.node (17179869184,
    29476226719) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29549949894) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30595421131) (Tr.node (17179869184,
    29748735338) (Tr.node (17179869184, 29456548695) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524329701) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30069747209) (Tr.node (17179869184, 29500305167) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29561793011) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39911628905)`. -/
def tailBranch94622 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39911628905) tailBranch91037 tailBranch94621

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch94635 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31211159038) (Tr.node (17179869184, 30198775942) (Tr.node
    (17179869184, 29607135237) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504316021) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29959364571) (Tr.node (17179869184,
    29476193956) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29549882512) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30595222896) (Tr.node (17179869184,
    29748162210) (Tr.node (17179869184, 29456539599) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524329364) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30069084046) (Tr.node (17179869184, 29500236532) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29561659731) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39875178899)`. -/
def tailBranch94636 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39875178899) tailBranch91051 tailBranch94635

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch94649 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31202305316) (Tr.node (17179869184, 30197823596) (Tr.node
    (17179869184, 29607124247) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504292827) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29959107425) (Tr.node (17179869184,
    29476156127) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29549802647) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30594828113) (Tr.node (17179869184,
    29747589258) (Tr.node (17179869184, 29456532668) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524329362) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30068421181) (Tr.node (17179869184, 29500167908) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29561505796) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39867422529)`. -/
def tailBranch94650 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39867422529) tailBranch91065 tailBranch94649

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch94663 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31195789645) (Tr.node (17179869184, 30197070004) (Tr.node
    (17179869184, 29607113260) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504264094) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29958850373) (Tr.node (17179869184,
    29476123373) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29549709247) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30594630072) (Tr.node (17179869184,
    29747016483) (Tr.node (17179869184, 29456523575) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524328912) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30067635089) (Tr.node (17179869184, 29500091113) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29561372574) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39867236843)`. -/
def tailBranch94664 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39867236843) tailBranch91079 tailBranch94663

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch94677 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31186965145) (Tr.node (17179869184, 30196316851) (Tr.node
    (17179869184, 29607108110) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504240907) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29958536629) (Tr.node (17179869184,
    29476095328) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29549629413) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30594561417) (Tr.node (17179869184,
    29746504475) (Tr.node (17179869184, 29456516646) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524328910) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30066715394) (Tr.node (17179869184, 29500005691) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29561239383) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39859665570)`. -/
def tailBranch94678 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39859665570) tailBranch91093 tailBranch94677

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch94691 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31178153388) (Tr.node (17179869184, 30195564136) (Tr.node
    (17179869184, 29607102963) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504217724) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29958222999) (Tr.node (17179869184,
    29476067288) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29549549596) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30594492818) (Tr.node (17179869184,
    29745992625) (Tr.node (17179869184, 29456509719) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524328908) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30065796113) (Tr.node (17179869184, 29499920283) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29561106223) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39852136244)`. -/
def tailBranch94692 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39852136244) tailBranch91107 tailBranch94691

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch94705 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31169354337) (Tr.node (17179869184, 30194986355) (Tr.node
    (17179869184, 29607091988) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504199491) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29957847127) (Tr.node (17179869184,
    29476034550) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29549482272) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30594486506) (Tr.node (17179869184,
    29745538067) (Tr.node (17179869184, 29456504661) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524328906) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30064733015) (Tr.node (17179869184, 29499834888) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29560952447) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39817736109)`. -/
def tailBranch94706 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39817736109) tailBranch91121 tailBranch94705

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch94719 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31162866971) (Tr.node (17179869184, 30194560242) (Tr.node
    (17179869184, 29607073010) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504181260) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29957403432) (Tr.node (17179869184,
    29475996753) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29549426372) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30594480199) (Tr.node (17179869184,
    29745026549) (Tr.node (17179869184, 29456499604) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524328456) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30063814495) (Tr.node (17179869184, 29499758138) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29560819344) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39737595750)`. -/
def tailBranch94720 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39737595750) tailBranch91135 tailBranch94719

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch94733 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31158334557) (Tr.node (17179869184, 30194134377) (Tr.node
    (17179869184, 29607043860) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504158091) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29957027810) (Tr.node (17179869184,
    29475964024) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29549359078) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30594469689) (Tr.node (17179869184,
    29744454749) (Tr.node (17179869184, 29456496123) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524326779) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30062752417) (Tr.node (17179869184, 29499681400) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29560705415) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39703372985)`. -/
def tailBranch94734 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39703372985) tailBranch91149 tailBranch94733

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch94747 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31153808650) (Tr.node (17179869184, 30193708760) (Tr.node
    (17179869184, 29607014717) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504134926) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29956652325) (Tr.node (17179869184,
    29475931300) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29549291798) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30594459188) (Tr.node (17179869184,
    29743883125) (Tr.node (17179869184, 29456492642) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524325102) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30061690815) (Tr.node (17179869184, 29499604674) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29560591512) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39669335710)`. -/
def tailBranch94748 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39669335710) tailBranch91163 tailBranch94747

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch94761 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31150879658) (Tr.node (17179869184, 30193132604) (Tr.node
    (17179869184, 29606973239) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504116704) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29956276976) (Tr.node (17179869184,
    29475893520) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29549235930) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30594452944) (Tr.node (17179869184,
    29743372042) (Tr.node (17179869184, 29456489161) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524324653) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30060773405) (Tr.node (17179869184, 29499519337) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29560495276) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39661549026)`. -/
def tailBranch94762 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39661549026) tailBranch91177 tailBranch94761

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch94775 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31149198404) (Tr.node (17179869184, 30192707400) (Tr.node
    (17179869184, 29606944109) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504093548) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29955963902) (Tr.node (17179869184,
    29475850325) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29549168680) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30594446705) (Tr.node (17179869184,
    29742861116) (Tr.node (17179869184, 29456484108) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524322977) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30059712819) (Tr.node (17179869184, 29499442634) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29560415212) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39628064923)`. -/
def tailBranch94776 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39628064923) tailBranch91191 tailBranch94775

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch94789 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31148418680) (Tr.node (17179869184, 30192132006) (Tr.node
    (17179869184, 29606914986) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504070396) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29955707418) (Tr.node (17179869184,
    29475812557) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29549112832) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30594436291) (Tr.node (17179869184,
    29742407276) (Tr.node (17179869184, 29456477189) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524319296) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30058796168) (Tr.node (17179869184, 29499374102) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29560319025) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39620272119)`. -/
def tailBranch94790 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39620272119) tailBranch91205 tailBranch94789

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch94803 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31147640070) (Tr.node (17179869184, 30191556947) (Tr.node
    (17179869184, 29606885871) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504047247) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29955451027) (Tr.node (17179869184,
    29475774793) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29549056996) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30594425886) (Tr.node (17179869184,
    29741953575) (Tr.node (17179869184, 29456470272) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524315616) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30057879927) (Tr.node (17179869184, 29499305580) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29560222861) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39612520656)`. -/
def tailBranch94804 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39612520656) tailBranch91219 tailBranch94803

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch94817 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31145969047) (Tr.node (17179869184, 30190982220) (Tr.node
    (17179869184, 29606856764) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504029035) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29955138337) (Tr.node (17179869184,
    29475737036) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29549001172) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30594419709) (Tr.node (17179869184,
    29741443155) (Tr.node (17179869184, 29456461198) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524309156) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30057096897) (Tr.node (17179869184, 29499244765) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29560142845) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39604810097)`. -/
def tailBranch94818 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39604810097) tailBranch91233 tailBranch94817

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch94831 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31144300402) (Tr.node (17179869184, 30190557760) (Tr.node
    (17179869184, 29606837808) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504015165) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29954825762) (Tr.node (17179869184,
    29475704336) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548933986) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30594409351) (Tr.node (17179869184,
    29740989716) (Tr.node (17179869184, 29456454282) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524302696) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30056436515) (Tr.node (17179869184, 29499191194) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29560077489) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39572561351)`. -/
def tailBranch94832 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39572561351) tailBranch91247 tailBranch94831

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch94845 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31143523055) (Tr.node (17179869184, 30190260704) (Tr.node
    (17179869184, 29606818857) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504001298) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29954451396) (Tr.node (17179869184,
    29475676329) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548878182) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30594399001) (Tr.node (17179869184,
    29740479627) (Tr.node (17179869184, 29456449230) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524299018) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30055888244) (Tr.node (17179869184, 29499130400) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29560025305) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39499450992)`. -/
def tailBranch94846 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39499450992) tailBranch91261 tailBranch94845

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch94859 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31142746812) (Tr.node (17179869184, 30189963820) (Tr.node
    (17179869184, 29606799911) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503987434) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29954077167) (Tr.node (17179869184,
    29475648326) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548822390) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30594388660) (Tr.node (17179869184,
    29739969694) (Tr.node (17179869184, 29456444180) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524295340) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30055340218) (Tr.node (17179869184, 29499069614) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29559973132) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39426720428)`. -/
def tailBranch94860 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39426720428) tailBranch91275 tailBranch94859

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch94873 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31141088249) (Tr.node (17179869184, 30189540256) (Tr.node
    (17179869184, 29606788936) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503973571) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29953635680) (Tr.node (17179869184,
    29475620328) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548776917) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30594382574) (Tr.node (17179869184,
    29739399853) (Tr.node (17179869184, 29456437267) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524293664) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30054792436) (Tr.node (17179869184, 29499001153) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29559907829) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39297944429)`. -/
def tailBranch94874 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39297944429) tailBranch91289 tailBranch94873

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch94887 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31140313188) (Tr.node (17179869184, 30188967748) (Tr.node
    (17179869184, 29606783767) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503963457) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29953194354) (Tr.node (17179869184,
    29475592333) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548731453) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30594372280) (Tr.node (17179869184,
    29738890215) (Tr.node (17179869184, 29456430355) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524293212) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30054346082) (Tr.node (17179869184, 29498940386) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29559827928) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39225713605)`. -/
def tailBranch94888 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39225713605) tailBranch91303 tailBranch94887

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch94901 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31140088464) (Tr.node (17179869184, 30188544593) (Tr.node
    (17179869184, 29606772800) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503956499) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29952680323) (Tr.node (17179869184,
    29475559660) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548675701) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30594293519) (Tr.node (17179869184,
    29738380732) (Tr.node (17179869184, 29456421291) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524293210) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30053990704) (Tr.node (17179869184, 29498886852) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29559762651) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39098580488)`. -/
def tailBranch94902 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39098580488) tailBranch91317 tailBranch94901

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch94915 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31139864057) (Tr.node (17179869184, 30188121683) (Tr.node
    (17179869184, 29606761835) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503949543) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29952166479) (Tr.node (17179869184,
    29475526992) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548619960) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30594214823) (Tr.node (17179869184,
    29737871406) (Tr.node (17179869184, 29456412228) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524293207) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30053635483) (Tr.node (17179869184, 29498833326) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29559697390) .nil .nil) .nil)))

end TernaryGoldbach.MinorArcs.G2TailNum
