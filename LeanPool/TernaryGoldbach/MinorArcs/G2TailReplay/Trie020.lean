/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Trie019
public import LeanPool.TernaryGoldbach.MinorArcs.T2Kernel

/-! # Shared branches of the rounded tail weights -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.G2TailNum

open TernaryGoldbach.MinorArcs.T2K (Tr)

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch86599 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31718214012) (Tr.node (17179869184, 30262850455) (Tr.node
    (17179869184, 29609130606) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505811909) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29967829266) (Tr.node (17179869184,
    29478452340) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551372736) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30637096546) (Tr.node (17179869184,
    29768727460) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524516154) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30094048803) (Tr.node (17179869184, 29502103967) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29568978253) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch86600 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch83015 tailBranch86599

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch86613 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31718134091) (Tr.node (17179869184, 30262076688) (Tr.node
    (17179869184, 29609111409) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505801791) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29967552279) (Tr.node (17179869184,
    29478408604) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551371951) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30635049519) (Tr.node (17179869184,
    29768660172) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524516150) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30094025564) (Tr.node (17179869184, 29502099875) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29568897369) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch86614 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch83029 tailBranch86613

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch86627 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31718054298) (Tr.node (17179869184, 30261303390) (Tr.node
    (17179869184, 29609092216) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505791674) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29967275395) (Tr.node (17179869184,
    29478364874) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551371166) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30633004288) (Tr.node (17179869184,
    29768592904) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524516146) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30094002335) (Tr.node (17179869184, 29502095783) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29568816505) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch86628 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch83043 tailBranch86627

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch86641 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31718013822) (Tr.node (17179869184, 30260318109) (Tr.node
    (17179869184, 29609062494) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505784773) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29967053534) (Tr.node (17179869184,
    29478326687) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551370381) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30631487499) (Tr.node (17179869184,
    29768501893) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524515658) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30093996460) (Tr.node (17179869184, 29502093425) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29568750747) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch86642 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch83057 tailBranch86641

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch86655 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31717973411) (Tr.node (17179869184, 30259545625) (Tr.node
    (17179869184, 29609019957) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505777873) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29966880573) (Tr.node (17179869184,
    29478282971) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551370360) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30630419601) (Tr.node (17179869184,
    29768383575) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524515170) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30093990588) (Tr.node (17179869184, 29502089334) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29568685004) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch86656 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch83071 tailBranch86655

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch86669 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31717894856) (Tr.node (17179869184, 30258959871) (Tr.node
    (17179869184, 29608977430) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505770975) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29966750402) (Tr.node (17179869184,
    29478239261) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551369576) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30629352638) (Tr.node (17179869184,
    29768292613) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524514682) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30093990587) (Tr.node (17179869184, 29502083039) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29568604204) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch86670 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch83085 tailBranch86669

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch86683 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31717816426) (Tr.node (17179869184, 30258374470) (Tr.node
    (17179869184, 29608934916) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505764077) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29966620279) (Tr.node (17179869184,
    29478195558) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551368792) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30628286606) (Tr.node (17179869184,
    29768201679) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524514194) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30093990586) (Tr.node (17179869184, 29502076745) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29568523424) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch86684 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch83099 tailBranch86683

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch86697 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31717776812) (Tr.node (17179869184, 30257603624) (Tr.node
    (17179869184, 29608905216) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505753972) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29966447545) (Tr.node (17179869184,
    29478151861) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551368772) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30627589108) (Tr.node (17179869184,
    29768083490) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524514190) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30093990585) (Tr.node (17179869184, 29502067775) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29568426053) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch86698 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch83113 tailBranch86697

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch86711 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31717319015) (Tr.node (17179869184, 30257018825) (Tr.node
    (17179869184, 29608862728) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505740048) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29966274876) (Tr.node (17179869184,
    29478113699) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551367988) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30626525290) (Tr.node (17179869184,
    29767934497) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524513862) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30093985039) (Tr.node (17179869184, 29502055656) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29568345308) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch86712 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch83127 tailBranch86711

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch86725 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31715990344) (Tr.node (17179869184, 30256249027) (Tr.node
    (17179869184, 29608833042) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505721699) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29966144869) (Tr.node (17179869184,
    29478070016) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551367968) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30625828721) (Tr.node (17179869184,
    29767785551) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524513533) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30093962577) (Tr.node (17179869184, 29502046688) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29568247987) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch86726 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch83141 tailBranch86725

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch86739 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31714663761) (Tr.node (17179869184, 30255479693) (Tr.node
    (17179869184, 29608803363) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505703352) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29966014911) (Tr.node (17179869184,
    29478026340) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551367947) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30625132759) (Tr.node (17179869184,
    29767636652) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524513205) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30093940125) (Tr.node (17179869184, 29502037721) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29568150690) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch86740 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch83155 tailBranch86739

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch86753 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31713339258) (Tr.node (17179869184, 30254895742) (Tr.node
    (17179869184, 29608760917) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505689435) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29965921520) (Tr.node (17179869184,
    29477976773) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551367590) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30624725672) (Tr.node (17179869184,
    29767453453) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524511746) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30093889449) (Tr.node (17179869184, 29502025609) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29568053415) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch86754 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch83169 tailBranch86753

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch86767 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31712881308) (Tr.node (17179869184, 30254127453) (Tr.node
    (17179869184, 29608731251) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505671096) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29965858650) (Tr.node (17179869184,
    29477933108) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551367234) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30624318938) (Tr.node (17179869184,
    29767232428) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524511418) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30093799257) (Tr.node (17179869184, 29502009880) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29567972735) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch86768 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch83183 tailBranch86767

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch86781 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31712424074) (Tr.node (17179869184, 30253149844) (Tr.node
    (17179869184, 29608712078) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505647727) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29965820264) (Tr.node (17179869184,
    29477894970) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551367213) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30623625355) (Tr.node (17179869184,
    29766970055) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524511089) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30093709107) (Tr.node (17179869184, 29501990065) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29567907091) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41802317817)`. -/
def tailBranch86782 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41802317817) tailBranch83197 tailBranch86781

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch86795 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31711967553) (Tr.node (17179869184, 30252172824) (Tr.node
    (17179869184, 29608692910) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505624363) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29965781892) (Tr.node (17179869184,
    29477856838) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551367193) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30622932374) (Tr.node (17179869184,
    29766707765) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524510761) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30093618997) (Tr.node (17179869184, 29501970253) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29567841463) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41802171118)`. -/
def tailBranch86796 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41802171118) tailBranch83211 tailBranch86795

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch86809 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31711925444) (Tr.node (17179869184, 30251196389) (Tr.node
    (17179869184, 29608681945) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505595365) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29965761972) (Tr.node (17179869184,
    29477813195) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551366413) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30621877805) (Tr.node (17179869184,
    29766486922) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524509304) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30093478211) (Tr.node (17179869184, 29501950445) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29567775851) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41778980782)`. -/
def tailBranch86810 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41778980782) tailBranch83225 tailBranch86809

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch86823 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31711855860) (Tr.node (17179869184, 30250220541) (Tr.node
    (17179869184, 29608662790) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505572008) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29965754501) (Tr.node (17179869184,
    29477769557) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551366392) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30621185744) (Tr.node (17179869184,
    29766224809) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524507847) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30093337490) (Tr.node (17179869184, 29501934725) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29567723708) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41778865018)`. -/
def tailBranch86824 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41778865018) tailBranch83239 tailBranch86823

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch86837 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31711321027) (Tr.node (17179869184, 30249011350) (Tr.node
    (17179869184, 29608651829) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505553681) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29965747033) (Tr.node (17179869184,
    29477731441) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551365613) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30620779695) (Tr.node (17179869184,
    29766004091) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524504458) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30093247463) (Tr.node (17179869184, 29501919007) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29567683482) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41749513580)`. -/
def tailBranch86838 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41749513580) tailBranch83253 tailBranch86837

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch86851 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31710787025) (Tr.node (17179869184, 30247802883) (Tr.node
    (17179869184, 29608640872) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505535356) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29965739567) (Tr.node (17179869184,
    29477693330) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551364833) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30620373998) (Tr.node (17179869184,
    29765783442) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524501069) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30093157478) (Tr.node (17179869184, 29501903292) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29567643267) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41720383665)`. -/
def tailBranch86852 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41720383665) tailBranch83267 tailBranch86851

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch86865 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31709357193) (Tr.node (17179869184, 30246336724) (Tr.node
    (17179869184, 29608629917) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505512013) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29965738556) (Tr.node (17179869184,
    29477649713) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551362203) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30620177882) (Tr.node (17179869184,
    29765521601) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524499612) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30093017002) (Tr.node (17179869184, 29501883498) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29567591166) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41720213760)`. -/
def tailBranch86866 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41720213760) tailBranch83281 tailBranch86865

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch86879 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31706603859) (Tr.node (17179869184, 30244588341) (Tr.node
    (17179869184, 29608618965) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505488674) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29965738038) (Tr.node (17179869184,
    29477611613) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551356632) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30619773097) (Tr.node (17179869184,
    29765301078) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524499283) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30092814897) (Tr.node (17179869184, 29501859156) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29567539078) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41699975431)`. -/
def tailBranch86880 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41699975431) tailBranch83295 tailBranch86879

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch86893 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31702103325) (Tr.node (17179869184, 30243123774) (Tr.node
    (17179869184, 29608599846) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505459714) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29965737520) (Tr.node (17179869184,
    29477568010) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551351062) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30619577172) (Tr.node (17179869184,
    29765039413) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524497828) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30092540059) (Tr.node (17179869184, 29501839368) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29567473582) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41679886464)`. -/
def tailBranch86894 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41679886464) tailBranch83309 tailBranch86893

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch86907 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31697609731) (Tr.node (17179869184, 30241660084) (Tr.node
    (17179869184, 29608580731) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505430758) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29965737002) (Tr.node (17179869184,
    29477524414) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551345494) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30619381415) (Tr.node (17179869184,
    29764777831) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524496372) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30092265347) (Tr.node (17179869184, 29501819583) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29567408102) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41659944670)`. -/
def tailBranch86908 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41659944670) tailBranch83323 tailBranch86907

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch86921 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31694864391) (Tr.node (17179869184, 30240454494) (Tr.node
    (17179869184, 29608561622) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505401808) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29965731040) (Tr.node (17179869184,
    29477474949) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551342865) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30619185827) (Tr.node (17179869184,
    29764557489) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524492989) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30092063458) (Tr.node (17179869184, 29501803877) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29567327695) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41659854772)`. -/
def tailBranch86922 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41659854772) tailBranch83337 tailBranch86921

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch86935 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31692123272) (Tr.node (17179869184, 30239249625) (Tr.node
    (17179869184, 29608550677) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505378482) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29965713711) (Tr.node (17179869184,
    29477419246) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551337299) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30618783069) (Tr.node (17179869184,
    29764296082) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524491533) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30091789033) (Tr.node (17179869184, 29501788174) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29567230837) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41634890113)`. -/
def tailBranch86936 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41634890113) tailBranch83351 tailBranch86935

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch86949 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31687656353) (Tr.node (17179869184, 30238045474) (Tr.node
    (17179869184, 29608531580) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505349543) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29965679107) (Tr.node (17179869184,
    29477363551) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551327710) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30618099667) (Tr.node (17179869184,
    29764034757) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524488152) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30091514733) (Tr.node (17179869184, 29501776077) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29567134002) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41542236021)`. -/
def tailBranch86950 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41542236021) tailBranch83365 tailBranch86949

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch86963 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31683196280) (Tr.node (17179869184, 30236842042) (Tr.node
    (17179869184, 29608512489) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505320608) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29965644516) (Tr.node (17179869184,
    29477307864) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551318124) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30617416852) (Tr.node (17179869184,
    29763773513) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524484771) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30091240558) (Tr.node (17179869184, 29501763983) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29567037191) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41450241394)`. -/
def tailBranch86964 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41450241394) tailBranch83379 tailBranch86963

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch86977 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31676605189) (Tr.node (17179869184, 30235383356) (Tr.node
    (17179869184, 29608493402) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505285460) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29965627196) (Tr.node (17179869184,
    29477258426) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551303431) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30617014712) (Tr.node (17179869184,
    29763512351) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524483316) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30090882975) (Tr.node (17179869184, 29501748288) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29566956848) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41425154676)`. -/
def tailBranch86978 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41425154676) tailBranch83393 tailBranch86977

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch86991 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31667476680) (Tr.node (17179869184, 30234181213) (Tr.node
    (17179869184, 29608474321) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505243496) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29965592639) (Tr.node (17179869184,
    29477214861) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551288742) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30616333340) (Tr.node (17179869184,
    29763206730) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524482986) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30090431013) (Tr.node (17179869184, 29501728527) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29566860086) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41424914378)`. -/
def tailBranch86992 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41424914378) tailBranch83407 tailBranch86991

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch87005 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31660902133) (Tr.node (17179869184, 30233210559) (Tr.node
    (17179869184, 29608444859) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505201539) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29965534968) (Tr.node (17179869184,
    29477176799) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551279160) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30615931680) (Tr.node (17179869184,
    29762853189) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524481532) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30089873735) (Tr.node (17179869184, 29501704232) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29566763347) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41409190848)`. -/
def tailBranch87006 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41409190848) tailBranch83421 tailBranch87005

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch87019 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31654337600) (Tr.node (17179869184, 30232240483) (Tr.node
    (17179869184, 29608415405) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505159589) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29965477318) (Tr.node (17179869184,
    29477138741) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551269579) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30615530365) (Tr.node (17179869184,
    29762499759) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524480078) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30089316710) (Tr.node (17179869184, 29501679940) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29566666630) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41393576131)`. -/
def tailBranch87020 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41393576131) tailBranch83435 tailBranch87019

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch87033 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31647783051) (Tr.node (17179869184, 30231270984) (Tr.node
    (17179869184, 29608373338) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505110229) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29965442784) (Tr.node (17179869184,
    29477105811) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551260001) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30615334664) (Tr.node (17179869184,
    29762194394) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524478624) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30088865276) (Tr.node (17179869184, 29501660187) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29566551995) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41324686109)`. -/
def tailBranch87034 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41324686109) tailBranch83449 tailBranch87033

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch87047 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31638722455) (Tr.node (17179869184, 30230302062) (Tr.node
    (17179869184, 29608316426) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505060876) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29965425464) (Tr.node (17179869184,
    29477067766) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551245328) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30615139130) (Tr.node (17179869184,
    29761841199) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524475250) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30088308810) (Tr.node (17179869184, 29501644501) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29566455320) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41166203321)`. -/
def tailBranch87048 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41166203321) tailBranch83463 tailBranch87047

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch87061 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31626760449) (Tr.node (17179869184, 30229333715) (Tr.node
    (17179869184, 29608242439) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29505018946) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29965390963) (Tr.node (17179869184,
    29477024238) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551235752) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30614739254) (Tr.node (17179869184,
    29761536010) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524469160) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30087636448) (Tr.node (17179869184, 29501628818) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29566340743) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41008795001)`. -/
def tailBranch87062 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41008795001) tailBranch83477 tailBranch87061

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch87075 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31614816553) (Tr.node (17179869184, 30228365942) (Tr.node
    (17179869184, 29608168472) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504977023) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29965356474) (Tr.node (17179869184,
    29476980716) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551226179) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30614339719) (Tr.node (17179869184,
    29761230915) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524463070) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30086964391) (Tr.node (17179869184, 29501613137) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29566226193) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40852446677)`. -/
def tailBranch87076 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40852446677) tailBranch83491 tailBranch87075

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch87089 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31599589773) (Tr.node (17179869184, 30227603508) (Tr.node
    (17179869184, 29608075214) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504941913) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29965321999) (Tr.node (17179869184,
    29476942686) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551211517) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30613664552) (Tr.node (17179869184,
    29760970269) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524453472) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30086292641) (Tr.node (17179869184, 29501593398) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29566092241) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40783983280)`. -/
def tailBranch87090 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40783983280) tailBranch83505 tailBranch87089

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch87103 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31587677259) (Tr.node (17179869184, 30226637012) (Tr.node
    (17179869184, 29608001282) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504906809) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29965264534) (Tr.node (17179869184,
    29476899178) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551190690) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30613265493) (Tr.node (17179869184,
    29760709703) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524439570) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30085737036) (Tr.node (17179869184, 29501569136) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29565937378) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40715974792)`. -/
def tailBranch87104 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40715974792) tailBranch83519 tailBranch87103

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch87117 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31572501634) (Tr.node (17179869184, 30225875367) (Tr.node
    (17179869184, 29607927369) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504877911) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29965178264) (Tr.node (17179869184,
    29476861159) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551176033) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30612866774) (Tr.node (17179869184,
    29760404921) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524429974) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30085065952) (Tr.node (17179869184, 29501549403) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29565803483) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40699045548)`. -/
def tailBranch87118 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40699045548) tailBranch83533 tailBranch87117

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch87131 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31557348848) (Tr.node (17179869184, 30225114173) (Tr.node
    (17179869184, 29607853476) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504849017) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29965092025) (Tr.node (17179869184,
    29476823145) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551161379) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30612468394) (Tr.node (17179869184,
    29760100234) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524420380) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30084395172) (Tr.node (17179869184, 29501529673) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29565669620) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40682227316)`. -/
def tailBranch87132 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40682227316) tailBranch83547 tailBranch87131

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch87145 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31538561302) (Tr.node (17179869184, 30224533056) (Tr.node
    (17179869184, 29607796641) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504825721) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29964971203) (Tr.node (17179869184,
    29476790246) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551146729) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30612273025) (Tr.node (17179869184,
    29759795641) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524414293) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30083598254) (Tr.node (17179869184, 29501514002) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29565555183) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40665518650)`. -/
def tailBranch87146 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40665518650) tailBranch83561 tailBranch87145

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch87159 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31519801944) (Tr.node (17179869184, 30223952283) (Tr.node
    (17179869184, 29607754621) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504807421) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29964810011) (Tr.node (17179869184,
    29476762093) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551125923) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30611875523) (Tr.node (17179869184,
    29759443460) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524408208) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30082928029) (Tr.node (17179869184, 29501494279) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29565440773) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40665510789)`. -/
def tailBranch87160 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40665510789) tailBranch83575 tailBranch87159

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch87173 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31504706915) (Tr.node (17179869184, 30223526973) (Tr.node
    (17179869184, 29607697820) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504789123) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29964602678) (Tr.node (17179869184,
    29476733943) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551097888) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30611478358) (Tr.node (17179869184,
    29759040269) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524402124) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30082373435) (Tr.node (17179869184, 29501470040) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29565307014) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40649224561)`. -/
def tailBranch87174 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40649224561) tailBranch83589 tailBranch87173

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch87187 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31489634466) (Tr.node (17179869184, 30223101914) (Tr.node
    (17179869184, 29607641035) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504770828) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29964395422) (Tr.node (17179869184,
    29476705798) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551069859) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30611081529) (Tr.node (17179869184,
    29758637204) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524396041) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30081819093) (Tr.node (17179869184, 29501445805) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29565173286) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40633042400)`. -/
def tailBranch87188 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40633042400) tailBranch83603 tailBranch87187

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch87201 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31477809958) (Tr.node (17179869184, 30222522367) (Tr.node
    (17179869184, 29607567265) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504747552) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29964136303) (Tr.node (17179869184,
    29476677657) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551033533) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30610413030) (Tr.node (17179869184,
    29758285319) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524386459) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30081265003) (Tr.node (17179869184, 29501416592) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29565018719) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40633023417)`. -/
def tailBranch87202 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40633023417) tailBranch83617 tailBranch87201

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch87215 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31462787564) (Tr.node (17179869184, 30221943162) (Tr.node
    (17179869184, 29607510505) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504718696) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29963877280) (Tr.node (17179869184,
    29476653886) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29550987839) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30609403053) (Tr.node (17179869184,
    29757882519) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524372588) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30080596156) (Tr.node (17179869184, 29501381939) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29564841814) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40617240155)`. -/
def tailBranch87216 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40617240155) tailBranch83631 tailBranch87215

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch87229 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31450993776) (Tr.node (17179869184, 30221186012) (Tr.node
    (17179869184, 29607468523) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504695426) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29963560698) (Tr.node (17179869184,
    29476625754) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29550951526) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30608393929) (Tr.node (17179869184,
    29757479844) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524363009) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30080042518) (Tr.node (17179869184, 29501341384) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29564641077) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40557026794)`. -/
def tailBranch87230 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40557026794) tailBranch83645 tailBranch87229

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch87243 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31439217526) (Tr.node (17179869184, 30220429309) (Tr.node
    (17179869184, 29607426552) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504672161) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29963244232) (Tr.node (17179869184,
    29476597625) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29550915221) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30607385658) (Tr.node (17179869184,
    29757077294) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524353432) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30079489130) (Tr.node (17179869184, 29501300834) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29564440387) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40497188596)`. -/
def tailBranch87244 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40497188596) tailBranch83659 tailBranch87243

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch87257 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31424272116) (Tr.node (17179869184, 30219471356) (Tr.node
    (17179869184, 29607369846) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504643322) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29962985454) (Tr.node (17179869184,
    29476573864) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29550869560) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30605967904) (Tr.node (17179869184,
    29756620493) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524347351) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30078935993) (Tr.node (17179869184, 29501253923) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29564239744) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40366305594)`. -/
def tailBranch87258 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40366305594) tailBranch83673 tailBranch87257

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch87271 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31412526345) (Tr.node (17179869184, 30218288731) (Tr.node
    (17179869184, 29607327894) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504608315) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29962778528) (Tr.node (17179869184,
    29476545745) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29550823908) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30604961016) (Tr.node (17179869184,
    29756163833) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524343976) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30078268520) (Tr.node (17179869184, 29501200188) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29564062989) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40236228031)`. -/
def tailBranch87272 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40236228031) tailBranch83687 tailBranch87271

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch87285 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31400797962) (Tr.node (17179869184, 30216858093) (Tr.node
    (17179869184, 29607298470) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504579485) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29962617631) (Tr.node (17179869184,
    29476521989) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29550767839) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30603546024) (Tr.node (17179869184,
    29755649568) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524340602) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30077715834) (Tr.node (17179869184, 29501139168) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29563862446) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40176788700)`. -/
def tailBranch87286 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40176788700) tailBranch83701 tailBranch87285

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch87299 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31389086916) (Tr.node (17179869184, 30215428296) (Tr.node
    (17179869184, 29607269053) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504550660) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29962456794) (Tr.node (17179869184,
    29476498238) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29550711782) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30602132222) (Tr.node (17179869184,
    29755135461) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524337228) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30077163397) (Tr.node (17179869184, 29501078158) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29563661950) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40117710704)`. -/
def tailBranch87300 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40117710704) tailBranch83715 tailBranch87299

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch87313 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31374244597) (Tr.node (17179869184, 30213999339) (Tr.node
    (17179869184, 29607249939) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504527410) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29962296015) (Tr.node (17179869184,
    29476478480) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29550666155) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30601127245) (Tr.node (17179869184,
    29754679190) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524335767) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30076714744) (Tr.node (17179869184, 29501017158) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29563436189) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40101156232)`. -/
def tailBranch87314 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40101156232) tailBranch83729 tailBranch87313

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch87327 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31355911345) (Tr.node (17179869184, 30212299763) (Tr.node
    (17179869184, 29607230830) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504509135) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29962089447) (Tr.node (17179869184,
    29476458725) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29550610123) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30600460980) (Tr.node (17179869184,
    29754165420) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524335430) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30076266294) (Tr.node (17179869184, 29500948418) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29563235781) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40043117265)`. -/
def tailBranch87328 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40043117265) tailBranch83743 tailBranch87327

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch87341 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31341107820) (Tr.node (17179869184, 30210872332) (Tr.node
    (17179869184, 29607211726) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504485894) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29961882954) (Tr.node (17179869184,
    29476434985) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29550554103) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30600063667) (Tr.node (17179869184,
    29753590777) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524333970) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30075714704) (Tr.node (17179869184, 29500871479) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29563035421) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40026588004)`. -/
def tailBranch87342 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40026588004) tailBranch83757 tailBranch87341

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch87355 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31326326049) (Tr.node (17179869184, 30209445738) (Tr.node
    (17179869184, 29607192627) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504462657) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29961676537) (Tr.node (17179869184,
    29476411249) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29550498095) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30599666687) (Tr.node (17179869184,
    29753016311) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524332510) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30075163362) (Tr.node (17179869184, 29500794552) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29562835107) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40010156840)`. -/
def tailBranch87356 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40010156840) tailBranch83771 tailBranch87355

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch87369 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31314679295) (Tr.node (17179869184, 30207749483) (Tr.node
    (17179869184, 29607173533) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504444389) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29961418717) (Tr.node (17179869184,
    29476387516) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29550430628) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30599002604) (Tr.node (17179869184,
    29752377647) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524332173) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30074498428) (Tr.node (17179869184, 29500725842) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29562658605) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39993822616)`. -/
def tailBranch87370 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39993822616) tailBranch83785 tailBranch87369

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch87383 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31299945668) (Tr.node (17179869184, 30206324410) (Tr.node
    (17179869184, 29607162509) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504430493) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29961103830) (Tr.node (17179869184,
    29476367771) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29550350644) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30598003698) (Tr.node (17179869184,
    29751671427) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524331835) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30073709385) (Tr.node (17179869184, 29500664883) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29562482144) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39993471332)`. -/
def tailBranch87384 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39993471332) tailBranch83799 tailBranch87383

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch87397 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31281773356) (Tr.node (17179869184, 30205146637) (Tr.node
    (17179869184, 29607157350) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504412233) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29960726222) (Tr.node (17179869184,
    29476344045) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29550270677) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30597340474) (Tr.node (17179869184,
    29751033137) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524331833) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30072785746) (Tr.node (17179869184, 29500596196) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29562327967) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39993122096)`. -/
def tailBranch87398 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39993122096) tailBranch83813 tailBranch87397

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch87411 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31263627592) (Tr.node (17179869184, 30203969553) (Tr.node
    (17179869184, 29607152193) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504393976) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29960348752) (Tr.node (17179869184,
    29476320323) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29550190726) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30596677804) (Tr.node (17179869184,
    29750395043) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524331831) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30071862524) (Tr.node (17179869184, 29500527520) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29562173827) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39992774885)`. -/
def tailBranch87412 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39992774885) tailBranch83827 tailBranch87411

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch87425 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31248948902) (Tr.node (17179869184, 30202547282) (Tr.node
    (17179869184, 29607147037) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504375722) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29960034166) (Tr.node (17179869184,
    29476292258) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29550097211) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30596015688) (Tr.node (17179869184,
    29749821366) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524331494) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30071074430) (Tr.node (17179869184, 29500450660) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29562040448) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39985154378)`. -/
def tailBranch87426 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39985154378) tailBranch83841 tailBranch87425

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch87439 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31234291593) (Tr.node (17179869184, 30201125843) (Tr.node
    (17179869184, 29607145540) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504352514) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29959776699) (Tr.node (17179869184,
    29476259486) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29550017291) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30595619531) (Tr.node (17179869184,
    29749308642) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524330038) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30070410670) (Tr.node (17179869184, 29500373813) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29561926322) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39948286605)`. -/
def tailBranch87440 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39948286605) tailBranch83855 tailBranch87439

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch87453 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31222716910) (Tr.node (17179869184, 30199950549) (Tr.node
    (17179869184, 29607140388) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504334266) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29959570597) (Tr.node (17179869184,
    29476226719) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29549949894) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30595421131) (Tr.node (17179869184,
    29748735338) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524329701) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30069747209) (Tr.node (17179869184, 29500305167) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29561793011) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39911628905)`. -/
def tailBranch87454 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39911628905) tailBranch83869 tailBranch87453

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch87467 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31211159038) (Tr.node (17179869184, 30198775942) (Tr.node
    (17179869184, 29607135237) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504316021) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29959364571) (Tr.node (17179869184,
    29476193956) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29549882512) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30595222896) (Tr.node (17179869184,
    29748162210) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524329364) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30069084046) (Tr.node (17179869184, 29500236532) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29561659731) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39875178899)`. -/
def tailBranch87468 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39875178899) tailBranch83883 tailBranch87467

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch87481 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31202305316) (Tr.node (17179869184, 30197823596) (Tr.node
    (17179869184, 29607124247) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504292827) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29959107425) (Tr.node (17179869184,
    29476156127) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29549802647) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30594828113) (Tr.node (17179869184,
    29747589258) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524329362) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30068421181) (Tr.node (17179869184, 29500167908) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29561505796) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39867422529)`. -/
def tailBranch87482 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39867422529) tailBranch83897 tailBranch87481

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch87495 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31195789645) (Tr.node (17179869184, 30197070004) (Tr.node
    (17179869184, 29607113260) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504264094) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29958850373) (Tr.node (17179869184,
    29476123373) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29549709247) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30594630072) (Tr.node (17179869184,
    29747016483) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524328912) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30067635089) (Tr.node (17179869184, 29500091113) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29561372574) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39867236843)`. -/
def tailBranch87496 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39867236843) tailBranch83911 tailBranch87495

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch87509 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31186965145) (Tr.node (17179869184, 30196316851) (Tr.node
    (17179869184, 29607108110) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504240907) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29958536629) (Tr.node (17179869184,
    29476095328) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29549629413) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30594561417) (Tr.node (17179869184,
    29746504475) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524328910) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30066715394) (Tr.node (17179869184, 29500005691) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29561239383) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39859665570)`. -/
def tailBranch87510 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39859665570) tailBranch83925 tailBranch87509

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch87523 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31178153388) (Tr.node (17179869184, 30195564136) (Tr.node
    (17179869184, 29607102963) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504217724) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29958222999) (Tr.node (17179869184,
    29476067288) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29549549596) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30594492818) (Tr.node (17179869184,
    29745992625) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524328908) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30065796113) (Tr.node (17179869184, 29499920283) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29561106223) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39852136244)`. -/
def tailBranch87524 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39852136244) tailBranch83939 tailBranch87523

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch87537 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31169354337) (Tr.node (17179869184, 30194986355) (Tr.node
    (17179869184, 29607091988) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504199491) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29957847127) (Tr.node (17179869184,
    29476034550) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29549482272) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30594486506) (Tr.node (17179869184,
    29745538067) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524328906) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30064733015) (Tr.node (17179869184, 29499834888) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29560952447) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39817736109)`. -/
def tailBranch87538 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39817736109) tailBranch83953 tailBranch87537

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch87551 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31162866971) (Tr.node (17179869184, 30194560242) (Tr.node
    (17179869184, 29607073010) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504181260) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29957403432) (Tr.node (17179869184,
    29475996753) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29549426372) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30594480199) (Tr.node (17179869184,
    29745026549) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524328456) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30063814495) (Tr.node (17179869184, 29499758138) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29560819344) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39737595750)`. -/
def tailBranch87552 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39737595750) tailBranch83967 tailBranch87551

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch87565 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31158334557) (Tr.node (17179869184, 30194134377) (Tr.node
    (17179869184, 29607043860) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504158091) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29957027810) (Tr.node (17179869184,
    29475964024) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29549359078) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30594469689) (Tr.node (17179869184,
    29744454749) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524326779) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30062752417) (Tr.node (17179869184, 29499681400) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29560705415) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39703372985)`. -/
def tailBranch87566 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39703372985) tailBranch83981 tailBranch87565

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch87579 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31153808650) (Tr.node (17179869184, 30193708760) (Tr.node
    (17179869184, 29607014717) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504134926) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29956652325) (Tr.node (17179869184,
    29475931300) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29549291798) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30594459188) (Tr.node (17179869184,
    29743883125) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524325102) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30061690815) (Tr.node (17179869184, 29499604674) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29560591512) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39669335710)`. -/
def tailBranch87580 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39669335710) tailBranch83995 tailBranch87579

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch87593 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31150879658) (Tr.node (17179869184, 30193132604) (Tr.node
    (17179869184, 29606973239) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504116704) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29956276976) (Tr.node (17179869184,
    29475893520) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29549235930) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30594452944) (Tr.node (17179869184,
    29743372042) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524324653) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30060773405) (Tr.node (17179869184, 29499519337) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29560495276) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39661549026)`. -/
def tailBranch87594 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39661549026) tailBranch84009 tailBranch87593

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch87607 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31149198404) (Tr.node (17179869184, 30192707400) (Tr.node
    (17179869184, 29606944109) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504093548) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29955963902) (Tr.node (17179869184,
    29475850325) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29549168680) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30594446705) (Tr.node (17179869184,
    29742861116) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524322977) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30059712819) (Tr.node (17179869184, 29499442634) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29560415212) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39628064923)`. -/
def tailBranch87608 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39628064923) tailBranch84023 tailBranch87607

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch87621 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31148418680) (Tr.node (17179869184, 30192132006) (Tr.node
    (17179869184, 29606914986) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504070396) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29955707418) (Tr.node (17179869184,
    29475812557) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29549112832) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30594436291) (Tr.node (17179869184,
    29742407276) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524319296) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30058796168) (Tr.node (17179869184, 29499374102) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29560319025) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39620272119)`. -/
def tailBranch87622 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39620272119) tailBranch84037 tailBranch87621

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch87635 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31147640070) (Tr.node (17179869184, 30191556947) (Tr.node
    (17179869184, 29606885871) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504047247) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29955451027) (Tr.node (17179869184,
    29475774793) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29549056996) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30594425886) (Tr.node (17179869184,
    29741953575) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524315616) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30057879927) (Tr.node (17179869184, 29499305580) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29560222861) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39612520656)`. -/
def tailBranch87636 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39612520656) tailBranch84051 tailBranch87635

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch87649 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31145969047) (Tr.node (17179869184, 30190982220) (Tr.node
    (17179869184, 29606856764) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504029035) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29955138337) (Tr.node (17179869184,
    29475737036) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29549001172) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30594419709) (Tr.node (17179869184,
    29741443155) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524309156) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30057096897) (Tr.node (17179869184, 29499244765) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29560142845) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39604810097)`. -/
def tailBranch87650 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39604810097) tailBranch84065 tailBranch87649

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch87663 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31144300402) (Tr.node (17179869184, 30190557760) (Tr.node
    (17179869184, 29606837808) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504015165) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29954825762) (Tr.node (17179869184,
    29475704336) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548933986) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30594409351) (Tr.node (17179869184,
    29740989716) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524302696) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30056436515) (Tr.node (17179869184, 29499191194) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29560077489) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39572561351)`. -/
def tailBranch87664 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39572561351) tailBranch84079 tailBranch87663

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch87677 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31143523055) (Tr.node (17179869184, 30190260704) (Tr.node
    (17179869184, 29606818857) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504001298) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29954451396) (Tr.node (17179869184,
    29475676329) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548878182) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30594399001) (Tr.node (17179869184,
    29740479627) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524299018) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30055888244) (Tr.node (17179869184, 29499130400) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29560025305) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39499450992)`. -/
def tailBranch87678 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39499450992) tailBranch84093 tailBranch87677

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch87691 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31142746812) (Tr.node (17179869184, 30189963820) (Tr.node
    (17179869184, 29606799911) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503987434) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29954077167) (Tr.node (17179869184,
    29475648326) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548822390) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30594388660) (Tr.node (17179869184,
    29739969694) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524295340) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30055340218) (Tr.node (17179869184, 29499069614) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29559973132) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39426720428)`. -/
def tailBranch87692 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39426720428) tailBranch84107 tailBranch87691

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch87705 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31141088249) (Tr.node (17179869184, 30189540256) (Tr.node
    (17179869184, 29606788936) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503973571) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29953635680) (Tr.node (17179869184,
    29475620328) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548776917) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30594382574) (Tr.node (17179869184,
    29739399853) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524293664) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30054792436) (Tr.node (17179869184, 29499001153) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29559907829) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39297944429)`. -/
def tailBranch87706 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39297944429) tailBranch84121 tailBranch87705

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch87719 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31140313188) (Tr.node (17179869184, 30188967748) (Tr.node
    (17179869184, 29606783767) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503963457) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29953194354) (Tr.node (17179869184,
    29475592333) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548731453) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30594372280) (Tr.node (17179869184,
    29738890215) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524293212) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30054346082) (Tr.node (17179869184, 29498940386) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29559827928) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39225713605)`. -/
def tailBranch87720 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39225713605) tailBranch84135 tailBranch87719

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch87733 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31140088464) (Tr.node (17179869184, 30188544593) (Tr.node
    (17179869184, 29606772800) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503956499) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29952680323) (Tr.node (17179869184,
    29475559660) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548675701) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30594293519) (Tr.node (17179869184,
    29738380732) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524293210) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30053990704) (Tr.node (17179869184, 29498886852) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29559762651) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39098580488)`. -/
def tailBranch87734 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39098580488) tailBranch84149 tailBranch87733

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch87747 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31139864057) (Tr.node (17179869184, 30188121683) (Tr.node
    (17179869184, 29606761835) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503949543) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29952166479) (Tr.node (17179869184,
    29475526992) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548619960) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30594214823) (Tr.node (17179869184,
    29737871406) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524293207) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30053635483) (Tr.node (17179869184, 29498833326) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29559697390) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 38972094362)`. -/
def tailBranch87748 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 38972094362) tailBranch84163 tailBranch87747

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch87761 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31139094279) (Tr.node (17179869184, 30187550351) (Tr.node
    (17179869184, 29606756668) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503945153) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29951725582) (Tr.node (17179869184,
    29475489287) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548564230) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30594204495) (Tr.node (17179869184,
    29737302319) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524292879) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30053189811) (Tr.node (17179869184, 29498786571) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29559632144) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 38776825810)`. -/
def tailBranch87762 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 38776825810) tailBranch84177 tailBranch87761

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch87775 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31137456171) (Tr.node (17179869184, 30186979347) (Tr.node
    (17179869184, 29606745712) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503938199) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29951212138) (Tr.node (17179869184,
    29475446185) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548508513) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30594198569) (Tr.node (17179869184,
    29736670197) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524291451) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30052643532) (Tr.node (17179869184, 29498746127) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29559552328) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 38582540984)`. -/
def tailBranch87776 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 38582540984) tailBranch84191 tailBranch87775

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch87789 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31135820364) (Tr.node (17179869184, 30186557010) (Tr.node
    (17179869184, 29606726820) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503931247) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29950771535) (Tr.node (17179869184,
    29475397328) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548463088) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30594133397) (Tr.node (17179869184,
    29736101439) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524290022) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30052198213) (Tr.node (17179869184, 29498699388) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29559487109) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 38306383649)`. -/
def tailBranch87790 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 38306383649) tailBranch84205 tailBranch87789

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch87803 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31134186854) (Tr.node (17179869184, 30186134916) (Tr.node
    (17179869184, 29606707933) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503924296) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29950331092) (Tr.node (17179869184,
    29475348478) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548417672) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30594068277) (Tr.node (17179869184,
    29735532855) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524288594) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30051753093) (Tr.node (17179869184, 29498652656) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29559421905) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 38031603663)`. -/
def tailBranch87804 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 38031603663) tailBranch84219 tailBranch87803

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch87817 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31133418427) (Tr.node (17179869184, 30185713065) (Tr.node
    (17179869184, 29606696981) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503914198) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29949957825) (Tr.node (17179869184,
    29475293516) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548381492) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30594003211) (Tr.node (17179869184,
    29734901353) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524285295) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30051207637) (Tr.node (17179869184, 29498605932) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29559342153) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37839467127)`. -/
def tailBranch87818 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37839467127) tailBranch84233 tailBranch87817

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch87831 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31133191629) (Tr.node (17179869184, 30185143650) (Tr.node
    (17179869184, 29606678106) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503900367) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29949646138) (Tr.node (17179869184,
    29475238562) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548336098) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30593997237) (Tr.node (17179869184,
    29734203672) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524283868) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30050662423) (Tr.node (17179869184, 29498552463) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29559246395) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37714633271)`. -/
def tailBranch87832 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37714633271) tailBranch84247 tailBranch87831

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch87845 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31132426328) (Tr.node (17179869184, 30184722205) (Tr.node
    (17179869184, 29606667159) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503890271) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29949334564) (Tr.node (17179869184,
    29475183616) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548280449) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30593987194) (Tr.node (17179869184,
    29733506204) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524283539) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30050217811) (Tr.node (17179869184, 29498505753) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29559166676) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37642198939)`. -/
def tailBranch87846 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37642198939) tailBranch84261 tailBranch87845

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch87859 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31131662095) (Tr.node (17179869184, 30184301002) (Tr.node
    (17179869184, 29606656214) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503880177) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29949023102) (Tr.node (17179869184,
    29475128678) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548224812) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30593977158) (Tr.node (17179869184,
    29732808948) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524283210) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30049773396) (Tr.node (17179869184, 29498459049) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29559086976) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37570118810)`. -/
def tailBranch87860 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37570118810) tailBranch84275 tailBranch87859

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch87873 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31131435188) (Tr.node (17179869184, 30183732751) (Tr.node
    (17179869184, 29606645272) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503866355) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29948650445) (Tr.node (17179869184,
    29475079861) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548179442) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30593971244) (Tr.node (17179869184,
    29732042347) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524282881) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30049229002) (Tr.node (17179869184, 29498418643) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558991293) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37535624757)`. -/
def tailBranch87874 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37535624757) tailBranch84289 tailBranch87873

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch87887 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31131428852) (Tr.node (17179869184, 30182995681) (Tr.node
    (17179869184, 29606626425) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503848222) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29948211158) (Tr.node (17179869184,
    29475024939) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548143289) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30593961253) (Tr.node (17179869184,
    29731345497) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524281455) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30048684848) (Tr.node (17179869184, 29498378244) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558895632) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37524855622)`. -/
def tailBranch87888 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37524855622) tailBranch84303 tailBranch87887

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch87901 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31131203099) (Tr.node (17179869184, 30182068099) (Tr.node
    (17179869184, 29606615487) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503834404) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29947699819) (Tr.node (17179869184,
    29474963557) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548107143) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30593955371) (Tr.node (17179869184,
    29730579385) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524278163) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30048240941) (Tr.node (17179869184, 29498331565) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558815980) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37514138387)`. -/
def tailBranch87902 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37514138387) tailBranch84317 tailBranch87901

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch87915 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130977659) (Tr.node (17179869184, 30181141049) (Tr.node
    (17179869184, 29606604552) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503820588) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29947188664) (Tr.node (17179869184,
    29474902184) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548071005) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30593949493) (Tr.node (17179869184,
    29729813506) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524274872) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30047797230) (Tr.node (17179869184, 29498284893) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558736347) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37503472554)`. -/
def tailBranch87916 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37503472554) tailBranch84331 tailBranch87915

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch87929 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130971174) (Tr.node (17179869184, 30180405040) (Tr.node
    (17179869184, 29606585724) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503806775) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29946600102) (Tr.node (17179869184,
    29474847285) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548043029) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30593943620) (Tr.node (17179869184,
    29728975175) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524271581) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30047253893) (Tr.node (17179869184, 29498231492) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558671244) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37502930838)`. -/
def tailBranch87930 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37502930838) tailBranch84345 tailBranch87929

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch87943 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130964698) (Tr.node (17179869184, 30179669453) (Tr.node
    (17179869184, 29606556877) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503796688) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29945928740) (Tr.node (17179869184,
    29474798498) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548006907) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30593933748) (Tr.node (17179869184,
    29728209741) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524265657) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30046600950) (Tr.node (17179869184, 29498178099) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558619203) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37499798650)`. -/
def tailBranch87944 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37499798650) tailBranch84359 tailBranch87943

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch87957 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130867420) (Tr.node (17179869184, 30178744224) (Tr.node
    (17179869184, 29606538057) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503789742) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29945340574) (Tr.node (17179869184,
    29474749718) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29547961606) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30593927906) (Tr.node (17179869184,
    29727444541) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524256333) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30045948297) (Tr.node (17179869184, 29498117530) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558578759) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37499279262)`. -/
def tailBranch87958 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37499279262) tailBranch84373 tailBranch87957

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch87971 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130770276) (Tr.node (17179869184, 30177819525) (Tr.node
    (17179869184, 29606519242) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503782796) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29944752620) (Tr.node (17179869184,
    29474700945) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29547916313) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30593922069) (Tr.node (17179869184,
    29726679574) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524247011) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30045295932) (Tr.node (17179869184, 29498056970) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558538325) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37498762318)`. -/
def tailBranch87972 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37498762318) tailBranch84387 tailBranch87971

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch87985 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130673266) (Tr.node (17179869184, 30176683962) (Tr.node
    (17179869184, 29606490424) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503778406) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29944242252) (Tr.node (17179869184,
    29474646081) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29547860811) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30593858719) (Tr.node (17179869184,
    29725914839) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524241089) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30044753417) (Tr.node (17179869184, 29497988785) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558508018) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37495755268)`. -/
def tailBranch87986 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37495755268) tailBranch84401 tailBranch87985

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch87999 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130576390) (Tr.node (17179869184, 30175549048) (Tr.node
    (17179869184, 29606461614) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503775987) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29943654750) (Tr.node (17179869184,
    29474597321) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29547794068) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30593852870) (Tr.node (17179869184,
    29725219520) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524231771) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30044101680) (Tr.node (17179869184, 29497920611) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558467604) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37478414075)`. -/
def tailBranch88000 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37478414075) tailBranch84415 tailBranch87999

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88013 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130570299) (Tr.node (17179869184, 30174625704) (Tr.node
    (17179869184, 29606442809) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503771599) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29943067461) (Tr.node (17179869184,
    29474542473) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29547738587) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30593789692) (Tr.node (17179869184,
    29724455272) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524225851) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30043330820) (Tr.node (17179869184, 29497844365) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558427200) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37435224331)`. -/
def tailBranch88014 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37435224331) tailBranch84429 tailBranch88013

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88027 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130564217) (Tr.node (17179869184, 30173702887) (Tr.node
    (17179869184, 29606424009) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503767212) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29942480383) (Tr.node (17179869184,
    29474487634) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29547683117) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30593726566) (Tr.node (17179869184,
    29723691257) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524219933) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30042560300) (Tr.node (17179869184, 29497768132) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558386805) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37392234079)`. -/
def tailBranch88028 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37392234079) tailBranch84443 tailBranch88027

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50691691336)`. -/
def tailBranch88029 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50691691336) tailBranch88028 tailBranch86236

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88041 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130558143) (Tr.node (17179869184, 30172570167) (Tr.node
    (17179869184, 29606395227) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503764793) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29941810928) (Tr.node (17179869184,
    29474426353) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29547627659) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30593720688) (Tr.node (17179869184,
    29722996531) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524214015) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30041909325) (Tr.node (17179869184, 29497683380) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558356520) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37312568161)`. -/
def tailBranch88042 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37312568161) tailBranch84457 tailBranch88041

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50690294537)`. -/
def tailBranch88043 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50690294537) tailBranch88042 tailBranch86250

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88055 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130342318) (Tr.node (17179869184, 30171648288) (Tr.node
    (17179869184, 29606376434) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503762375) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29941053755) (Tr.node (17179869184,
    29474358275) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29547582411) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30593714815) (Tr.node (17179869184,
    29722233001) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524210725) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30041367731) (Tr.node (17179869184, 29497607169) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558316146) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37185493764)`. -/
def tailBranch88056 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37185493764) tailBranch84471 tailBranch88055

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50688913173)`. -/
def tailBranch88057 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50688913173) tailBranch88056 tailBranch86264

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88069 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130336178) (Tr.node (17179869184, 30170726934) (Tr.node
    (17179869184, 29606347671) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503761343) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29940384751) (Tr.node (17179869184,
    29474290206) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29547526978) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30593705318) (Tr.node (17179869184,
    29721397465) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524204810) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30040925381) (Tr.node (17179869184, 29497530970) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558285873) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37000576351)`. -/
def tailBranch88070 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37000576351) tailBranch84485 tailBranch88069

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50631215612)`. -/
def tailBranch88071 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50631215612) tailBranch88070 tailBranch86278

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88083 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130330046) (Tr.node (17179869184, 30169806104) (Tr.node
    (17179869184, 29606318915) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503760312) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29939715988) (Tr.node (17179869184,
    29474222147) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29547471556) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30593695829) (Tr.node (17179869184,
    29720562182) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524198896) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30040483227) (Tr.node (17179869184, 29497454783) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558255606) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 36816497568)`. -/
def tailBranch88084 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 36816497568) tailBranch84499 tailBranch88083

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50574141820)`. -/
def tailBranch88085 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50574141820) tailBranch88084 tailBranch86292

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88097 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130116079) (Tr.node (17179869184, 30169073802) (Tr.node
    (17179869184, 29606300133) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503757895) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29939047465) (Tr.node (17179869184,
    29474154099) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29547404927) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30593690012) (Tr.node (17179869184,
    29719651741) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524192983) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30040130131) (Tr.node (17179869184, 29497370090) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558233981) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 36565069206)`. -/
def tailBranch88098 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 36565069206) tailBranch84513 tailBranch88097

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50318197363)`. -/
def tailBranch88099 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50318197363) tailBranch88098 tailBranch86306

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88111 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130109882) (Tr.node (17179869184, 30168154133) (Tr.node
    (17179869184, 29606271395) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503753515) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29938291479) (Tr.node (17179869184,
    29474078903) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29547349526) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30593627679) (Tr.node (17179869184,
    29718741577) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524183685) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30039856023) (Tr.node (17179869184, 29497276442) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558203730) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 36382363349)`. -/
def tailBranch88112 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 36382363349) tailBranch84527 tailBranch88111

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 49729520818)`. -/
def tailBranch88113 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 49729520818) tailBranch88112 tailBranch86320

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88125 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130103693) (Tr.node (17179869184, 30167026027) (Tr.node
    (17179869184, 29606242665) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503746592) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29937535764) (Tr.node (17179869184,
    29474010873) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29547304315) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30593621851) (Tr.node (17179869184,
    29717753113) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524177774) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30039503274) (Tr.node (17179869184, 29497173393) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558182113) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 36256965421)`. -/
def tailBranch88126 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 36256965421) tailBranch84541 tailBranch88125

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 48682784597)`. -/
def tailBranch88127 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 48682784597) tailBranch88126 tailBranch86334

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88139 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130097512) (Tr.node (17179869184, 30165898562) (Tr.node
    (17179869184, 29606213942) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503739670) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29936780320) (Tr.node (17179869184,
    29473942853) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29547259113) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30593616027) (Tr.node (17179869184,
    29716764950) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524171863) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30039150681) (Tr.node (17179869184, 29497070361) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558160500) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 36132126061)`. -/
def tailBranch88140 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 36132126061) tailBranch84555 tailBranch88139

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 47646895579)`. -/
def tailBranch88141 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 47646895579) tailBranch88140 tailBranch86348

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88153 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130005929) (Tr.node (17179869184, 30164980234) (Tr.node
    (17179869184, 29606195172) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503735291) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29936112666) (Tr.node (17179869184,
    29473881636) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29547213920) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30593553982) (Tr.node (17179869184,
    29715855567) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524162572) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30038876870) (Tr.node (17179869184, 29496957485) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558146068) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 36007840313)`. -/
def tailBranch88154 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 36007840313) tailBranch84569 tailBranch88153

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 47068293000)`. -/
def tailBranch88155 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 47068293000) tailBranch88154 tailBranch86362

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88167 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31129914470) (Tr.node (17179869184, 30164249407) (Tr.node
    (17179869184, 29606184242) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503732875) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29935357797) (Tr.node (17179869184,
    29473826861) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29547158572) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30593491986) (Tr.node (17179869184,
    29715021647) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524153282) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30038671836) (Tr.node (17179869184, 29496844626) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558137368) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35829168689)`. -/
def tailBranch88168 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35829168689) tailBranch84583 tailBranch88167

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 46495564660)`. -/
def tailBranch88169 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 46495564660) tailBranch88168 tailBranch86376

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88181 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31129908475) (Tr.node (17179869184, 30163684518) (Tr.node
    (17179869184, 29606179043) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503730460) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29934690591) (Tr.node (17179869184,
    29473765662) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29547092044) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30593430040) (Tr.node (17179869184,
    29714259880) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524147374) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30038466893) (Tr.node (17179869184, 29496741639) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558122943) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35705756599)`. -/
def tailBranch88182 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35705756599) tailBranch84597 tailBranch88181

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45928592482)`. -/
def tailBranch88183 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45928592482) tailBranch88182 tailBranch86390

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88195 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31129902488) (Tr.node (17179869184, 30163119949) (Tr.node
    (17179869184, 29606173845) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503728044) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29934023625) (Tr.node (17179869184,
    29473704472) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29547025530) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30593368144) (Tr.node (17179869184,
    29713498344) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524141467) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30038262040) (Tr.node (17179869184, 29496638669) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558108522) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35582884607)`. -/
def tailBranch88196 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35582884607) tailBranch84611 tailBranch88195

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45367261911)`. -/
def tailBranch88197 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45367261911) tailBranch88196 tailBranch86404

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88209 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31129695072) (Tr.node (17179869184, 30162699669) (Tr.node
    (17179869184, 29606162927) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503727012) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29933269632) (Tr.node (17179869184,
    29473643291) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29546946819) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30593362259) (Tr.node (17179869184,
    29712805614) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524132184) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30038057277) (Tr.node (17179869184, 29496525866) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558094104) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35504360313)`. -/
def tailBranch88210 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35504360313) tailBranch84625 tailBranch88209

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45108774239)`. -/
def tailBranch88211 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45108774239) tailBranch88210 tailBranch86418

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88223 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31129002071) (Tr.node (17179869184, 30162402297) (Tr.node
    (17179869184, 29606157731) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503726783) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29932515910) (Tr.node (17179869184,
    29473575336) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29546880331) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30593353216) (Tr.node (17179869184,
    29712178394) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524122903) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30037911166) (Tr.node (17179869184, 29496422926) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558085409) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35460041032)`. -/
def tailBranch88224 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35460041032) tailBranch84639 tailBranch88223

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45034626924)`. -/
def tailBranch88225 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45034626924) tailBranch88224 tailBranch86432

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88237 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31127541622) (Tr.node (17179869184, 30161982568) (Tr.node
    (17179869184, 29606146821) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503726779) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29931669961) (Tr.node (17179869184,
    29473514172) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29546801655) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30593282128) (Tr.node (17179869184,
    29711551365) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524116998) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30037706610) (Tr.node (17179869184, 29496320003) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558071000) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35440040791)`. -/
def tailBranch88238 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35440040791) tailBranch84653 tailBranch88237

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45032967219)`. -/
def tailBranch88239 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45032967219) tailBranch88238 tailBranch86446

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88251 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31126083136) (Tr.node (17179869184, 30161563077) (Tr.node
    (17179869184, 29606135914) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503726776) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29930824316) (Tr.node (17179869184,
    29473453016) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29546722995) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30593211097) (Tr.node (17179869184,
    29710924525) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524111095) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30037502144) (Tr.node (17179869184, 29496217095) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558056593) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35420126572)`. -/
def tailBranch88252 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35420126572) tailBranch84667 tailBranch88251

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45031323397)`. -/
def tailBranch88253 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45031323397) tailBranch88252 tailBranch86460

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88265 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31125391244) (Tr.node (17179869184, 30161266082) (Tr.node
    (17179869184, 29606130719) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503726547) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29929978973) (Tr.node (17179869184,
    29473391870) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29546631136) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30593019629) (Tr.node (17179869184,
    29710232694) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524101820) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30037356179) (Tr.node (17179869184, 29496123590) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558042190) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35414789905)`. -/
def tailBranch88266 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35414789905) tailBranch84681 tailBranch88265

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44997704789)`. -/
def tailBranch88267 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44997704789) tailBranch88266 tailBranch86474

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88279 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31125182461) (Tr.node (17179869184, 30161070384) (Tr.node
    (17179869184, 29606119819) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503726544) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29929036295) (Tr.node (17179869184,
    29473337151) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29546539295) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30592948638) (Tr.node (17179869184,
    29709472709) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524088417) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30037258840) (Tr.node (17179869184, 29496020716) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558020648) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35409475997)`. -/
def tailBranch88280 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35409475997) tailBranch84695 tailBranch88279

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44996256144)`. -/
def tailBranch88281 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44996256144) tailBranch88280 tailBranch86488

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88293 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31124973956) (Tr.node (17179869184, 30160773788) (Tr.node
    (17179869184, 29606101128) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503726189) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29927991057) (Tr.node (17179869184,
    29473288501) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29546433243) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30592939502) (Tr.node (17179869184,
    29708781276) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524075016) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30037113025) (Tr.node (17179869184, 29495908029) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558006250) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35389976171)`. -/
def tailBranch88294 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35389976171) tailBranch84709 tailBranch88293

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44964004112)`. -/
def tailBranch88295 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44964004112) tailBranch88294 tailBranch86502

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88307 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31124765731) (Tr.node (17179869184, 30160477359) (Tr.node
    (17179869184, 29606082443) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503725834) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29926946192) (Tr.node (17179869184,
    29473239859) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29546327212) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30592930373) (Tr.node (17179869184,
    29708090053) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524061618) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30036967274) (Tr.node (17179869184, 29495795360) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557991855) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35370558798)`. -/
def tailBranch88308 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35370558798) tailBranch84723 tailBranch88307

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44932049338)`. -/
def tailBranch88309 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44932049338) tailBranch88308 tailBranch86516

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88321 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31124758684) (Tr.node (17179869184, 30160181097) (Tr.node
    (17179869184, 29606053889) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503724553) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29925793627) (Tr.node (17179869184,
    29473196925) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29546205961) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30592859695) (Tr.node (17179869184,
    29707330799) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524043340) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30036763394) (Tr.node (17179869184, 29495682709) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557983166) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35328489401)`. -/
def tailBranch88322 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35328489401) tailBranch84737 tailBranch88321

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44780367088)`. -/
def tailBranch88323 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44780367088) tailBranch88322 tailBranch86530

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88335 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31124751646) (Tr.node (17179869184, 30159985687) (Tr.node
    (17179869184, 29606025344) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503721770) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29924749471) (Tr.node (17179869184,
    29473153998) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29546068475) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30592669693) (Tr.node (17179869184,
    29706639973) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524019428) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30036559603) (Tr.node (17179869184, 29495579895) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557968780) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35309157917)`. -/
def tailBranch88336 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35309157917) tailBranch84751 tailBranch88335

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44424736831)`. -/
def tailBranch88337 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44424736831) tailBranch88336 tailBranch86544

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88349 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31124545152) (Tr.node (17179869184, 30159790387) (Tr.node
    (17179869184, 29605984859) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503716910) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29923705688) (Tr.node (17179869184,
    29473105378) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29545913743) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30592302869) (Tr.node (17179869184,
    29706014305) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29523989129) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30036413996) (Tr.node (17179869184, 29495486466) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557954397) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35303752979)`. -/
def tailBranch88350 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35303752979) tailBranch84765 tailBranch88349

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44274327414)`. -/
def tailBranch88351 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44274327414) tailBranch88350 tailBranch86558

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88363 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31124338933) (Tr.node (17179869184, 30159595197) (Tr.node
    (17179869184, 29605944385) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503712051) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29922662278) (Tr.node (17179869184,
    29473056766) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29545759043) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30591936334) (Tr.node (17179869184,
    29705388825) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29523958835) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30036268454) (Tr.node (17179869184, 29495393052) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557940017) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35298370515)`. -/
def tailBranch88364 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35298370515) tailBranch84779 tailBranch88363

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44125254987)`. -/
def tailBranch88365 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44125254987) tailBranch88364 tailBranch86572

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88377 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31124331758) (Tr.node (17179869184, 30159299789) (Tr.node
    (17179869184, 29605903922) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503709269) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29921511478) (Tr.node (17179869184,
    29473008160) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29545586093) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30591746549) (Tr.node (17179869184,
    29704825204) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29523921404) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30036171260) (Tr.node (17179869184, 29495308569) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557918522) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35298293179)`. -/
def tailBranch88378 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35298293179) tailBranch84793 tailBranch88377

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 43783261201)`. -/
def tailBranch88379 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 43783261201) tailBranch88378 tailBranch86586

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88391 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31124126528) (Tr.node (17179869184, 30158883621) (Tr.node
    (17179869184, 29605875398) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503707987) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29920248110) (Tr.node (17179869184,
    29472965255) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29545413179) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30591675722) (Tr.node (17179869184,
    29704200121) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29523891120) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30036112659) (Tr.node (17179869184, 29495215186) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557897032) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35298216161)`. -/
def tailBranch88392 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35298216161) tailBranch84807 tailBranch88391

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 43174824277)`. -/
def tailBranch88393 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 43174824277) tailBranch88392 tailBranch86600

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88405 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31124119289) (Tr.node (17179869184, 30158588483) (Tr.node
    (17179869184, 29605856725) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503706706) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29918867011) (Tr.node (17179869184,
    29472916664) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29545240300) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30591486353) (Tr.node (17179869184,
    29703510437) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29523853704) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30036015569) (Tr.node (17179869184, 29495130728) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557867009) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35298139460)`. -/
def tailBranch88406 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35298139460) tailBranch84821 tailBranch88405

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 42836764224)`. -/
def tailBranch88407 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 42836764224) tailBranch88406 tailBranch86614

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88419 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31124112060) (Tr.node (17179869184, 30158293511) (Tr.node
    (17179869184, 29605838058) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503705425) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29917486403) (Tr.node (17179869184,
    29472868081) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29545067457) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30591297133) (Tr.node (17179869184,
    29702820961) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29523816295) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30035918522) (Tr.node (17179869184, 29495046283) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557836994) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35298063073)`. -/
def tailBranch88420 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35298063073) tailBranch84835 tailBranch88419

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 42501606009)`. -/
def tailBranch88421 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 42501606009) tailBranch88420 tailBranch86628

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88433 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31123908520) (Tr.node (17179869184, 30158098617) (Tr.node
    (17179869184, 29605827156) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503704144) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29916224305) (Tr.node (17179869184,
    29472825193) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29544875379) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30591108062) (Tr.node (17179869184,
    29702063790) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29523786026) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30035859967) (Tr.node (17179869184, 29494952947) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557815515) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35297986997)`. -/
def tailBranch88434 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35297986997) tailBranch84849 tailBranch88433

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 42169300240)`. -/
def tailBranch88435 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 42169300240) tailBranch88434 tailBranch86642

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88447 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31123901227) (Tr.node (17179869184, 30157903832) (Tr.node
    (17179869184, 29605808501) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503703788) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29914844725) (Tr.node (17179869184,
    29472787645) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29544702603) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30591037246) (Tr.node (17179869184,
    29701235799) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29523748632) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30035830212) (Tr.node (17179869184, 29494859625) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557785515) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35295096646)`. -/
def tailBranch88448 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35295096646) tailBranch84863 tailBranch88447

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 42020150900)`. -/
def tailBranch88449 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 42020150900) tailBranch88448 tailBranch86656

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88461 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31123698656) (Tr.node (17179869184, 30157609479) (Tr.node
    (17179869184, 29605797603) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503702508) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29913583484) (Tr.node (17179869184,
    29472750102) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29544510609) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30590848587) (Tr.node (17179869184,
    29700479064) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29523703366) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30035800470) (Tr.node (17179869184, 29494756972) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557764044) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35295025506)`. -/
def tailBranch88462 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35295025506) tailBranch84877 tailBranch88461

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41980504147)`. -/
def tailBranch88463 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41980504147) tailBranch88462 tailBranch86670

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88475 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31123496351) (Tr.node (17179869184, 30157315292) (Tr.node
    (17179869184, 29605786708) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503701228) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29912322692) (Tr.node (17179869184,
    29472712565) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29544318653) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30590660077) (Tr.node (17179869184,
    29699722556) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29523658108) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30035770741) (Tr.node (17179869184, 29494654336) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557742578) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35294954652)`. -/
def tailBranch88476 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35294954652) tailBranch84891 tailBranch88475

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41941186417)`. -/
def tailBranch88477 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41941186417) tailBranch88476 tailBranch86684

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88489 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31122835720) (Tr.node (17179869184, 30157120734) (Tr.node
    (17179869184, 29605768071) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503698452) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29911062350) (Tr.node (17179869184,
    29472680008) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29544106483) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30590297733) (Tr.node (17179869184,
    29698966276) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29523620733) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30035760114) (Tr.node (17179869184, 29494561055) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557712603) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35290090666)`. -/
def tailBranch88490 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35290090666) tailBranch84905 tailBranch88489

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41902192292)`. -/
def tailBranch88491 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41902192292) tailBranch88490 tailBranch86698

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88503 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31121455452) (Tr.node (17179869184, 30156826937) (Tr.node
    (17179869184, 29605749440) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503693608) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29909684861) (Tr.node (17179869184,
    29472642483) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29543914602) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30589935674) (Tr.node (17179869184,
    29698277925) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29523575493) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30035758970) (Tr.node (17179869184, 29494458452) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557672707) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35285246096)`. -/
def tailBranch88504 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35285246096) tailBranch84919 tailBranch88503

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41901868767)`. -/
def tailBranch88505 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41901868767) tailBranch88504 tailBranch86712

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88517 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31120795780) (Tr.node (17179869184, 30156413668) (Tr.node
    (17179869184, 29605721014) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503686126) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29908425374) (Tr.node (17179869184,
    29472599637) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29543702523) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30589573898) (Tr.node (17179869184,
    29697654270) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29523521643) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30035757827) (Tr.node (17179869184, 29494365199) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557632821) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35285167704)`. -/
def tailBranch88518 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35285167704) tailBranch84933 tailBranch88517

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41876718170)`. -/
def tailBranch88519 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41876718170) tailBranch88518 tailBranch86726

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88531 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31120136971) (Tr.node (17179869184, 30156000630) (Tr.node
    (17179869184, 29605692595) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503678645) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29907166335) (Tr.node (17179869184,
    29472556798) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29543490488) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30589212406) (Tr.node (17179869184,
    29697030802) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29523467802) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30035756685) (Tr.node (17179869184, 29494271960) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557592943) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35285089622)`. -/
def tailBranch88532 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35285089622) tailBranch84947 tailBranch88531

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41851769587)`. -/
def tailBranch88533 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41851769587) tailBranch88532 tailBranch86740

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88545 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31119479023) (Tr.node (17179869184, 30155448115) (Tr.node
    (17179869184, 29605673973) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503667957) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29906019857) (Tr.node (17179869184,
    29472513964) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29543298718) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30589024178) (Tr.node (17179869184,
    29696407521) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29523413972) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30035755437) (Tr.node (17179869184, 29494169408) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557541744) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35280368197)`. -/
def tailBranch88546 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35280368197) tailBranch84961 tailBranch88545

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41827019801)`. -/
def tailBranch88547 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41827019801) tailBranch88546 tailBranch86754

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88559 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31119275751) (Tr.node (17179869184, 30154736060) (Tr.node
    (17179869184, 29605645572) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503657271) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29904980595) (Tr.node (17179869184,
    29472465464) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29543086774) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30588836097) (Tr.node (17179869184,
    29695720058) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29523350791) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30035754298) (Tr.node (17179869184, 29494057103) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557490558) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35263953968)`. -/
def tailBranch88560 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35263953968) tailBranch84975 tailBranch88559

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41802465666)`. -/
def tailBranch88561 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41802465666) tailBranch88560 tailBranch86768

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35259237548)`. -/
def tailBranch88573 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35259237548) (Tr.node (17179869184, 31119267377) (Tr.node (17179869184,
    30154024402) (Tr.node (17179869184, 29605626958) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503646587) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29904043217) (Tr.node (17179869184, 29472410945) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29542853656) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30588764942) (Tr.node (17179869184, 29694965308) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29523287622) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30035753159) (Tr.node (17179869184, 29493944816) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29557450703) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88574 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch88573 tailBranch84989

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88575 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch86782 tailBranch88574

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35254539516)`. -/
def tailBranch88587 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35254539516) (Tr.node (17179869184, 31119259013) (Tr.node (17179869184,
    30153313142) (Tr.node (17179869184, 29605608349) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503635905) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29903106172) (Tr.node (17179869184, 29472356435) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29542620586) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30588693842) (Tr.node (17179869184, 29694210785) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29523224464) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30035752020) (Tr.node (17179869184, 29493832545) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29557410857) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88588 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch88587 tailBranch85003

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88589 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch86796 tailBranch88588

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35254441362)`. -/
def tailBranch88601 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35254441362) (Tr.node (17179869184, 31119057372) (Tr.node (17179869184,
    30152761609) (Tr.node (17179869184, 29605597460) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503621450) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29902169460) (Tr.node (17179869184, 29472307953) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29542408764) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30588683808) (Tr.node (17179869184, 29693523901) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29523151220) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30035741479) (Tr.node (17179869184, 29493730053) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29557380918) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88602 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch88601 tailBranch85017

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88603 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch86810 tailBranch88602

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35252110978)`. -/
def tailBranch88615 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35252110978) (Tr.node (17179869184, 31119048945) (Tr.node (17179869184,
    30152349376) (Tr.node (17179869184, 29605578863) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503610770) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29901329174) (Tr.node (17179869184, 29472265146) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29542217167) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30588612888) (Tr.node (17179869184, 29692837224) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29523067146) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30035712054) (Tr.node (17179869184, 29493636891) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29557341093) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88616 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch88615 tailBranch85031

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88617 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch86824 tailBranch88616

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35252017954)`. -/
def tailBranch88629 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35252017954) (Tr.node (17179869184, 31118978974) (Tr.node (17179869184,
    30152056080) (Tr.node (17179869184, 29605560271) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503603295) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29900393162) (Tr.node (17179869184, 29472216680) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29542005436) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30588602844) (Tr.node (17179869184, 29692214934) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29522993927) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30035654288) (Tr.node (17179869184, 29493552610) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29557289979) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88630 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch88629 tailBranch85045

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88631 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch86838 tailBranch88630

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35251925288)`. -/
def tailBranch88643 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35251925288) (Tr.node (17179869184, 31118909093) (Tr.node (17179869184,
    30151762947) (Tr.node (17179869184, 29605541683) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503595821) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29899457480) (Tr.node (17179869184, 29472168221) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29541793749) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30588592807) (Tr.node (17179869184, 29691592831) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29522920721) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30035596548) (Tr.node (17179869184, 29493468342) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29557238876) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88644 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch88643 tailBranch85059

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88645 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch86852 tailBranch88644

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35251832976)`. -/
def tailBranch88657 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35251832976) (Tr.node (17179869184, 31118900866) (Tr.node (17179869184,
    30151568355) (Tr.node (17179869184, 29605530801) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503590979) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29898421055) (Tr.node (17179869184, 29472113754) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29541582105) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30588522190) (Tr.node (17179869184, 29691031874) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29522857614) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30035567140) (Tr.node (17179869184, 29493392506) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29557175090) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88658 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch88657 tailBranch85073

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88659 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch86866 tailBranch88658

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35247420600)`. -/
def tailBranch88671 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35247420600) (Tr.node (17179869184, 31118892650) (Tr.node (17179869184,
    30151275608) (Tr.node (17179869184, 29605512225) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503583508) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29897278812) (Tr.node (17179869184, 29472052931) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29541390653) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30588336395) (Tr.node (17179869184, 29690410163) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29522794518) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30035556585) (Tr.node (17179869184, 29493324655) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29557124008) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88672 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch88671 tailBranch85087

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88673 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch86880 tailBranch88672

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35247324813)`. -/
def tailBranch88685 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35247324813) (Tr.node (17179869184, 31118884445) (Tr.node (17179869184,
    30151081183) (Tr.node (17179869184, 29605483918) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503576039) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29896243084) (Tr.node (17179869184, 29471985404) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29541218373) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30588150745) (Tr.node (17179869184, 29689849525) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29522721357) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30035555426) (Tr.node (17179869184, 29493264343) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29557084217) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88686 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch88685 tailBranch85101

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88687 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch86894 tailBranch88686

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35247229388)`. -/
def tailBranch88699 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35247229388) (Tr.node (17179869184, 31118876251) (Tr.node (17179869184,
    30150886866) (Tr.node (17179869184, 29605455619) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503568570) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29895207723) (Tr.node (17179869184, 29471917886) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29541046128) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30587965238) (Tr.node (17179869184, 29689289055) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29522648210) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30035554267) (Tr.node (17179869184, 29493204040) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29557044434) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88700 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch88699 tailBranch85115

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88701 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch86908 tailBranch88700

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35242922819)`. -/
def tailBranch88713 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35242922819) (Tr.node (17179869184, 31118680348) (Tr.node (17179869184,
    30150594727) (Tr.node (17179869184, 29605437053) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503557907) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29894172728) (Tr.node (17179869184, 29471850378) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29540854802) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30587894636) (Tr.node (17179869184, 29688667941) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29522585145) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30035553109) (Tr.node (17179869184, 29493136224) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29557004661) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88714 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch88713 tailBranch85129

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88715 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch86922 tailBranch88714

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35242823985)`. -/
def tailBranch88727 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35242823985) (Tr.node (17179869184, 31118672092) (Tr.node (17179869184,
    30150185034) (Tr.node (17179869184, 29605418492) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503543485) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29893138100) (Tr.node (17179869184, 29471789587) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29540643401) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30587709527) (Tr.node (17179869184, 29687983105) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29522512027) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30035551918) (Tr.node (17179869184, 29493060455) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29556953634) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88728 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch88727 tailBranch85143

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88729 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch86936 tailBranch88728

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35238576729)`. -/
def tailBranch88741 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35238576729) (Tr.node (17179869184, 31118604500) (Tr.node (17179869184,
    30149893160) (Tr.node (17179869184, 29605390220) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503532825) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29892204491) (Tr.node (17179869184, 29471722099) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29540432043) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30587638966) (Tr.node (17179869184, 29687298475) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29522448984) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30035550763) (Tr.node (17179869184, 29492992658) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29556889960) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88742 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch88741 tailBranch85157

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88743 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch86950 tailBranch88742

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35234345292)`. -/
def tailBranch88755 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35234345292) (Tr.node (17179869184, 31118536994) (Tr.node (17179869184,
    30149601447) (Tr.node (17179869184, 29605361956) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503522167) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29891271214) (Tr.node (17179869184, 29471654622) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29540220729) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30587568460) (Tr.node (17179869184, 29686614049) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29522385953) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30035549608) (Tr.node (17179869184, 29492924872) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29556826301) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88756 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch88755 tailBranch85171

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88757 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch86964 tailBranch88756

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35234239300)`. -/
def tailBranch88769 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35234239300) (Tr.node (17179869184, 31118165998) (Tr.node (17179869184,
    30149309896) (Tr.node (17179869184, 29605321957) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503507753) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29890237755) (Tr.node (17179869184, 29471587153) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29540029548) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30587383999) (Tr.node (17179869184, 29685862914) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29522312880) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30035539128) (Tr.node (17179869184, 29492857096) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29556762656) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88770 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch88769 tailBranch85185

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88771 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch86978 tailBranch88770

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35234133699)`. -/
def tailBranch88783 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35234133699) (Tr.node (17179869184, 31118098433) (Tr.node (17179869184,
    30149115932) (Tr.node (17179869184, 29605268199) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503489019) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29889099085) (Tr.node (17179869184, 29471526395) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29539838406) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30587032118) (Tr.node (17179869184, 29685178879) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29522239820) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30035537972) (Tr.node (17179869184, 29492781378) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29556684985) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88784 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch88783 tailBranch85199

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88785 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch86992 tailBranch88784

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35232217635)`. -/
def tailBranch88797 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35232217635) (Tr.node (17179869184, 31118030954) (Tr.node (17179869184,
    30148999664) (Tr.node (17179869184, 29605198662) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503465401) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29888066320) (Tr.node (17179869184, 29471471994) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29539666374) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30586847832) (Tr.node (17179869184, 29684558767) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29522166774) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30035527506) (Tr.node (17179869184, 29492713623) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29556621366) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88798 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch88797 tailBranch85213

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88799 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch87006 tailBranch88798

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35230308601)`. -/
def tailBranch88811 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35230308601) (Tr.node (17179869184, 31117963561) (Tr.node (17179869184,
    30148883460) (Tr.node (17179869184, 29605129142) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503441786) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29887033919) (Tr.node (17179869184, 29471417600) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29539494377) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30586663690) (Tr.node (17179869184, 29683938840) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29522093741) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30035517045) (Tr.node (17179869184, 29492645878) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29556557762) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88812 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch88811 tailBranch85227

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88813 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch87020 tailBranch88812

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35220889824)`. -/
def tailBranch88825 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35220889824) (Tr.node (17179869184, 31117596070) (Tr.node (17179869184,
    30148767320) (Tr.node (17179869184, 29605041834) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503423060) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29885896532) (Tr.node (17179869184, 29471363215) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29539303360) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30586593120) (Tr.node (17179869184, 29683379631) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29522030761) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30035487982) (Tr.node (17179869184, 29492578143) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29556506798) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88826 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch88825 tailBranch85241

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88827 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch87034 tailBranch88826

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35218977712)`. -/
def tailBranch88839 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35218977712) (Tr.node (17179869184, 31117528619) (Tr.node (17179869184,
    30148573930) (Tr.node (17179869184, 29604934723) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503408654) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29884649153) (Tr.node (17179869184, 29471308837) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29539092335) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30586582628) (Tr.node (17179869184, 29682877976) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29521957757) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30035458931) (Tr.node (17179869184, 29492517922) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29556467070) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88840 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch88839 tailBranch85255

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88841 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch87048 tailBranch88840

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35217072541)`. -/
def tailBranch88853 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35217072541) (Tr.node (17179869184, 31117521239) (Tr.node (17179869184,
    30148283817) (Tr.node (17179869184, 29604847455) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503389935) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29883402215) (Tr.node (17179869184, 29471260458) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29538860313) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30586512233) (Tr.node (17179869184, 29682430720) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29521894799) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30035402028) (Tr.node (17179869184, 29492457710) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29556416132) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88854 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch88853 tailBranch85269

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88855 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch87062 tailBranch88854

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35215174261)`. -/
def tailBranch88867 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35215174261) (Tr.node (17179869184, 31117513869) (Tr.node (17179869184,
    30147993864) (Tr.node (17179869184, 29604760210) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503371219) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29882155716) (Tr.node (17179869184, 29471212086) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29538628340) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30586441893) (Tr.node (17179869184, 29681983598) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29521831852) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30035345151) (Tr.node (17179869184, 29492397507) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29556365206) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88868 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch88867 tailBranch85283

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88869 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch87076 tailBranch88868

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35206001234)`. -/
def tailBranch88881 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35206001234) (Tr.node (17179869184, 31117447127) (Tr.node (17179869184,
    30147704071) (Tr.node (17179869184, 29604672987) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503356819) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29880794398) (Tr.node (17179869184, 29471169359) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29538374392) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30586431373) (Tr.node (17179869184, 29681482426) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29521778201) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30035288297) (Tr.node (17179869184, 29492329818) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29556301690) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88882 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch88881 tailBranch85297

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88883 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch87090 tailBranch88882

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35204100250)`. -/
def tailBranch88895 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35204100250) (Tr.node (17179869184, 31117439850) (Tr.node (17179869184,
    30147510963) (Tr.node (17179869184, 29604603549) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503346169) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29879548738) (Tr.node (17179869184, 29471131926) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29538142509) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30586361207) (Tr.node (17179869184, 29680981403) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29521715280) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30035194422) (Tr.node (17179869184, 29492262140) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29556238188) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88896 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch88895 tailBranch85311

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88897 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch87104 tailBranch88896

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35202206068)`. -/
def tailBranch88909 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35202206068) (Tr.node (17179869184, 31117373501) (Tr.node (17179869184,
    30147317962) (Tr.node (17179869184, 29604516376) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503338704) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29878413526) (Tr.node (17179869184, 29471089212) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29537910673) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30586350678) (Tr.node (17179869184, 29680423318) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29521661647) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30035054333) (Tr.node (17179869184, 29492201963) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29556174701) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88910 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch88909 tailBranch85325

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88911 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch87118 tailBranch88910

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35200318638)`. -/
def tailBranch88923 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35200318638) (Tr.node (17179869184, 31117307235) (Tr.node (17179869184,
    30147125066) (Tr.node (17179869184, 29604429226) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503331240) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29877278714) (Tr.node (17179869184, 29471046505) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29537678884) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30586340158) (Tr.node (17179869184, 29679865399) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29521608024) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30034914304) (Tr.node (17179869184, 29492141796) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29556111228) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88924 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch88923 tailBranch85339

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88925 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch87132 tailBranch88924

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88926 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch88029 tailBranch88925

end TernaryGoldbach.MinorArcs.G2TailNum
