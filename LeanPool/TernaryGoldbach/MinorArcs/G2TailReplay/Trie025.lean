/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Trie024
public import LeanPool.TernaryGoldbach.MinorArcs.T2Kernel

/-! # Shared branches of the rounded tail weights -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.G2TailNum

open TernaryGoldbach.MinorArcs.T2K (Tr)

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100445 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31908201944) (Tr.node (17179869184, 30319533588) (Tr.node
    (17179869184, 29609607260) (Tr.node (17179869184, 29450163068) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29506569244) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29984184176) (Tr.node (17179869184, 29479732051) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551492729) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30803991057) (Tr.node (17179869184, 29774894614) (Tr.node (17179869184,
    29457326746) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524576444) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30094938737) (Tr.node (17179869184, 29502384901)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29570876155) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100446 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96861 tailBranch100445

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100459 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31884169911) (Tr.node (17179869184, 30318012972) (Tr.node
    (17179869184, 29609602239) (Tr.node (17179869184, 29450160261) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29506550755) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29983905610) (Tr.node (17179869184, 29479693646) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551492351) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30799772950) (Tr.node (17179869184, 29774708353) (Tr.node (17179869184,
    29457325568) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524574964) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30094789498) (Tr.node (17179869184, 29502375857)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29570777332) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100460 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96875 tailBranch100459

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100473 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31865072966) (Tr.node (17179869184, 30316493296) (Tr.node
    (17179869184, 29609600909) (Tr.node (17179869184, 29450156147) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29506527152) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29983564670) (Tr.node (17179869184, 29479649649) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551491974) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30794662946) (Tr.node (17179869184, 29774483107) (Tr.node (17179869184,
    29457323389) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524571506) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30094694284) (Tr.node (17179869184, 29502366815)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29570659969) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100474 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96889 tailBranch100473

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100487 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31846008144) (Tr.node (17179869184, 30315249707) (Tr.node
    (17179869184, 29609600905) (Tr.node (17179869184, 29450153341) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29506497815) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29983155113) (Tr.node (17179869184, 29479599682) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551491956) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30788577417) (Tr.node (17179869184, 29774296952) (Tr.node (17179869184,
    29457321211) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524568049) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30094545213) (Tr.node (17179869184, 29502354580)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29570561189) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100488 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96903 tailBranch100487

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100501 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31831283967) (Tr.node (17179869184, 30313732086) (Tr.node
    (17179869184, 29609599864) (Tr.node (17179869184, 29450151593) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29506468484) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29982670712) (Tr.node (17179869184, 29479555697) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551491579) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30782497383) (Tr.node (17179869184, 29774071862) (Tr.node (17179869184,
    29457317726) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524564592) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30094450065) (Tr.node (17179869184, 29502345540)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29570443886) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100502 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96917 tailBranch100501

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100515 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31816584474) (Tr.node (17179869184, 30312215402) (Tr.node
    (17179869184, 29609598823) (Tr.node (17179869184, 29450149844) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29506439157) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29982186494) (Tr.node (17179869184, 29479511718) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551491202) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30776422834) (Tr.node (17179869184, 29773846843) (Tr.node (17179869184,
    29457314242) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524561136) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30094354962) (Tr.node (17179869184, 29502336501)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29570326612) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100516 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96931 tailBranch100515

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100529 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31797630679) (Tr.node (17179869184, 30310398190) (Tr.node
    (17179869184, 29609594390) (Tr.node (17179869184, 29450148904) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29506415568) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29981702458) (Tr.node (17179869184, 29479467746) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551490826) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30769293482) (Tr.node (17179869184, 29773660841) (Tr.node (17179869184,
    29457312065) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524559656) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30094259904) (Tr.node (17179869184, 29502324273)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29570227894) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100530 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96945 tailBranch100529

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100543 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31782973620) (Tr.node (17179869184, 30308883198) (Tr.node
    (17179869184, 29609593350) (Tr.node (17179869184, 29450147156) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29506397092) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29981218606) (Tr.node (17179869184, 29479429370) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551490807) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30763228957) (Tr.node (17179869184, 29773435978) (Tr.node (17179869184,
    29457309887) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524559327) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30094206608) (Tr.node (17179869184, 29502315237)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29570146129) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100544 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96959 tailBranch100543

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100557 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31772050188) (Tr.node (17179869184, 30307642637) (Tr.node
    (17179869184, 29609593345) (Tr.node (17179869184, 29450145408) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29506383102) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29980809714) (Tr.node (17179869184, 29479396208) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551490431) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30758141499) (Tr.node (17179869184, 29773211185) (Tr.node (17179869184,
    29457306405) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524557848) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30094183053) (Tr.node (17179869184, 29502303014)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29570079712) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100558 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96973 tailBranch100557

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100571 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31761144947) (Tr.node (17179869184, 30306402839) (Tr.node
    (17179869184, 29609593341) (Tr.node (17179869184, 29450143661) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29506369115) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29980400977) (Tr.node (17179869184, 29479363050) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551490055) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30753058615) (Tr.node (17179869184, 29772986464) (Tr.node (17179869184,
    29457302923) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524556369) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30094159509) (Tr.node (17179869184, 29502290792)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29570013312) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100572 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96987 tailBranch100571

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100585 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31753405657) (Tr.node (17179869184, 30305163805) (Tr.node
    (17179869184, 29609592022) (Tr.node (17179869184, 29450142721) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29506350650) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29979917731) (Tr.node (17179869184, 29479324693) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551488198) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30747012248) (Tr.node (17179869184, 29772719280) (Tr.node (17179869184,
    29457300746) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524556040) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30094153705) (Tr.node (17179869184, 29502281759)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29569946927) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100586 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch97001 tailBranch100585

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100599 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31748282981) (Tr.node (17179869184, 30303653067) (Tr.node
    (17179869184, 29609587043) (Tr.node (17179869184, 29450140974) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29506327087) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29979434668) (Tr.node (17179869184, 29479291545) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551486342) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30741937654) (Tr.node (17179869184, 29772405991) (Tr.node (17179869184,
    29457299569) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524556035) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30094130194) (Tr.node (17179869184, 29502269542)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29569894279) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100600 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch97015 tailBranch100599

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100613 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31743168793) (Tr.node (17179869184, 30301844097) (Tr.node
    (17179869184, 29609582064) (Tr.node (17179869184, 29450140035) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29506297809) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29978870988) (Tr.node (17179869184, 29479253200) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551485966) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30737748243) (Tr.node (17179869184, 29772138961) (Tr.node (17179869184,
    29457299086) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524556030) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30094124390) (Tr.node (17179869184, 29502253661)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29569853770) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100614 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch97029 tailBranch100613

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100627 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31738063066) (Tr.node (17179869184, 30300036239) (Tr.node
    (17179869184, 29609577087) (Tr.node (17179869184, 29450139095) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29506268536) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29978307520) (Tr.node (17179869184, 29479214860) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551485590) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30733562585) (Tr.node (17179869184, 29771872016) (Tr.node (17179869184,
    29457298602) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524556026) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30094118589) (Tr.node (17179869184, 29502237783)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29569813272) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100628 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch97043 tailBranch100627

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100641 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31732965770) (Tr.node (17179869184, 30298229489) (Tr.node
    (17179869184, 29609566114) (Tr.node (17179869184, 29450138714) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29506239268) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29977657351) (Tr.node (17179869184, 29479181725) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551485571) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30728503263) (Tr.node (17179869184, 29771647586) (Tr.node (17179869184,
    29457297425) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524555697) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30094118588) (Tr.node (17179869184, 29502221907)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29569783315) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100642 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch97057 tailBranch100641

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100655 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31729921989) (Tr.node (17179869184, 30296098890) (Tr.node
    (17179869184, 29609546809) (Tr.node (17179869184, 29450138333) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29506215720) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29976914352) (Tr.node (17179869184, 29479148595) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551484791) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30722489317) (Tr.node (17179869184, 29771380824) (Tr.node (17179869184,
    29457295251) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524554223) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30094118587) (Tr.node (17179869184, 29502209696)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29569742838) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100656 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch97071 tailBranch100655

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100669 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31728401067) (Tr.node (17179869184, 30294294165) (Tr.node
    (17179869184, 29609535840) (Tr.node (17179869184, 29450137952) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29506197267) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29976171634) (Tr.node (17179869184, 29479120287) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551484773) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30717438214) (Tr.node (17179869184, 29771156522) (Tr.node (17179869184,
    29457293077) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524553894) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30094112542) (Tr.node (17179869184, 29502200668)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29569690268) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100670 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch97085 tailBranch100669

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100683 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31726882645) (Tr.node (17179869184, 30292490545) (Tr.node
    (17179869184, 29609524873) (Tr.node (17179869184, 29450137571) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29506178818) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29975429194) (Tr.node (17179869184, 29479091983) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551484754) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30712391619) (Tr.node (17179869184, 29770932291) (Tr.node (17179869184,
    29457290903) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524553565) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30094106500) (Tr.node (17179869184, 29502191642)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29569637710) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100684 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch97099 tailBranch100683

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100697 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31726358774) (Tr.node (17179869184, 30290985061) (Tr.node
    (17179869184, 29609513910) (Tr.node (17179869184, 29450136632) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29506155283) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29974779903) (Tr.node (17179869184, 29479068120) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551483975) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30708220907) (Tr.node (17179869184, 29770746796) (Tr.node (17179869184,
    29457287428) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524553560) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30094106499) (Tr.node (17179869184, 29502182617)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29569597257) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100698 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch97113 tailBranch100697

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100711 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31726311684) (Tr.node (17179869184, 30289183838) (Tr.node
    (17179869184, 29609494634) (Tr.node (17179869184, 29450136252) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29506126047) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29974217455) (Tr.node (17179869184, 29479039825) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551483957) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30704841319) (Tr.node (17179869184, 29770596344) (Tr.node (17179869184,
    29457282351) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524553232) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30094100468) (Tr.node (17179869184, 29502176294)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29569556813) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100712 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch97127 tailBranch100711

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100725 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31725790721) (Tr.node (17179869184, 30287060783) (Tr.node
    (17179869184, 29609483675) (Tr.node (17179869184, 29450136181) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29506090494) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29973735560) (Tr.node (17179869184, 29479006723) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551483938) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30700678768) (Tr.node (17179869184, 29770477252) (Tr.node (17179869184,
    29457277274) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524551760) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30094100467) (Tr.node (17179869184, 29502172192)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29569526883) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100726 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch97141 tailBranch100725

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100739 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31725270609) (Tr.node (17179869184, 30284939026) (Tr.node
    (17179869184, 29609472718) (Tr.node (17179869184, 29450136111) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29506054947) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29973253847) (Tr.node (17179869184, 29478973626) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551483920) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30696519919) (Tr.node (17179869184, 29770358198) (Tr.node (17179869184,
    29457272197) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524550289) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30094100466) (Tr.node (17179869184, 29502168090)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29569496960) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100740 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch97155 tailBranch100739

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100753 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31725223034) (Tr.node (17179869184, 30282469874) (Tr.node
    (17179869184, 29609453463) (Tr.node (17179869184, 29450136103) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29506019407) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29972692096) (Tr.node (17179869184, 29478945343) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551483142) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30692364764) (Tr.node (17179869184, 29770207909) (Tr.node (17179869184,
    29457265216) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524546858) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30094094749) (Tr.node (17179869184, 29502165730)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29569475963) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100754 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch97169 tailBranch100753

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100767 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31724705792) (Tr.node (17179869184, 30280002230) (Tr.node
    (17179869184, 29609423592) (Tr.node (17179869184, 29450136033) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29505990188) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29972130556) (Tr.node (17179869184, 29478912256) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551480491) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30688995197) (Tr.node (17179869184, 29770057668) (Tr.node (17179869184,
    29457260141) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524545386) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30094089034) (Tr.node (17179869184, 29502163370)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29569462311) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100768 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch97183 tailBranch100767

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100781 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31724658016) (Tr.node (17179869184, 30277883946) (Tr.node
    (17179869184, 29609404344) (Tr.node (17179869184, 29450136026) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29505966670) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29971649327) (Tr.node (17179869184, 29478879175) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551474854) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30685628619) (Tr.node (17179869184, 29769907474) (Tr.node (17179869184,
    29457253162) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524541957) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30094083322) (Tr.node (17179869184, 29502159271)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29569441326) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100782 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch97197 tailBranch100781

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100795 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31724610319) (Tr.node (17179869184, 30275766953) (Tr.node
    (17179869184, 29609385102) (Tr.node (17179869184, 29450136018) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29505943157) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29971168279) (Tr.node (17179869184, 29478846098) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551469218) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30682265024) (Tr.node (17179869184, 29769757328) (Tr.node (17179869184,
    29457246185) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524538528) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30094077612) (Tr.node (17179869184, 29502155173)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29569420345) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100796 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch97211 tailBranch100795

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100809 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31724532263) (Tr.node (17179869184, 30273971907) (Tr.node
    (17179869184, 29609355261) (Tr.node (17179869184, 29450136011) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29505924723) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29970761240) (Tr.node (17179869184, 29478807846) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551459488) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30678126765) (Tr.node (17179869184, 29769607228) (Tr.node (17179869184,
    29457237002) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524535100) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30094077612) (Tr.node (17179869184, 29502152814)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29569390470) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100810 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch97225 tailBranch100809

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100823 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31723930770) (Tr.node (17179869184, 30272471924) (Tr.node
    (17179869184, 29609325429) (Tr.node (17179869184, 29450135940) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29505910750) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29970421984) (Tr.node (17179869184, 29478769601) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551444555) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30673135217) (Tr.node (17179869184, 29769488353) (Tr.node (17179869184,
    29457225312) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524528901) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30094071663) (Tr.node (17179869184, 29502150456)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29569350135) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100824 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch97239 tailBranch100823

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100837 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31722317537) (Tr.node (17179869184, 30271240218) (Tr.node
    (17179869184, 29609282696) (Tr.node (17179869184, 29450135933) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29505892324) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29970144297) (Tr.node (17179869184, 29478725807) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551434828) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30667212179) (Tr.node (17179869184, 29769369514) (Tr.node (17179869184,
    29457213624) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524525473) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30094071663) (Tr.node (17179869184, 29502146360)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29569309811) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100838 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch97253 tailBranch100837

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100851 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31720706904) (Tr.node (17179869184, 30270009261) (Tr.node
    (17179869184, 29609239975) (Tr.node (17179869184, 29450135926) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29505873901) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29969866714) (Tr.node (17179869184, 29478682021) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551425103) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30661294371) (Tr.node (17179869184, 29769250713) (Tr.node (17179869184,
    29457201937) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524522047) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30094071662) (Tr.node (17179869184, 29502142265)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29569269495) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100852 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch97267 tailBranch100851

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100865 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31719098863) (Tr.node (17179869184, 30268512353) (Tr.node
    (17179869184, 29609210160) (Tr.node (17179869184, 29450135855) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29505859934) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29969527887) (Tr.node (17179869184, 29478643790) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551410182) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30656314456) (Tr.node (17179869184, 29769159449) (Tr.node (17179869184,
    29457187444) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524518621) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30094065992) (Tr.node (17179869184, 29502138170)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29569229190) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100866 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch97281 tailBranch100865

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100879 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31718497546) (Tr.node (17179869184, 30267282737) (Tr.node
    (17179869184, 29609190931) (Tr.node (17179869184, 29450135848) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29505845969) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29969121769) (Tr.node (17179869184, 29478600017) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551400460) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30651338930) (Tr.node (17179869184, 29769092083) (Tr.node (17179869184,
    29457175761) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524517150) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30094065992) (Tr.node (17179869184, 29502131865)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29569176883) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100880 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch97295 tailBranch100879

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100893 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31718416670) (Tr.node (17179869184, 30266053867) (Tr.node
    (17179869184, 29609179972) (Tr.node (17179869184, 29450135841) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29505835842) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29968783172) (Tr.node (17179869184, 29478561797) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551390741) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30647217520) (Tr.node (17179869184, 29769000884) (Tr.node (17179869184,
    29457161272) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524516819) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30094060333) (Tr.node (17179869184, 29502125560)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29569136594) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100894 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch97309 tailBranch100893

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100907 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31718335924) (Tr.node (17179869184, 30264825743) (Tr.node
    (17179869184, 29609169017) (Tr.node (17179869184, 29450135833) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29505825717) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29968444701) (Tr.node (17179869184, 29478523583) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551381023) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30643099737) (Tr.node (17179869184, 29768909714) (Tr.node (17179869184,
    29457146786) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524516488) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30094054676) (Tr.node (17179869184, 29502119256)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29569096315) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100908 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch97323 tailBranch100907

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100921 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31718255307) (Tr.node (17179869184, 30263837800) (Tr.node
    (17179869184, 29609149809) (Tr.node (17179869184, 29450135763) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29505818813) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29968106357) (Tr.node (17179869184, 29478490542) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551375391) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30639753085) (Tr.node (17179869184, 29768818573) (Tr.node (17179869184,
    29457132301) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524516484) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30094054676) (Tr.node (17179869184, 29502110269)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29569044052) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100922 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch97337 tailBranch100921

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100935 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31718214012) (Tr.node (17179869184, 30262850455) (Tr.node
    (17179869184, 29609130606) (Tr.node (17179869184, 29450135693) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29505811909) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29967829266) (Tr.node (17179869184, 29478452340) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551372736) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30637096546) (Tr.node (17179869184, 29768727460) (Tr.node (17179869184,
    29457120623) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524516154) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30094048803) (Tr.node (17179869184, 29502103967)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29568978253) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100936 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch97351 tailBranch100935

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100949 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31718134091) (Tr.node (17179869184, 30262076688) (Tr.node
    (17179869184, 29609111409) (Tr.node (17179869184, 29450135686) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29505801791) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29967552279) (Tr.node (17179869184, 29478408604) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551371951) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30635049519) (Tr.node (17179869184, 29768660172) (Tr.node (17179869184,
    29457111448) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524516150) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30094025564) (Tr.node (17179869184, 29502099875)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29568897369) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100950 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch97365 tailBranch100949

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100963 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31718054298) (Tr.node (17179869184, 30261303390) (Tr.node
    (17179869184, 29609092216) (Tr.node (17179869184, 29450135678) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29505791674) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29967275395) (Tr.node (17179869184, 29478364874) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551371166) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30633004288) (Tr.node (17179869184, 29768592904) (Tr.node (17179869184,
    29457102275) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524516146) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30094002335) (Tr.node (17179869184, 29502095783)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29568816505) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100964 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch97379 tailBranch100963

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100977 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31718013822) (Tr.node (17179869184, 30260318109) (Tr.node
    (17179869184, 29609062494) (Tr.node (17179869184, 29450135608) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29505784773) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29967053534) (Tr.node (17179869184, 29478326687) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551370381) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30631487499) (Tr.node (17179869184, 29768501893) (Tr.node (17179869184,
    29457095302) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524515658) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30093996460) (Tr.node (17179869184, 29502093425)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29568750747) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100978 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch97393 tailBranch100977

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100991 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31717973411) (Tr.node (17179869184, 30259545625) (Tr.node
    (17179869184, 29609019957) (Tr.node (17179869184, 29450135230) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29505777873) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29966880573) (Tr.node (17179869184, 29478282971) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551370360) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30630419601) (Tr.node (17179869184, 29768383575) (Tr.node (17179869184,
    29457086132) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524515170) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30093990588) (Tr.node (17179869184, 29502089334)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29568685004) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch100992 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch97407 tailBranch100991

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch101005 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31717894856) (Tr.node (17179869184, 30258959871) (Tr.node
    (17179869184, 29608977430) (Tr.node (17179869184, 29450135160) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29505770975) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29966750402) (Tr.node (17179869184, 29478239261) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551369576) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30629352638) (Tr.node (17179869184, 29768292613) (Tr.node (17179869184,
    29457079161) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524514682) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30093990587) (Tr.node (17179869184, 29502083039)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29568604204) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch101006 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch97421 tailBranch101005

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch101019 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31717816426) (Tr.node (17179869184, 30258374470) (Tr.node
    (17179869184, 29608934916) (Tr.node (17179869184, 29450135090) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29505764077) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29966620279) (Tr.node (17179869184, 29478195558) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551368792) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30628286606) (Tr.node (17179869184, 29768201679) (Tr.node (17179869184,
    29457072191) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524514194) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30093990586) (Tr.node (17179869184, 29502076745)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29568523424) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch101020 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch97435 tailBranch101019

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch101033 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31717776812) (Tr.node (17179869184, 30257603624) (Tr.node
    (17179869184, 29608905216) (Tr.node (17179869184, 29450135083) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29505753972) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29966447545) (Tr.node (17179869184, 29478151861) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551368772) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30627589108) (Tr.node (17179869184, 29768083490) (Tr.node (17179869184,
    29457063025) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524514190) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30093990585) (Tr.node (17179869184, 29502067775)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29568426053) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch101034 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch97449 tailBranch101033

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch101047 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31717319015) (Tr.node (17179869184, 30257018825) (Tr.node
    (17179869184, 29608862728) (Tr.node (17179869184, 29450135013) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29505740048) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29966274876) (Tr.node (17179869184, 29478113699) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551367988) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30626525290) (Tr.node (17179869184, 29767934497) (Tr.node (17179869184,
    29457053860) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524513862) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30093985039) (Tr.node (17179869184, 29502055656)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29568345308) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch101048 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch97463 tailBranch101047

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch101061 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31715990344) (Tr.node (17179869184, 30256249027) (Tr.node
    (17179869184, 29608833042) (Tr.node (17179869184, 29450134943) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29505721699) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29966144869) (Tr.node (17179869184, 29478070016) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551367968) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30625828721) (Tr.node (17179869184, 29767785551) (Tr.node (17179869184,
    29457042200) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524513533) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30093962577) (Tr.node (17179869184, 29502046688)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29568247987) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch101062 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch97477 tailBranch101061

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch101075 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31714663761) (Tr.node (17179869184, 30255479693) (Tr.node
    (17179869184, 29608803363) (Tr.node (17179869184, 29450134873) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29505703352) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29966014911) (Tr.node (17179869184, 29478026340) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551367947) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30625132759) (Tr.node (17179869184, 29767636652) (Tr.node (17179869184,
    29457030542) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524513205) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30093940125) (Tr.node (17179869184, 29502037721)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29568150690) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch101076 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch97491 tailBranch101075

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch101089 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31713339258) (Tr.node (17179869184, 30254895742) (Tr.node
    (17179869184, 29608760917) (Tr.node (17179869184, 29450134496) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29505689435) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29965921520) (Tr.node (17179869184, 29477976773) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551367590) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30624725672) (Tr.node (17179869184, 29767453453) (Tr.node (17179869184,
    29457016090) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524511746) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30093889449) (Tr.node (17179869184, 29502025609)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29568053415) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch101090 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch97505 tailBranch101089

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch101103 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31712881308) (Tr.node (17179869184, 30254127453) (Tr.node
    (17179869184, 29608731251) (Tr.node (17179869184, 29450133566) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29505671096) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29965858650) (Tr.node (17179869184, 29477933108) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551367234) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30624318938) (Tr.node (17179869184, 29767232428) (Tr.node (17179869184,
    29457004435) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524511418) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30093799257) (Tr.node (17179869184, 29502009880)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29567972735) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch101104 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch97519 tailBranch101103

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch101117 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31712424074) (Tr.node (17179869184, 30253149844) (Tr.node
    (17179869184, 29608712078) (Tr.node (17179869184, 29450133189) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29505647727) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29965820264) (Tr.node (17179869184, 29477894970) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551367213) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30623625355) (Tr.node (17179869184, 29766970055) (Tr.node (17179869184,
    29456989987) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524511089) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30093709107) (Tr.node (17179869184, 29501990065)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29567907091) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41802317817)`. -/
def tailBranch101118 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41802317817) tailBranch97533 tailBranch101117

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch101131 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31711967553) (Tr.node (17179869184, 30252172824) (Tr.node
    (17179869184, 29608692910) (Tr.node (17179869184, 29450132811) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29505624363) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29965781892) (Tr.node (17179869184, 29477856838) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551367193) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30622932374) (Tr.node (17179869184, 29766707765) (Tr.node (17179869184,
    29456975542) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524510761) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30093618997) (Tr.node (17179869184, 29501970253)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29567841463) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41802171118)`. -/
def tailBranch101132 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41802171118) tailBranch97547 tailBranch101131

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch101145 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31711925444) (Tr.node (17179869184, 30251196389) (Tr.node
    (17179869184, 29608681945) (Tr.node (17179869184, 29450131882) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29505595365) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29965761972) (Tr.node (17179869184, 29477813195) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551366413) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30621877805) (Tr.node (17179869184, 29766486922) (Tr.node (17179869184,
    29456963890) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524509304) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30093478211) (Tr.node (17179869184, 29501950445)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29567775851) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41778980782)`. -/
def tailBranch101146 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41778980782) tailBranch97561 tailBranch101145

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch101159 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31711855860) (Tr.node (17179869184, 30250220541) (Tr.node
    (17179869184, 29608662790) (Tr.node (17179869184, 29450131505) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29505572008) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29965754501) (Tr.node (17179869184, 29477769557) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551366392) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30621185744) (Tr.node (17179869184, 29766224809) (Tr.node (17179869184,
    29456954732) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524507847) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30093337490) (Tr.node (17179869184, 29501934725)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29567723708) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41778865018)`. -/
def tailBranch101160 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41778865018) tailBranch97575 tailBranch101159

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch101173 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31711321027) (Tr.node (17179869184, 30249011350) (Tr.node
    (17179869184, 29608651829) (Tr.node (17179869184, 29450131435) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29505553681) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29965747033) (Tr.node (17179869184, 29477731441) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551365613) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30620779695) (Tr.node (17179869184, 29766004091) (Tr.node (17179869184,
    29456945576) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524504458) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30093247463) (Tr.node (17179869184, 29501919007)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29567683482) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41749513580)`. -/
def tailBranch101174 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41749513580) tailBranch97589 tailBranch101173

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch101187 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31710787025) (Tr.node (17179869184, 30247802883) (Tr.node
    (17179869184, 29608640872) (Tr.node (17179869184, 29450131365) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29505535356) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29965739567) (Tr.node (17179869184, 29477693330) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551364833) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30620373998) (Tr.node (17179869184, 29765783442) (Tr.node (17179869184,
    29456936420) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524501069) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30093157478) (Tr.node (17179869184, 29501903292)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29567643267) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41720383665)`. -/
def tailBranch101188 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41720383665) tailBranch97603 tailBranch101187

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch101201 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31709357193) (Tr.node (17179869184, 30246336724) (Tr.node
    (17179869184, 29608629917) (Tr.node (17179869184, 29450131358) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29505512013) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29965738556) (Tr.node (17179869184, 29477649713) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551362203) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30620177882) (Tr.node (17179869184, 29765521601) (Tr.node (17179869184,
    29456927266) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524499612) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30093017002) (Tr.node (17179869184, 29501883498)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29567591166) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41720213760)`. -/
def tailBranch101202 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41720213760) tailBranch97617 tailBranch101201

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch101215 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31706603859) (Tr.node (17179869184, 30244588341) (Tr.node
    (17179869184, 29608618965) (Tr.node (17179869184, 29450131169) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29505488674) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29965738038) (Tr.node (17179869184, 29477611613) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551356632) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30619773097) (Tr.node (17179869184, 29765301078) (Tr.node (17179869184,
    29456920303) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524499283) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30092814897) (Tr.node (17179869184, 29501859156)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29567539078) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41699975431)`. -/
def tailBranch101216 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41699975431) tailBranch97631 tailBranch101215

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch101229 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31702103325) (Tr.node (17179869184, 30243123774) (Tr.node
    (17179869184, 29608599846) (Tr.node (17179869184, 29450131162) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29505459714) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29965737520) (Tr.node (17179869184, 29477568010) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551351062) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30619577172) (Tr.node (17179869184, 29765039413) (Tr.node (17179869184,
    29456911152) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524497828) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30092540059) (Tr.node (17179869184, 29501839368)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29567473582) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41679886464)`. -/
def tailBranch101230 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41679886464) tailBranch97645 tailBranch101229

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch101243 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31697609731) (Tr.node (17179869184, 30241660084) (Tr.node
    (17179869184, 29608580731) (Tr.node (17179869184, 29450131155) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29505430758) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29965737002) (Tr.node (17179869184, 29477524414) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551345494) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30619381415) (Tr.node (17179869184, 29764777831) (Tr.node (17179869184,
    29456902001) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524496372) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30092265347) (Tr.node (17179869184, 29501819583)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29567408102) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41659944670)`. -/
def tailBranch101244 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41659944670) tailBranch97659 tailBranch101243

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch101257 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31694864391) (Tr.node (17179869184, 30240454494) (Tr.node
    (17179869184, 29608561622) (Tr.node (17179869184, 29450131085) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29505401808) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29965731040) (Tr.node (17179869184, 29477474949) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551342865) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30619185827) (Tr.node (17179869184, 29764557489) (Tr.node (17179869184,
    29456895041) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524492989) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30092063458) (Tr.node (17179869184, 29501803877)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29567327695) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41659854772)`. -/
def tailBranch101258 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41659854772) tailBranch97673 tailBranch101257

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch101271 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31692123272) (Tr.node (17179869184, 30239249625) (Tr.node
    (17179869184, 29608550677) (Tr.node (17179869184, 29450130709) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29505378482) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29965713711) (Tr.node (17179869184, 29477419246) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551337299) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30618783069) (Tr.node (17179869184, 29764296082) (Tr.node (17179869184,
    29456889970) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524491533) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30091789033) (Tr.node (17179869184, 29501788174)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29567230837) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41634890113)`. -/
def tailBranch101272 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41634890113) tailBranch97687 tailBranch101271

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch101285 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31687656353) (Tr.node (17179869184, 30238045474) (Tr.node
    (17179869184, 29608531580) (Tr.node (17179869184, 29450130639) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29505349543) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29965679107) (Tr.node (17179869184, 29477363551) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551327710) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30618099667) (Tr.node (17179869184, 29764034757) (Tr.node (17179869184,
    29456886490) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524488152) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30091514733) (Tr.node (17179869184, 29501776077)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29567134002) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41542236021)`. -/
def tailBranch101286 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41542236021) tailBranch97701 tailBranch101285

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch101299 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31683196280) (Tr.node (17179869184, 30236842042) (Tr.node
    (17179869184, 29608512489) (Tr.node (17179869184, 29450130569) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29505320608) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29965644516) (Tr.node (17179869184, 29477307864) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551318124) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30617416852) (Tr.node (17179869184, 29763773513) (Tr.node (17179869184,
    29456883011) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524484771) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30091240558) (Tr.node (17179869184, 29501763983)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29567037191) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41450241394)`. -/
def tailBranch101300 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41450241394) tailBranch97715 tailBranch101299

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch101313 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31676605189) (Tr.node (17179869184, 30235383356) (Tr.node
    (17179869184, 29608493402) (Tr.node (17179869184, 29450130499) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29505285460) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29965627196) (Tr.node (17179869184, 29477258426) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551303431) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30617014712) (Tr.node (17179869184, 29763512351) (Tr.node (17179869184,
    29456880824) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524483316) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30090882975) (Tr.node (17179869184, 29501748288)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29566956848) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41425154676)`. -/
def tailBranch101314 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41425154676) tailBranch97729 tailBranch101313

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch101327 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31667476680) (Tr.node (17179869184, 30234181213) (Tr.node
    (17179869184, 29608474321) (Tr.node (17179869184, 29450130492) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29505243496) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29965592639) (Tr.node (17179869184, 29477214861) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551288742) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30616333340) (Tr.node (17179869184, 29763206730) (Tr.node (17179869184,
    29456877345) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524482986) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30090431013) (Tr.node (17179869184, 29501728527)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29566860086) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41424914378)`. -/
def tailBranch101328 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41424914378) tailBranch97743 tailBranch101327

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch101341 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31660902133) (Tr.node (17179869184, 30233210559) (Tr.node
    (17179869184, 29608444859) (Tr.node (17179869184, 29450130422) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29505201539) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29965534968) (Tr.node (17179869184, 29477176799) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551279160) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30615931680) (Tr.node (17179869184, 29762853189) (Tr.node (17179869184,
    29456872280) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524481532) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30089873735) (Tr.node (17179869184, 29501704232)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29566763347) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41409190848)`. -/
def tailBranch101342 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41409190848) tailBranch97757 tailBranch101341

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch101355 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31654337600) (Tr.node (17179869184, 30232240483) (Tr.node
    (17179869184, 29608415405) (Tr.node (17179869184, 29450130352) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29505159589) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29965477318) (Tr.node (17179869184, 29477138741) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551269579) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30615530365) (Tr.node (17179869184, 29762499759) (Tr.node (17179869184,
    29456867214) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524480078) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30089316710) (Tr.node (17179869184, 29501679940)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29566666630) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41393576131)`. -/
def tailBranch101356 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41393576131) tailBranch97771 tailBranch101355

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch101369 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31647783051) (Tr.node (17179869184, 30231270984) (Tr.node
    (17179869184, 29608373338) (Tr.node (17179869184, 29450130282) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29505110229) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29965442784) (Tr.node (17179869184, 29477105811) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551260001) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30615334664) (Tr.node (17179869184, 29762194394) (Tr.node (17179869184,
    29456860265) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524478624) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30088865276) (Tr.node (17179869184, 29501660187)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29566551995) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41324686109)`. -/
def tailBranch101370 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41324686109) tailBranch97785 tailBranch101369

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch101383 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31638722455) (Tr.node (17179869184, 30230302062) (Tr.node
    (17179869184, 29608316426) (Tr.node (17179869184, 29450130275) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29505060876) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29965425464) (Tr.node (17179869184, 29477067766) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551245328) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30615139130) (Tr.node (17179869184, 29761841199) (Tr.node (17179869184,
    29456851134) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524475250) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30088308810) (Tr.node (17179869184, 29501644501)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29566455320) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41166203321)`. -/
def tailBranch101384 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41166203321) tailBranch97799 tailBranch101383

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch101397 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31626760449) (Tr.node (17179869184, 30229333715) (Tr.node
    (17179869184, 29608242439) (Tr.node (17179869184, 29450130088) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29505018946) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29965390963) (Tr.node (17179869184, 29477024238) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551235752) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30614739254) (Tr.node (17179869184, 29761536010) (Tr.node (17179869184,
    29456839525) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524469160) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30087636448) (Tr.node (17179869184, 29501628818)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29566340743) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41008795001)`. -/
def tailBranch101398 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41008795001) tailBranch97813 tailBranch101397

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch101411 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31614816553) (Tr.node (17179869184, 30228365942) (Tr.node
    (17179869184, 29608168472) (Tr.node (17179869184, 29450129901) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29504977023) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29965356474) (Tr.node (17179869184, 29476980716) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551226179) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30614339719) (Tr.node (17179869184, 29761230915) (Tr.node (17179869184,
    29456827918) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524463070) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30086964391) (Tr.node (17179869184, 29501613137)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29566226193) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40852446677)`. -/
def tailBranch101412 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40852446677) tailBranch97827 tailBranch101411

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch101425 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31599589773) (Tr.node (17179869184, 30227603508) (Tr.node
    (17179869184, 29608075214) (Tr.node (17179869184, 29450129894) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29504941913) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29965321999) (Tr.node (17179869184, 29476942686) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551211517) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30613664552) (Tr.node (17179869184, 29760970269) (Tr.node (17179869184,
    29456816312) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524453472) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30086292641) (Tr.node (17179869184, 29501593398)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29566092241) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40783983280)`. -/
def tailBranch101426 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40783983280) tailBranch97841 tailBranch101425

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch101439 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31587677259) (Tr.node (17179869184, 30226637012) (Tr.node
    (17179869184, 29608001282) (Tr.node (17179869184, 29450129887) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29504906809) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29965264534) (Tr.node (17179869184, 29476899178) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551190690) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30613265493) (Tr.node (17179869184, 29760709703) (Tr.node (17179869184,
    29456801934) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524439570) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30085737036) (Tr.node (17179869184, 29501569136)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29565937378) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40715974792)`. -/
def tailBranch101440 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40715974792) tailBranch97855 tailBranch101439

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch101453 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31572501634) (Tr.node (17179869184, 30225875367) (Tr.node
    (17179869184, 29607927369) (Tr.node (17179869184, 29450129700) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29504877911) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29965178264) (Tr.node (17179869184, 29476861159) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551176033) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30612866774) (Tr.node (17179869184, 29760404921) (Tr.node (17179869184,
    29456784488) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524429974) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30085065952) (Tr.node (17179869184, 29501549403)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29565803483) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40699045548)`. -/
def tailBranch101454 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40699045548) tailBranch97869 tailBranch101453

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch101467 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31557348848) (Tr.node (17179869184, 30225114173) (Tr.node
    (17179869184, 29607853476) (Tr.node (17179869184, 29450129513) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29504849017) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29965092025) (Tr.node (17179869184, 29476823145) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551161379) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30612468394) (Tr.node (17179869184, 29760100234) (Tr.node (17179869184,
    29456767044) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524420380) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30084395172) (Tr.node (17179869184, 29501529673)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29565669620) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40682227316)`. -/
def tailBranch101468 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40682227316) tailBranch97883 tailBranch101467

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch101481 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31538561302) (Tr.node (17179869184, 30224533056) (Tr.node
    (17179869184, 29607796641) (Tr.node (17179869184, 29450129506) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29504825721) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29964971203) (Tr.node (17179869184, 29476790246) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551146729) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30612273025) (Tr.node (17179869184, 29759795641) (Tr.node (17179869184,
    29456752671) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524414293) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30083598254) (Tr.node (17179869184, 29501514002)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29565555183) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40665518650)`. -/
def tailBranch101482 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40665518650) tailBranch97897 tailBranch101481

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch101495 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31519801944) (Tr.node (17179869184, 30223952283) (Tr.node
    (17179869184, 29607754621) (Tr.node (17179869184, 29450129319) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29504807421) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29964810011) (Tr.node (17179869184, 29476762093) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551125923) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30611875523) (Tr.node (17179869184, 29759443460) (Tr.node (17179869184,
    29456741071) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524408208) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30082928029) (Tr.node (17179869184, 29501494279)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29565440773) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40665510789)`. -/
def tailBranch101496 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40665510789) tailBranch97911 tailBranch101495

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch101509 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31504706915) (Tr.node (17179869184, 30223526973) (Tr.node
    (17179869184, 29607697820) (Tr.node (17179869184, 29450128711) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29504789123) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29964602678) (Tr.node (17179869184, 29476733943) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551097888) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30611478358) (Tr.node (17179869184, 29759040269) (Tr.node (17179869184,
    29456726703) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524402124) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30082373435) (Tr.node (17179869184, 29501470040)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29565307014) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40649224561)`. -/
def tailBranch101510 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40649224561) tailBranch97925 tailBranch101509

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch101523 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31489634466) (Tr.node (17179869184, 30223101914) (Tr.node
    (17179869184, 29607641035) (Tr.node (17179869184, 29450128102) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29504770828) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29964395422) (Tr.node (17179869184, 29476705798) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551069859) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30611081529) (Tr.node (17179869184, 29758637204) (Tr.node (17179869184,
    29456712336) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524396041) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30081819093) (Tr.node (17179869184, 29501445805)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29565173286) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40633042400)`. -/
def tailBranch101524 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40633042400) tailBranch97939 tailBranch101523

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch101537 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31477809958) (Tr.node (17179869184, 30222522367) (Tr.node
    (17179869184, 29607567265) (Tr.node (17179869184, 29450126830) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29504747552) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29964136303) (Tr.node (17179869184, 29476677657) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551033533) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30610413030) (Tr.node (17179869184, 29758285319) (Tr.node (17179869184,
    29456697972) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524386459) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30081265003) (Tr.node (17179869184, 29501416592)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29565018719) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40633023417)`. -/
def tailBranch101538 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40633023417) tailBranch97953 tailBranch101537

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch101551 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31462787564) (Tr.node (17179869184, 30221943162) (Tr.node
    (17179869184, 29607510505) (Tr.node (17179869184, 29450124654) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29504718696) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29963877280) (Tr.node (17179869184, 29476653886) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29550987839) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30609403053) (Tr.node (17179869184, 29757882519) (Tr.node (17179869184,
    29456683609) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524372588) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30080596156) (Tr.node (17179869184, 29501381939)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29564841814) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40617240155)`. -/
def tailBranch101552 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40617240155) tailBranch97967 tailBranch101551

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch101565 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31450993776) (Tr.node (17179869184, 30221186012) (Tr.node
    (17179869184, 29607468523) (Tr.node (17179869184, 29450122478) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29504695426) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29963560698) (Tr.node (17179869184, 29476625754) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29550951526) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30608393929) (Tr.node (17179869184, 29757479844) (Tr.node (17179869184,
    29456666185) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524363009) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30080042518) (Tr.node (17179869184, 29501341384)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29564641077) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40557026794)`. -/
def tailBranch101566 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40557026794) tailBranch97981 tailBranch101565

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch101579 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31439217526) (Tr.node (17179869184, 30220429309) (Tr.node
    (17179869184, 29607426552) (Tr.node (17179869184, 29450120302) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29504672161) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29963244232) (Tr.node (17179869184, 29476597625) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29550915221) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30607385658) (Tr.node (17179869184, 29757077294) (Tr.node (17179869184,
    29456648763) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524353432) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30079489130) (Tr.node (17179869184, 29501300834)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29564440387) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40497188596)`. -/
def tailBranch101580 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40497188596) tailBranch97995 tailBranch101579

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch101593 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31424272116) (Tr.node (17179869184, 30219471356) (Tr.node
    (17179869184, 29607369846) (Tr.node (17179869184, 29450119030) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29504643322) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29962985454) (Tr.node (17179869184, 29476573864) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29550869560) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30605967904) (Tr.node (17179869184, 29756620493) (Tr.node (17179869184,
    29456634405) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524347351) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30078935993) (Tr.node (17179869184, 29501253923)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29564239744) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40366305594)`. -/
def tailBranch101594 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40366305594) tailBranch98009 tailBranch101593

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch101607 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31412526345) (Tr.node (17179869184, 30218288731) (Tr.node
    (17179869184, 29607327894) (Tr.node (17179869184, 29450118422) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29504608315) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29962778528) (Tr.node (17179869184, 29476545745) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29550823908) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30604961016) (Tr.node (17179869184, 29756163833) (Tr.node (17179869184,
    29456622815) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524343976) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30078268520) (Tr.node (17179869184, 29501200188)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29564062989) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40236228031)`. -/
def tailBranch101608 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40236228031) tailBranch98023 tailBranch101607

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch101621 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31400797962) (Tr.node (17179869184, 30216858093) (Tr.node
    (17179869184, 29607298470) (Tr.node (17179869184, 29450118234) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29504579485) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29962617631) (Tr.node (17179869184, 29476521989) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29550767839) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30603546024) (Tr.node (17179869184, 29755649568) (Tr.node (17179869184,
    29456613695) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524340602) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30077715834) (Tr.node (17179869184, 29501139168)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29563862446) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40176788700)`. -/
def tailBranch101622 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40176788700) tailBranch98037 tailBranch101621

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch101635 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31389086916) (Tr.node (17179869184, 30215428296) (Tr.node
    (17179869184, 29607269053) (Tr.node (17179869184, 29450118047) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29504550660) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29962456794) (Tr.node (17179869184, 29476498238) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29550711782) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30602132222) (Tr.node (17179869184, 29755135461) (Tr.node (17179869184,
    29456604577) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524337228) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30077163397) (Tr.node (17179869184, 29501078158)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29563661950) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40117710704)`. -/
def tailBranch101636 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40117710704) tailBranch98051 tailBranch101635

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch101649 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31374244597) (Tr.node (17179869184, 30213999339) (Tr.node
    (17179869184, 29607249939) (Tr.node (17179869184, 29450118040) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29504527410) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29962296015) (Tr.node (17179869184, 29476478480) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29550666155) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30601127245) (Tr.node (17179869184, 29754679190) (Tr.node (17179869184,
    29456597633) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524335767) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30076714744) (Tr.node (17179869184, 29501017158)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29563436189) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40101156232)`. -/
def tailBranch101650 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40101156232) tailBranch98065 tailBranch101649

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch101663 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31355911345) (Tr.node (17179869184, 30212299763) (Tr.node
    (17179869184, 29607230830) (Tr.node (17179869184, 29450117853) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29504509135) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29962089447) (Tr.node (17179869184, 29476458725) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29550610123) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30600460980) (Tr.node (17179869184, 29754165420) (Tr.node (17179869184,
    29456592566) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524335430) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30076266294) (Tr.node (17179869184, 29500948418)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29563235781) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40043117265)`. -/
def tailBranch101664 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40043117265) tailBranch98079 tailBranch101663

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch101677 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31341107820) (Tr.node (17179869184, 30210872332) (Tr.node
    (17179869184, 29607211726) (Tr.node (17179869184, 29450117846) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29504485894) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29961882954) (Tr.node (17179869184, 29476434985) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29550554103) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30600063667) (Tr.node (17179869184, 29753590777) (Tr.node (17179869184,
    29456587500) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524333970) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30075714704) (Tr.node (17179869184, 29500871479)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29563035421) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40026588004)`. -/
def tailBranch101678 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40026588004) tailBranch98093 tailBranch101677

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch101691 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31326326049) (Tr.node (17179869184, 30209445738) (Tr.node
    (17179869184, 29607192627) (Tr.node (17179869184, 29450117838) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29504462657) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29961676537) (Tr.node (17179869184, 29476411249) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29550498095) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30599666687) (Tr.node (17179869184, 29753016311) (Tr.node (17179869184,
    29456582434) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524332510) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30075163362) (Tr.node (17179869184, 29500794552)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29562835107) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40010156840)`. -/
def tailBranch101692 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40010156840) tailBranch98107 tailBranch101691

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch101705 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31314679295) (Tr.node (17179869184, 30207749483) (Tr.node
    (17179869184, 29607173533) (Tr.node (17179869184, 29450117651) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29504444389) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29961418717) (Tr.node (17179869184, 29476387516) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29550430628) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30599002604) (Tr.node (17179869184, 29752377647) (Tr.node (17179869184,
    29456578950) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524332173) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30074498428) (Tr.node (17179869184, 29500725842)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29562658605) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39993822616)`. -/
def tailBranch101706 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39993822616) tailBranch98121 tailBranch101705

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch101719 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31299945668) (Tr.node (17179869184, 30206324410) (Tr.node
    (17179869184, 29607162509) (Tr.node (17179869184, 29450117464) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29504430493) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29961103830) (Tr.node (17179869184, 29476367771) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29550350644) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30598003698) (Tr.node (17179869184, 29751671427) (Tr.node (17179869184,
    29456576751) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524331835) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30073709385) (Tr.node (17179869184, 29500664883)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29562482144) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39993471332)`. -/
def tailBranch101720 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39993471332) tailBranch98135 tailBranch101719

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch101733 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31281773356) (Tr.node (17179869184, 30205146637) (Tr.node
    (17179869184, 29607157350) (Tr.node (17179869184, 29450116857) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29504412233) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29960726222) (Tr.node (17179869184, 29476344045) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29550270677) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30597340474) (Tr.node (17179869184, 29751033137) (Tr.node (17179869184,
    29456573268) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524331833) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30072785746) (Tr.node (17179869184, 29500596196)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29562327967) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39993122096)`. -/
def tailBranch101734 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39993122096) tailBranch98149 tailBranch101733

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch101747 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31263627592) (Tr.node (17179869184, 30203969553) (Tr.node
    (17179869184, 29607152193) (Tr.node (17179869184, 29450116250) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29504393976) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29960348752) (Tr.node (17179869184, 29476320323) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29550190726) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30596677804) (Tr.node (17179869184, 29750395043) (Tr.node (17179869184,
    29456569786) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524331831) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30071862524) (Tr.node (17179869184, 29500527520)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29562173827) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39992774885)`. -/
def tailBranch101748 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39992774885) tailBranch98163 tailBranch101747

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch101761 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31248948902) (Tr.node (17179869184, 30202547282) (Tr.node
    (17179869184, 29607147037) (Tr.node (17179869184, 29450116063) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29504375722) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29960034166) (Tr.node (17179869184, 29476292258) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29550097211) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30596015688) (Tr.node (17179869184, 29749821366) (Tr.node (17179869184,
    29456564725) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524331494) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30071074430) (Tr.node (17179869184, 29500450660)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29562040448) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39985154378)`. -/
def tailBranch101762 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39985154378) tailBranch98177 tailBranch101761

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch101775 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31234291593) (Tr.node (17179869184, 30201125843) (Tr.node
    (17179869184, 29607145540) (Tr.node (17179869184, 29450116056) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29504352514) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29959776699) (Tr.node (17179869184, 29476259486) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29550017291) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30595619531) (Tr.node (17179869184, 29749308642) (Tr.node (17179869184,
    29456557792) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524330038) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30070410670) (Tr.node (17179869184, 29500373813)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29561926322) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39948286605)`. -/
def tailBranch101776 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39948286605) tailBranch98191 tailBranch101775

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch101789 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31222716910) (Tr.node (17179869184, 30199950549) (Tr.node
    (17179869184, 29607140388) (Tr.node (17179869184, 29450115869) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29504334266) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29959570597) (Tr.node (17179869184, 29476226719) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29549949894) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30595421131) (Tr.node (17179869184, 29748735338) (Tr.node (17179869184,
    29456548695) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524329701) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30069747209) (Tr.node (17179869184, 29500305167)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29561793011) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39911628905)`. -/
def tailBranch101790 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39911628905) tailBranch98205 tailBranch101789

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch101803 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31211159038) (Tr.node (17179869184, 30198775942) (Tr.node
    (17179869184, 29607135237) (Tr.node (17179869184, 29450115682) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29504316021) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29959364571) (Tr.node (17179869184, 29476193956) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29549882512) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30595222896) (Tr.node (17179869184, 29748162210) (Tr.node (17179869184,
    29456539599) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524329364) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30069084046) (Tr.node (17179869184, 29500236532)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29561659731) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39875178899)`. -/
def tailBranch101804 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39875178899) tailBranch98219 tailBranch101803

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch101817 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31202305316) (Tr.node (17179869184, 30197823596) (Tr.node
    (17179869184, 29607124247) (Tr.node (17179869184, 29450115495) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29504292827) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29959107425) (Tr.node (17179869184, 29476156127) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29549802647) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30594828113) (Tr.node (17179869184, 29747589258) (Tr.node (17179869184,
    29456532668) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524329362) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30068421181) (Tr.node (17179869184, 29500167908)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29561505796) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39867422529)`. -/
def tailBranch101818 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39867422529) tailBranch98233 tailBranch101817

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch101831 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31195789645) (Tr.node (17179869184, 30197070004) (Tr.node
    (17179869184, 29607113260) (Tr.node (17179869184, 29450114889) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29504264094) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29958850373) (Tr.node (17179869184, 29476123373) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29549709247) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30594630072) (Tr.node (17179869184, 29747016483) (Tr.node (17179869184,
    29456523575) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524328912) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30067635089) (Tr.node (17179869184, 29500091113)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29561372574) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39867236843)`. -/
def tailBranch101832 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39867236843) tailBranch98247 tailBranch101831

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch101845 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31186965145) (Tr.node (17179869184, 30196316851) (Tr.node
    (17179869184, 29607108110) (Tr.node (17179869184, 29450113624) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29504240907) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29958536629) (Tr.node (17179869184, 29476095328) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29549629413) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30594561417) (Tr.node (17179869184, 29746504475) (Tr.node (17179869184,
    29456516646) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524328910) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30066715394) (Tr.node (17179869184, 29500005691)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29561239383) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39859665570)`. -/
def tailBranch101846 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39859665570) tailBranch98261 tailBranch101845

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch101859 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31178153388) (Tr.node (17179869184, 30195564136) (Tr.node
    (17179869184, 29607102963) (Tr.node (17179869184, 29450112359) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29504217724) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29958222999) (Tr.node (17179869184, 29476067288) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29549549596) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30594492818) (Tr.node (17179869184, 29745992625) (Tr.node (17179869184,
    29456509719) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524328908) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30065796113) (Tr.node (17179869184, 29499920283)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29561106223) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39852136244)`. -/
def tailBranch101860 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39852136244) tailBranch98275 tailBranch101859

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch101873 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31169354337) (Tr.node (17179869184, 30194986355) (Tr.node
    (17179869184, 29607091988) (Tr.node (17179869184, 29450110196) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29504199491) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29957847127) (Tr.node (17179869184, 29476034550) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29549482272) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30594486506) (Tr.node (17179869184, 29745538067) (Tr.node (17179869184,
    29456504661) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524328906) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30064733015) (Tr.node (17179869184, 29499834888)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29560952447) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39817736109)`. -/
def tailBranch101874 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39817736109) tailBranch98289 tailBranch101873

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch101887 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31162866971) (Tr.node (17179869184, 30194560242) (Tr.node
    (17179869184, 29607073010) (Tr.node (17179869184, 29450106896) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29504181260) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29957403432) (Tr.node (17179869184, 29475996753) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29549426372) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30594480199) (Tr.node (17179869184, 29745026549) (Tr.node (17179869184,
    29456499604) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524328456) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30063814495) (Tr.node (17179869184, 29499758138)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29560819344) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39737595750)`. -/
def tailBranch101888 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39737595750) tailBranch98303 tailBranch101887

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch101901 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31158334557) (Tr.node (17179869184, 30194134377) (Tr.node
    (17179869184, 29607043860) (Tr.node (17179869184, 29450102218) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29504158091) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29957027810) (Tr.node (17179869184, 29475964024) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29549359078) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30594469689) (Tr.node (17179869184, 29744454749) (Tr.node (17179869184,
    29456496123) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524326779) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30062752417) (Tr.node (17179869184, 29499681400)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29560705415) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39703372985)`. -/
def tailBranch101902 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39703372985) tailBranch98317 tailBranch101901

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch101915 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31153808650) (Tr.node (17179869184, 30193708760) (Tr.node
    (17179869184, 29607014717) (Tr.node (17179869184, 29450097542) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29504134926) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29956652325) (Tr.node (17179869184, 29475931300) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29549291798) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30594459188) (Tr.node (17179869184, 29743883125) (Tr.node (17179869184,
    29456492642) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524325102) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30061690815) (Tr.node (17179869184, 29499604674)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29560591512) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39669335710)`. -/
def tailBranch101916 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39669335710) tailBranch98331 tailBranch101915

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch101929 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31150879658) (Tr.node (17179869184, 30193132604) (Tr.node
    (17179869184, 29606973239) (Tr.node (17179869184, 29450092866) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29504116704) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29956276976) (Tr.node (17179869184, 29475893520) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29549235930) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30594452944) (Tr.node (17179869184, 29743372042) (Tr.node (17179869184,
    29456489161) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524324653) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30060773405) (Tr.node (17179869184, 29499519337)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29560495276) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39661549026)`. -/
def tailBranch101930 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39661549026) tailBranch98345 tailBranch101929

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch101943 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31149198404) (Tr.node (17179869184, 30192707400) (Tr.node
    (17179869184, 29606944109) (Tr.node (17179869184, 29450088191) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29504093548) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29955963902) (Tr.node (17179869184, 29475850325) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29549168680) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30594446705) (Tr.node (17179869184, 29742861116) (Tr.node (17179869184,
    29456484108) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524322977) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30059712819) (Tr.node (17179869184, 29499442634)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29560415212) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39628064923)`. -/
def tailBranch101944 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39628064923) tailBranch98359 tailBranch101943

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch101957 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31148418680) (Tr.node (17179869184, 30192132006) (Tr.node
    (17179869184, 29606914986) (Tr.node (17179869184, 29450084892) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29504070396) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29955707418) (Tr.node (17179869184, 29475812557) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29549112832) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30594436291) (Tr.node (17179869184, 29742407276) (Tr.node (17179869184,
    29456477189) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524319296) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30058796168) (Tr.node (17179869184, 29499374102)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29560319025) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39620272119)`. -/
def tailBranch101958 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39620272119) tailBranch98373 tailBranch101957

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch101971 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31147640070) (Tr.node (17179869184, 30191556947) (Tr.node
    (17179869184, 29606885871) (Tr.node (17179869184, 29450081593) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29504047247) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29955451027) (Tr.node (17179869184, 29475774793) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29549056996) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30594425886) (Tr.node (17179869184, 29741953575) (Tr.node (17179869184,
    29456470272) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524315616) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30057879927) (Tr.node (17179869184, 29499305580)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29560222861) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39612520656)`. -/
def tailBranch101972 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39612520656) tailBranch98387 tailBranch101971

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch101985 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31145969047) (Tr.node (17179869184, 30190982220) (Tr.node
    (17179869184, 29606856764) (Tr.node (17179869184, 29450079431) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29504029035) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29955138337) (Tr.node (17179869184, 29475737036) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29549001172) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30594419709) (Tr.node (17179869184, 29741443155) (Tr.node (17179869184,
    29456461198) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524309156) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30057096897) (Tr.node (17179869184, 29499244765)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29560142845) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39604810097)`. -/
def tailBranch101986 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39604810097) tailBranch98401 tailBranch101985

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch101999 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31144300402) (Tr.node (17179869184, 30190557760) (Tr.node
    (17179869184, 29606837808) (Tr.node (17179869184, 29450078165) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29504015165) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29954825762) (Tr.node (17179869184, 29475704336) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29548933986) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30594409351) (Tr.node (17179869184, 29740989716) (Tr.node (17179869184,
    29456454282) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524302696) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30056436515) (Tr.node (17179869184, 29499191194)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29560077489) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39572561351)`. -/
def tailBranch102000 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39572561351) tailBranch98415 tailBranch101999

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch102013 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31143523055) (Tr.node (17179869184, 30190260704) (Tr.node
    (17179869184, 29606818857) (Tr.node (17179869184, 29450076004) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29504001298) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29954451396) (Tr.node (17179869184, 29475676329) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29548878182) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30594399001) (Tr.node (17179869184, 29740479627) (Tr.node (17179869184,
    29456449230) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524299018) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30055888244) (Tr.node (17179869184, 29499130400)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29560025305) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39499450992)`. -/
def tailBranch102014 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39499450992) tailBranch98429 tailBranch102013

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch102027 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31142746812) (Tr.node (17179869184, 30189963820) (Tr.node
    (17179869184, 29606799911) (Tr.node (17179869184, 29450073842) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503987434) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29954077167) (Tr.node (17179869184, 29475648326) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29548822390) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30594388660) (Tr.node (17179869184, 29739969694) (Tr.node (17179869184,
    29456444180) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524295340) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30055340218) (Tr.node (17179869184, 29499069614)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29559973132) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39426720428)`. -/
def tailBranch102028 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39426720428) tailBranch98443 tailBranch102027

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 55937245030)`. -/
def tailBranch102029 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 55937245030) tailBranch102028 tailBranch100236

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch102041 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31141088249) (Tr.node (17179869184, 30189540256) (Tr.node
    (17179869184, 29606788936) (Tr.node (17179869184, 29450072577) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503973571) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29953635680) (Tr.node (17179869184, 29475620328) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29548776917) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30594382574) (Tr.node (17179869184, 29739399853) (Tr.node (17179869184,
    29456437267) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524293664) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30054792436) (Tr.node (17179869184, 29499001153)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29559907829) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39297944429)`. -/
def tailBranch102042 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39297944429) tailBranch98457 tailBranch102041

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 55062831137)`. -/
def tailBranch102043 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 55062831137) tailBranch102042 tailBranch100250

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch102055 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31140313188) (Tr.node (17179869184, 30188967748) (Tr.node
    (17179869184, 29606783767) (Tr.node (17179869184, 29450071970) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503963457) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29953194354) (Tr.node (17179869184, 29475592333) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29548731453) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30594372280) (Tr.node (17179869184, 29738890215) (Tr.node (17179869184,
    29456430355) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524293212) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30054346082) (Tr.node (17179869184, 29498940386)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29559827928) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39225713605)`. -/
def tailBranch102056 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39225713605) tailBranch98471 tailBranch102055

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54832648480)`. -/
def tailBranch102057 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54832648480) tailBranch102056 tailBranch100264

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch102069 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31140088464) (Tr.node (17179869184, 30188544593) (Tr.node
    (17179869184, 29606772800) (Tr.node (17179869184, 29450071362) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503956499) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29952680323) (Tr.node (17179869184, 29475559660) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29548675701) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30594293519) (Tr.node (17179869184, 29738380732) (Tr.node (17179869184,
    29456421291) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524293210) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30053990704) (Tr.node (17179869184, 29498886852)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29559762651) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39098580488)`. -/
def tailBranch102070 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39098580488) tailBranch98485 tailBranch102069

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54831211280)`. -/
def tailBranch102071 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54831211280) tailBranch102070 tailBranch100278

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch102083 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31139864057) (Tr.node (17179869184, 30188121683) (Tr.node
    (17179869184, 29606761835) (Tr.node (17179869184, 29450070755) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503949543) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29952166479) (Tr.node (17179869184, 29475526992) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29548619960) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30594214823) (Tr.node (17179869184, 29737871406) (Tr.node (17179869184,
    29456412228) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524293207) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30053635483) (Tr.node (17179869184, 29498833326)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29559697390) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 38972094362)`. -/
def tailBranch102084 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 38972094362) tailBranch98499 tailBranch102083

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54829795061)`. -/
def tailBranch102085 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54829795061) tailBranch102084 tailBranch100292

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch102097 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31139094279) (Tr.node (17179869184, 30187550351) (Tr.node
    (17179869184, 29606756668) (Tr.node (17179869184, 29450070567) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503945153) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29951725582) (Tr.node (17179869184, 29475489287) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29548564230) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30594204495) (Tr.node (17179869184, 29737302319) (Tr.node (17179869184,
    29456405319) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524292879) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30053189811) (Tr.node (17179869184, 29498786571)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29559632144) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 38776825810)`. -/
def tailBranch102098 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 38776825810) tailBranch98513 tailBranch102097

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54621143406)`. -/
def tailBranch102099 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54621143406) tailBranch102098 tailBranch100306

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch102111 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31137456171) (Tr.node (17179869184, 30186979347) (Tr.node
    (17179869184, 29606745712) (Tr.node (17179869184, 29450069960) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503938199) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29951212138) (Tr.node (17179869184, 29475446185) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29548508513) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30594198569) (Tr.node (17179869184, 29736670197) (Tr.node (17179869184,
    29456400270) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524291451) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30052643532) (Tr.node (17179869184, 29498746127)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29559552328) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 38582540984)`. -/
def tailBranch102112 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 38582540984) tailBranch98527 tailBranch102111

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54619290608)`. -/
def tailBranch102113 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54619290608) tailBranch102112 tailBranch100320

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch102125 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31135820364) (Tr.node (17179869184, 30186557010) (Tr.node
    (17179869184, 29606726820) (Tr.node (17179869184, 29450069771) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503931247) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29950771535) (Tr.node (17179869184, 29475397328) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29548463088) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30594133397) (Tr.node (17179869184, 29736101439) (Tr.node (17179869184,
    29456393363) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524290022) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30052198213) (Tr.node (17179869184, 29498699388)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29559487109) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 38306383649)`. -/
def tailBranch102126 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 38306383649) tailBranch98541 tailBranch102125

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54490319955)`. -/
def tailBranch102127 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54490319955) tailBranch102126 tailBranch100334

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch102139 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31134186854) (Tr.node (17179869184, 30186134916) (Tr.node
    (17179869184, 29606707933) (Tr.node (17179869184, 29450069583) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503924296) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29950331092) (Tr.node (17179869184, 29475348478) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29548417672) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30594068277) (Tr.node (17179869184, 29735532855) (Tr.node (17179869184,
    29456386457) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524288594) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30051753093) (Tr.node (17179869184, 29498652656)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29559421905) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 38031603663)`. -/
def tailBranch102140 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 38031603663) tailBranch98555 tailBranch102139

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54363128265)`. -/
def tailBranch102141 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54363128265) tailBranch102140 tailBranch100348

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch102153 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31133418427) (Tr.node (17179869184, 30185713065) (Tr.node
    (17179869184, 29606696981) (Tr.node (17179869184, 29450069575) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503914198) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29949957825) (Tr.node (17179869184, 29475293516) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29548381492) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30594003211) (Tr.node (17179869184, 29734901353) (Tr.node (17179869184,
    29456381410) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524285295) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30051207637) (Tr.node (17179869184, 29498605932)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29559342153) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37839467127)`. -/
def tailBranch102154 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37839467127) tailBranch98569 tailBranch102153

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53815961573)`. -/
def tailBranch102155 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53815961573) tailBranch102154 tailBranch100362

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch102167 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31133191629) (Tr.node (17179869184, 30185143650) (Tr.node
    (17179869184, 29606678106) (Tr.node (17179869184, 29450069509) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503900367) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29949646138) (Tr.node (17179869184, 29475238562) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29548336098) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30593997237) (Tr.node (17179869184, 29734203672) (Tr.node (17179869184,
    29456374506) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524283868) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30050662423) (Tr.node (17179869184, 29498552463)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29559246395) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37714633271)`. -/
def tailBranch102168 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37714633271) tailBranch98583 tailBranch102167

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53688516837)`. -/
def tailBranch102169 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53688516837) tailBranch102168 tailBranch100376

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch102181 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31132426328) (Tr.node (17179869184, 30184722205) (Tr.node
    (17179869184, 29606667159) (Tr.node (17179869184, 29450069149) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503890271) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29949334564) (Tr.node (17179869184, 29475183616) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29548280449) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30593987194) (Tr.node (17179869184, 29733506204) (Tr.node (17179869184,
    29456367603) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524283539) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30050217811) (Tr.node (17179869184, 29498505753)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29559166676) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37642198939)`. -/
def tailBranch102182 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37642198939) tailBranch98597 tailBranch102181

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53562760162)`. -/
def tailBranch102183 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53562760162) tailBranch102182 tailBranch100390

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch102195 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31131662095) (Tr.node (17179869184, 30184301002) (Tr.node
    (17179869184, 29606656214) (Tr.node (17179869184, 29450068789) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503880177) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29949023102) (Tr.node (17179869184, 29475128678) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29548224812) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30593977158) (Tr.node (17179869184, 29732808948) (Tr.node (17179869184,
    29456360700) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524283210) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30049773396) (Tr.node (17179869184, 29498459049)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29559086976) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37570118810)`. -/
def tailBranch102196 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37570118810) tailBranch98611 tailBranch102195

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53438647411)`. -/
def tailBranch102197 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53438647411) tailBranch102196 tailBranch100404

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch102209 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31131435188) (Tr.node (17179869184, 30183732751) (Tr.node
    (17179869184, 29606645272) (Tr.node (17179869184, 29450067897) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503866355) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29948650445) (Tr.node (17179869184, 29475079861) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29548179442) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30593971244) (Tr.node (17179869184, 29732042347) (Tr.node (17179869184,
    29456351651) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524282881) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30049229002) (Tr.node (17179869184, 29498418643)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558991293) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37535624757)`. -/
def tailBranch102210 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37535624757) tailBranch98625 tailBranch102209

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53438612564)`. -/
def tailBranch102211 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53438612564) tailBranch102210 tailBranch100418

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch102223 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31131428852) (Tr.node (17179869184, 30182995681) (Tr.node
    (17179869184, 29606626425) (Tr.node (17179869184, 29450067537) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503848222) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29948211158) (Tr.node (17179869184, 29475024939) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29548143289) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30593961253) (Tr.node (17179869184, 29731345497) (Tr.node (17179869184,
    29456344751) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524281455) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30048684848) (Tr.node (17179869184, 29498378244)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558895632) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37524855622)`. -/
def tailBranch102224 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37524855622) tailBranch98639 tailBranch102223

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53320795053)`. -/
def tailBranch102225 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53320795053) tailBranch102224 tailBranch100432

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch102237 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31131203099) (Tr.node (17179869184, 30182068099) (Tr.node
    (17179869184, 29606615487) (Tr.node (17179869184, 29450066644) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503834404) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29947699819) (Tr.node (17179869184, 29474963557) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29548107143) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30593955371) (Tr.node (17179869184, 29730579385) (Tr.node (17179869184,
    29456337851) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524278163) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30048240941) (Tr.node (17179869184, 29498331565)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558815980) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37514138387)`. -/
def tailBranch102238 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37514138387) tailBranch98653 tailBranch102237

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 52853490187)`. -/
def tailBranch102239 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 52853490187) tailBranch102238 tailBranch100446

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch102251 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130977659) (Tr.node (17179869184, 30181141049) (Tr.node
    (17179869184, 29606604552) (Tr.node (17179869184, 29450065753) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503820588) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29947188664) (Tr.node (17179869184, 29474902184) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29548071005) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30593949493) (Tr.node (17179869184, 29729813506) (Tr.node (17179869184,
    29456330952) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524274872) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30047797230) (Tr.node (17179869184, 29498284893)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558736347) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37503472554)`. -/
def tailBranch102252 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37503472554) tailBranch98667 tailBranch102251

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 52391990500)`. -/
def tailBranch102253 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 52391990500) tailBranch102252 tailBranch100460

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch102265 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130971174) (Tr.node (17179869184, 30180405040) (Tr.node
    (17179869184, 29606585724) (Tr.node (17179869184, 29450064861) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503806775) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29946600102) (Tr.node (17179869184, 29474847285) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29548043029) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30593943620) (Tr.node (17179869184, 29728975175) (Tr.node (17179869184,
    29456321909) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524271581) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30047253893) (Tr.node (17179869184, 29498231492)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558671244) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37502930838)`. -/
def tailBranch102266 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37502930838) tailBranch98681 tailBranch102265

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 51936153529)`. -/
def tailBranch102267 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 51936153529) tailBranch102266 tailBranch100474

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch102279 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130964698) (Tr.node (17179869184, 30179669453) (Tr.node
    (17179869184, 29606556877) (Tr.node (17179869184, 29450064501) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503796688) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29945928740) (Tr.node (17179869184, 29474798498) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29548006907) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30593933748) (Tr.node (17179869184, 29728209741) (Tr.node (17179869184,
    29456310433) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524265657) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30046600950) (Tr.node (17179869184, 29498178099)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558619203) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37499798650)`. -/
def tailBranch102280 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37499798650) tailBranch98695 tailBranch102279

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 51815659838)`. -/
def tailBranch102281 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 51815659838) tailBranch102280 tailBranch100488

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch102293 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130867420) (Tr.node (17179869184, 30178744224) (Tr.node
    (17179869184, 29606538057) (Tr.node (17179869184, 29450064435) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503789742) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29945340574) (Tr.node (17179869184, 29474749718) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29547961606) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30593927906) (Tr.node (17179869184, 29727444541) (Tr.node (17179869184,
    29456296235) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524256333) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30045948297) (Tr.node (17179869184, 29498117530)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558578759) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37499279262)`. -/
def tailBranch102294 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37499279262) tailBranch98709 tailBranch102293

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 51375901540)`. -/
def tailBranch102295 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 51375901540) tailBranch102294 tailBranch100502

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch102307 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130770276) (Tr.node (17179869184, 30177819525) (Tr.node
    (17179869184, 29606519242) (Tr.node (17179869184, 29450064370) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503782796) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29944752620) (Tr.node (17179869184, 29474700945) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29547916313) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30593922069) (Tr.node (17179869184, 29726679574) (Tr.node (17179869184,
    29456282038) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524247011) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30045295932) (Tr.node (17179869184, 29498056970)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558538325) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37498762318)`. -/
def tailBranch102308 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37498762318) tailBranch98723 tailBranch102307

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50941347603)`. -/
def tailBranch102309 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50941347603) tailBranch102308 tailBranch100516

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch102321 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130673266) (Tr.node (17179869184, 30176683962) (Tr.node
    (17179869184, 29606490424) (Tr.node (17179869184, 29450064304) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503778406) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29944242252) (Tr.node (17179869184, 29474646081) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29547860811) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30593858719) (Tr.node (17179869184, 29725914839) (Tr.node (17179869184,
    29456267844) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524241089) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30044753417) (Tr.node (17179869184, 29497988785)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558508018) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37495755268)`. -/
def tailBranch102322 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37495755268) tailBranch98737 tailBranch102321

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50819982877)`. -/
def tailBranch102323 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50819982877) tailBranch102322 tailBranch100530

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch102335 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130576390) (Tr.node (17179869184, 30175549048) (Tr.node
    (17179869184, 29606461614) (Tr.node (17179869184, 29450064296) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503775987) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29943654750) (Tr.node (17179869184, 29474597321) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29547794068) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30593852870) (Tr.node (17179869184, 29725219520) (Tr.node (17179869184,
    29456250641) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524231771) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30044101680) (Tr.node (17179869184, 29497920611)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558467604) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37478414075)`. -/
def tailBranch102336 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37478414075) tailBranch98751 tailBranch102335

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50817983282)`. -/
def tailBranch102337 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50817983282) tailBranch102336 tailBranch100544

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch102349 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130570299) (Tr.node (17179869184, 30174625704) (Tr.node
    (17179869184, 29606442809) (Tr.node (17179869184, 29450064110) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503771599) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29943067461) (Tr.node (17179869184, 29474542473) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29547738587) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30593789692) (Tr.node (17179869184, 29724455272) (Tr.node (17179869184,
    29456236451) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524225851) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30043330820) (Tr.node (17179869184, 29497844365)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558427200) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37435224331)`. -/
def tailBranch102350 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37435224331) tailBranch98765 tailBranch102349

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50754478517)`. -/
def tailBranch102351 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50754478517) tailBranch102350 tailBranch100558

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch102363 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130564217) (Tr.node (17179869184, 30173702887) (Tr.node
    (17179869184, 29606424009) (Tr.node (17179869184, 29450063923) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503767212) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29942480383) (Tr.node (17179869184, 29474487634) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29547683117) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30593726566) (Tr.node (17179869184, 29723691257) (Tr.node (17179869184,
    29456222262) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524219933) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30042560300) (Tr.node (17179869184, 29497768132)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558386805) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37392234079)`. -/
def tailBranch102364 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37392234079) tailBranch98779 tailBranch102363

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50691691336)`. -/
def tailBranch102365 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50691691336) tailBranch102364 tailBranch100572

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch102377 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130558143) (Tr.node (17179869184, 30172570167) (Tr.node
    (17179869184, 29606395227) (Tr.node (17179869184, 29450063321) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503764793) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29941810928) (Tr.node (17179869184, 29474426353) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29547627659) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30593720688) (Tr.node (17179869184, 29722996531) (Tr.node (17179869184,
    29456210794) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524214015) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30041909325) (Tr.node (17179869184, 29497683380)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558356520) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37312568161)`. -/
def tailBranch102378 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37312568161) tailBranch98793 tailBranch102377

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50690294537)`. -/
def tailBranch102379 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50690294537) tailBranch102378 tailBranch100586

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch102391 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130342318) (Tr.node (17179869184, 30171648288) (Tr.node
    (17179869184, 29606376434) (Tr.node (17179869184, 29450063135) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503762375) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29941053755) (Tr.node (17179869184, 29474358275) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29547582411) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30593714815) (Tr.node (17179869184, 29722233001) (Tr.node (17179869184,
    29456201757) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524210725) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30041367731) (Tr.node (17179869184, 29497607169)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558316146) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37185493764)`. -/
def tailBranch102392 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37185493764) tailBranch98807 tailBranch102391

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50688913173)`. -/
def tailBranch102393 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50688913173) tailBranch102392 tailBranch100600

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch102405 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130336178) (Tr.node (17179869184, 30170726934) (Tr.node
    (17179869184, 29606347671) (Tr.node (17179869184, 29450062533) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503761343) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29940384751) (Tr.node (17179869184, 29474290206) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29547526978) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30593705318) (Tr.node (17179869184, 29721397465) (Tr.node (17179869184,
    29456190293) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524204810) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30040925381) (Tr.node (17179869184, 29497530970)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558285873) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37000576351)`. -/
def tailBranch102406 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37000576351) tailBranch98821 tailBranch102405

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50631215612)`. -/
def tailBranch102407 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50631215612) tailBranch102406 tailBranch100614

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch102419 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130330046) (Tr.node (17179869184, 30169806104) (Tr.node
    (17179869184, 29606318915) (Tr.node (17179869184, 29450061932) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503760312) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29939715988) (Tr.node (17179869184, 29474222147) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29547471556) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30593695829) (Tr.node (17179869184, 29720562182) (Tr.node (17179869184,
    29456178831) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524198896) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30040483227) (Tr.node (17179869184, 29497454783)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558255606) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 36816497568)`. -/
def tailBranch102420 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 36816497568) tailBranch98835 tailBranch102419

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50574141820)`. -/
def tailBranch102421 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50574141820) tailBranch102420 tailBranch100628

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch102433 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130116079) (Tr.node (17179869184, 30169073802) (Tr.node
    (17179869184, 29606300133) (Tr.node (17179869184, 29450061745) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503757895) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29939047465) (Tr.node (17179869184, 29474154099) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29547404927) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30593690012) (Tr.node (17179869184, 29719651741) (Tr.node (17179869184,
    29456167369) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524192983) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30040130131) (Tr.node (17179869184, 29497370090)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558233981) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 36565069206)`. -/
def tailBranch102434 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 36565069206) tailBranch98849 tailBranch102433

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50318197363)`. -/
def tailBranch102435 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50318197363) tailBranch102434 tailBranch100642

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch102447 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130109882) (Tr.node (17179869184, 30168154133) (Tr.node
    (17179869184, 29606271395) (Tr.node (17179869184, 29450061558) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503753515) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29938291479) (Tr.node (17179869184, 29474078903) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29547349526) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30593627679) (Tr.node (17179869184, 29718741577) (Tr.node (17179869184,
    29456158337) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524183685) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30039856023) (Tr.node (17179869184, 29497276442)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558203730) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 36382363349)`. -/
def tailBranch102448 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 36382363349) tailBranch98863 tailBranch102447

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 49729520818)`. -/
def tailBranch102449 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 49729520818) tailBranch102448 tailBranch100656

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch102461 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130103693) (Tr.node (17179869184, 30167026027) (Tr.node
    (17179869184, 29606242665) (Tr.node (17179869184, 29450060957) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503746592) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29937535764) (Tr.node (17179869184, 29474010873) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29547304315) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30593621851) (Tr.node (17179869184, 29717753113) (Tr.node (17179869184,
    29456146879) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524177774) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30039503274) (Tr.node (17179869184, 29497173393)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558182113) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 36256965421)`. -/
def tailBranch102462 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 36256965421) tailBranch98877 tailBranch102461

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 48682784597)`. -/
def tailBranch102463 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 48682784597) tailBranch102462 tailBranch100670

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch102475 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130097512) (Tr.node (17179869184, 30165898562) (Tr.node
    (17179869184, 29606213942) (Tr.node (17179869184, 29450060356) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503739670) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29936780320) (Tr.node (17179869184, 29473942853) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29547259113) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30593616027) (Tr.node (17179869184, 29716764950) (Tr.node (17179869184,
    29456135423) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524171863) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30039150681) (Tr.node (17179869184, 29497070361)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558160500) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 36132126061)`. -/
def tailBranch102476 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 36132126061) tailBranch98891 tailBranch102475

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 47646895579)`. -/
def tailBranch102477 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 47646895579) tailBranch102476 tailBranch100684

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch102489 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130005929) (Tr.node (17179869184, 30164980234) (Tr.node
    (17179869184, 29606195172) (Tr.node (17179869184, 29450059105) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503735291) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29936112666) (Tr.node (17179869184, 29473881636) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29547213920) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30593553982) (Tr.node (17179869184, 29715855567) (Tr.node (17179869184,
    29456126393) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524162572) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30038876870) (Tr.node (17179869184, 29496957485)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558146068) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 36007840313)`. -/
def tailBranch102490 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 36007840313) tailBranch98905 tailBranch102489

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 47068293000)`. -/
def tailBranch102491 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 47068293000) tailBranch102490 tailBranch100698

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch102503 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31129914470) (Tr.node (17179869184, 30164249407) (Tr.node
    (17179869184, 29606184242) (Tr.node (17179869184, 29450058504) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503732875) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29935357797) (Tr.node (17179869184, 29473826861) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29547158572) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30593491986) (Tr.node (17179869184, 29715021647) (Tr.node (17179869184,
    29456114940) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524153282) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30038671836) (Tr.node (17179869184, 29496844626)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558137368) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35829168689)`. -/
def tailBranch102504 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35829168689) tailBranch98919 tailBranch102503

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 46495564660)`. -/
def tailBranch102505 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 46495564660) tailBranch102504 tailBranch100712

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch102517 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31129908475) (Tr.node (17179869184, 30163684518) (Tr.node
    (17179869184, 29606179043) (Tr.node (17179869184, 29450058318) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503730460) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29934690591) (Tr.node (17179869184, 29473765662) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29547092044) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30593430040) (Tr.node (17179869184, 29714259880) (Tr.node (17179869184,
    29456100778) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524147374) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30038466893) (Tr.node (17179869184, 29496741639)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558122943) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35705756599)`. -/
def tailBranch102518 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35705756599) tailBranch98933 tailBranch102517

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45928592482)`. -/
def tailBranch102519 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45928592482) tailBranch102518 tailBranch100726

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch102531 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31129902488) (Tr.node (17179869184, 30163119949) (Tr.node
    (17179869184, 29606173845) (Tr.node (17179869184, 29450058131) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503728044) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29934023625) (Tr.node (17179869184, 29473704472) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29547025530) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30593368144) (Tr.node (17179869184, 29713498344) (Tr.node (17179869184,
    29456086617) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524141467) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30038262040) (Tr.node (17179869184, 29496638669)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558108522) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35582884607)`. -/
def tailBranch102532 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35582884607) tailBranch98947 tailBranch102531

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45367261911)`. -/
def tailBranch102533 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45367261911) tailBranch102532 tailBranch100740

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch102545 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31129695072) (Tr.node (17179869184, 30162699669) (Tr.node
    (17179869184, 29606162927) (Tr.node (17179869184, 29450057530) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503727012) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29933269632) (Tr.node (17179869184, 29473643291) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29546946819) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30593362259) (Tr.node (17179869184, 29712805614) (Tr.node (17179869184,
    29456069460) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524132184) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30038057277) (Tr.node (17179869184, 29496525866)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558094104) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35504360313)`. -/
def tailBranch102546 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35504360313) tailBranch98961 tailBranch102545

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45108774239)`. -/
def tailBranch102547 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45108774239) tailBranch102546 tailBranch100754

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch102559 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31129002071) (Tr.node (17179869184, 30162402297) (Tr.node
    (17179869184, 29606157731) (Tr.node (17179869184, 29450056281) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503726783) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29932515910) (Tr.node (17179869184, 29473575336) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29546880331) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30593353216) (Tr.node (17179869184, 29712178394) (Tr.node (17179869184,
    29456052306) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524122903) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30037911166) (Tr.node (17179869184, 29496422926)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558085409) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35460041032)`. -/
def tailBranch102560 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35460041032) tailBranch98975 tailBranch102559

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45034626924)`. -/
def tailBranch102561 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45034626924) tailBranch102560 tailBranch100768

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch102573 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31127541622) (Tr.node (17179869184, 30161982568) (Tr.node
    (17179869184, 29606146821) (Tr.node (17179869184, 29450055031) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503726779) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29931669961) (Tr.node (17179869184, 29473514172) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29546801655) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30593282128) (Tr.node (17179869184, 29711551365) (Tr.node (17179869184,
    29456035154) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524116998) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30037706610) (Tr.node (17179869184, 29496320003)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558071000) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35440040791)`. -/
def tailBranch102574 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35440040791) tailBranch98989 tailBranch102573

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45032967219)`. -/
def tailBranch102575 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45032967219) tailBranch102574 tailBranch100782

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch102587 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31126083136) (Tr.node (17179869184, 30161563077) (Tr.node
    (17179869184, 29606135914) (Tr.node (17179869184, 29450053782) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503726776) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29930824316) (Tr.node (17179869184, 29473453016) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29546722995) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30593211097) (Tr.node (17179869184, 29710924525) (Tr.node (17179869184,
    29456018005) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524111095) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30037502144) (Tr.node (17179869184, 29496217095)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558056593) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35420126572)`. -/
def tailBranch102588 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35420126572) tailBranch99003 tailBranch102587

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45031323397)`. -/
def tailBranch102589 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45031323397) tailBranch102588 tailBranch100796

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch102601 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31125391244) (Tr.node (17179869184, 30161266082) (Tr.node
    (17179869184, 29606130719) (Tr.node (17179869184, 29450051649) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503726547) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29929978973) (Tr.node (17179869184, 29473391870) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29546631136) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30593019629) (Tr.node (17179869184, 29710232694) (Tr.node (17179869184,
    29455997576) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524101820) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30037356179) (Tr.node (17179869184, 29496123590)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558042190) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35414789905)`. -/
def tailBranch102602 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35414789905) tailBranch99017 tailBranch102601

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44997704789)`. -/
def tailBranch102603 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44997704789) tailBranch102602 tailBranch100810

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch102615 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31125182461) (Tr.node (17179869184, 30161070384) (Tr.node
    (17179869184, 29606119819) (Tr.node (17179869184, 29450050400) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503726544) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29929036295) (Tr.node (17179869184, 29473337151) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29546539295) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30592948638) (Tr.node (17179869184, 29709472709) (Tr.node (17179869184,
    29455973582) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524088417) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30037258840) (Tr.node (17179869184, 29496020716)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558020648) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35409475997)`. -/
def tailBranch102616 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35409475997) tailBranch99031 tailBranch102615

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44996256144)`. -/
def tailBranch102617 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44996256144) tailBranch102616 tailBranch100824

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch102629 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31124973956) (Tr.node (17179869184, 30160773788) (Tr.node
    (17179869184, 29606101128) (Tr.node (17179869184, 29450048268) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503726189) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29927991057) (Tr.node (17179869184, 29473288501) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29546433243) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30592939502) (Tr.node (17179869184, 29708781276) (Tr.node (17179869184,
    29455945737) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524075016) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30037113025) (Tr.node (17179869184, 29495908029)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558006250) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35389976171)`. -/
def tailBranch102630 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35389976171) tailBranch99045 tailBranch102629

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44964004112)`. -/
def tailBranch102631 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44964004112) tailBranch102630 tailBranch100838

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch102643 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31124765731) (Tr.node (17179869184, 30160477359) (Tr.node
    (17179869184, 29606082443) (Tr.node (17179869184, 29450046136) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503725834) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29926946192) (Tr.node (17179869184, 29473239859) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29546327212) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30592930373) (Tr.node (17179869184, 29708090053) (Tr.node (17179869184,
    29455917896) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524061618) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30036967274) (Tr.node (17179869184, 29495795360)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557991855) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35370558798)`. -/
def tailBranch102644 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35370558798) tailBranch99059 tailBranch102643

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44932049338)`. -/
def tailBranch102645 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44932049338) tailBranch102644 tailBranch100852

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch102657 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31124758684) (Tr.node (17179869184, 30160181097) (Tr.node
    (17179869184, 29606053889) (Tr.node (17179869184, 29450042887) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503724553) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29925793627) (Tr.node (17179869184, 29473196925) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29546205961) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30592859695) (Tr.node (17179869184, 29707330799) (Tr.node (17179869184,
    29455885921) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524043340) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30036763394) (Tr.node (17179869184, 29495682709)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557983166) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35328489401)`. -/
def tailBranch102658 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35328489401) tailBranch99073 tailBranch102657

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44780367088)`. -/
def tailBranch102659 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44780367088) tailBranch102658 tailBranch100866

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch102671 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31124751646) (Tr.node (17179869184, 30159985687) (Tr.node
    (17179869184, 29606025344) (Tr.node (17179869184, 29450040756) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503721770) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29924749471) (Tr.node (17179869184, 29473153998) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29546068475) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30592669693) (Tr.node (17179869184, 29706639973) (Tr.node (17179869184,
    29455853950) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524019428) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30036559603) (Tr.node (17179869184, 29495579895)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557968780) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35309157917)`. -/
def tailBranch102672 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35309157917) tailBranch99087 tailBranch102671

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44424736831)`. -/
def tailBranch102673 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44424736831) tailBranch102672 tailBranch100880

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch102685 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31124545152) (Tr.node (17179869184, 30159790387) (Tr.node
    (17179869184, 29605984859) (Tr.node (17179869184, 29450039507) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503716910) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29923705688) (Tr.node (17179869184, 29473105378) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29545913743) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30592302869) (Tr.node (17179869184, 29706014305) (Tr.node (17179869184,
    29455821983) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29523989129) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30036413996) (Tr.node (17179869184, 29495486466)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557954397) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35303752979)`. -/
def tailBranch102686 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35303752979) tailBranch99101 tailBranch102685

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44274327414)`. -/
def tailBranch102687 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44274327414) tailBranch102686 tailBranch100894

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch102699 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31124338933) (Tr.node (17179869184, 30159595197) (Tr.node
    (17179869184, 29605944385) (Tr.node (17179869184, 29450038258) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503712051) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29922662278) (Tr.node (17179869184, 29473056766) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29545759043) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30591936334) (Tr.node (17179869184, 29705388825) (Tr.node (17179869184,
    29455790020) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29523958835) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30036268454) (Tr.node (17179869184, 29495393052)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557940017) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35298370515)`. -/
def tailBranch102700 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35298370515) tailBranch99115 tailBranch102699

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44125254987)`. -/
def tailBranch102701 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44125254987) tailBranch102700 tailBranch100908

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch102713 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31124331758) (Tr.node (17179869184, 30159299789) (Tr.node
    (17179869184, 29605903922) (Tr.node (17179869184, 29450037010) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503709269) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29921511478) (Tr.node (17179869184, 29473008160) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29545586093) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30591746549) (Tr.node (17179869184, 29704825204) (Tr.node (17179869184,
    29455753642) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29523921404) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30036171260) (Tr.node (17179869184, 29495308569)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557918522) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35298293179)`. -/
def tailBranch102714 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35298293179) tailBranch99129 tailBranch102713

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 43783261201)`. -/
def tailBranch102715 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 43783261201) tailBranch102714 tailBranch100922

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch102727 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31124126528) (Tr.node (17179869184, 30158883621) (Tr.node
    (17179869184, 29605875398) (Tr.node (17179869184, 29450036409) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503707987) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29920248110) (Tr.node (17179869184, 29472965255) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29545413179) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30591675722) (Tr.node (17179869184, 29704200121) (Tr.node (17179869184,
    29455721687) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29523891120) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30036112659) (Tr.node (17179869184, 29495215186)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557897032) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35298216161)`. -/
def tailBranch102728 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35298216161) tailBranch99143 tailBranch102727

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 43174824277)`. -/
def tailBranch102729 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 43174824277) tailBranch102728 tailBranch100936

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch102741 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31124119289) (Tr.node (17179869184, 30158588483) (Tr.node
    (17179869184, 29605856725) (Tr.node (17179869184, 29450036222) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503706706) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29918867011) (Tr.node (17179869184, 29472916664) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29545240300) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30591486353) (Tr.node (17179869184, 29703510437) (Tr.node (17179869184,
    29455693869) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29523853704) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30036015569) (Tr.node (17179869184, 29495130728)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557867009) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35298139460)`. -/
def tailBranch102742 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35298139460) tailBranch99157 tailBranch102741

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 42836764224)`. -/
def tailBranch102743 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 42836764224) tailBranch102742 tailBranch100950

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch102755 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31124112060) (Tr.node (17179869184, 30158293511) (Tr.node
    (17179869184, 29605838058) (Tr.node (17179869184, 29450036034) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503705425) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29917486403) (Tr.node (17179869184, 29472868081) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29545067457) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30591297133) (Tr.node (17179869184, 29702820961) (Tr.node (17179869184,
    29455666054) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29523816295) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30035918522) (Tr.node (17179869184, 29495046283)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557836994) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35298063073)`. -/
def tailBranch102756 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35298063073) tailBranch99171 tailBranch102755

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 42501606009)`. -/
def tailBranch102757 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 42501606009) tailBranch102756 tailBranch100964

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch102769 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31123908520) (Tr.node (17179869184, 30158098617) (Tr.node
    (17179869184, 29605827156) (Tr.node (17179869184, 29450035847) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503704144) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29916224305) (Tr.node (17179869184, 29472825193) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29544875379) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30591108062) (Tr.node (17179869184, 29702063790) (Tr.node (17179869184,
    29455642087) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29523786026) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30035859967) (Tr.node (17179869184, 29494952947)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557815515) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35297986997)`. -/
def tailBranch102770 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35297986997) tailBranch99185 tailBranch102769

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 42169300240)`. -/
def tailBranch102771 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 42169300240) tailBranch102770 tailBranch100978

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch102783 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31123901227) (Tr.node (17179869184, 30157903832) (Tr.node
    (17179869184, 29605808501) (Tr.node (17179869184, 29450035839) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503703788) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29914844725) (Tr.node (17179869184, 29472787645) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29544702603) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30591037246) (Tr.node (17179869184, 29701235799) (Tr.node (17179869184,
    29455621681) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29523748632) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30035830212) (Tr.node (17179869184, 29494859625)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557785515) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35295096646)`. -/
def tailBranch102784 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35295096646) tailBranch99199 tailBranch102783

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 42020150900)`. -/
def tailBranch102785 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 42020150900) tailBranch102784 tailBranch100992

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch102797 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31123698656) (Tr.node (17179869184, 30157609479) (Tr.node
    (17179869184, 29605797603) (Tr.node (17179869184, 29450035776) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503702508) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29913583484) (Tr.node (17179869184, 29472750102) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29544510609) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30590848587) (Tr.node (17179869184, 29700479064) (Tr.node (17179869184,
    29455597721) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29523703366) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30035800470) (Tr.node (17179869184, 29494756972)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557764044) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35295025506)`. -/
def tailBranch102798 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35295025506) tailBranch99213 tailBranch102797

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41980504147)`. -/
def tailBranch102799 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41980504147) tailBranch102798 tailBranch101006

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch102811 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31123496351) (Tr.node (17179869184, 30157315292) (Tr.node
    (17179869184, 29605786708) (Tr.node (17179869184, 29450035713) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503701228) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29912322692) (Tr.node (17179869184, 29472712565) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29544318653) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30590660077) (Tr.node (17179869184, 29699722556) (Tr.node (17179869184,
    29455573764) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29523658108) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30035770741) (Tr.node (17179869184, 29494654336)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557742578) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35294954652)`. -/
def tailBranch102812 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35294954652) tailBranch99227 tailBranch102811

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41941186417)`. -/
def tailBranch102813 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41941186417) tailBranch102812 tailBranch101020

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch102825 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31122835720) (Tr.node (17179869184, 30157120734) (Tr.node
    (17179869184, 29605768071) (Tr.node (17179869184, 29450035650) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503698452) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29911062350) (Tr.node (17179869184, 29472680008) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29544106483) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30590297733) (Tr.node (17179869184, 29698966276) (Tr.node (17179869184,
    29455553365) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29523620733) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30035760114) (Tr.node (17179869184, 29494561055)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557712603) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35290090666)`. -/
def tailBranch102826 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35290090666) tailBranch99241 tailBranch102825

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41902192292)`. -/
def tailBranch102827 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41902192292) tailBranch102826 tailBranch101034

end TernaryGoldbach.MinorArcs.G2TailNum
