/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Trie006
public import LeanPool.TernaryGoldbach.MinorArcs.T2Kernel

/-! # Shared branches of the rounded tail weights -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.G2TailNum

open TernaryGoldbach.MinorArcs.T2K (Tr)

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch49933 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32333954277) (Tr.node (17179869184, 30331517794) (Tr.node
    (17179869184, 29609883498) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29992951614) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30858982221) (Tr.node
    (17179869184, 29776901885) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30096877051) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29574578419) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch49947 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32313938511) (Tr.node (17179869184, 30331488609) (Tr.node
    (17179869184, 29609863781) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29992607568) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30857949792) (Tr.node
    (17179869184, 29776855066) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30096724870) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29574479297) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch49961 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32298665227) (Tr.node (17179869184, 30331459443) (Tr.node
    (17179869184, 29609852613) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29992327241) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30857308183) (Tr.node
    (17179869184, 29776825222) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30096504910) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29574361438) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch49975 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32278728426) (Tr.node (17179869184, 30331456856) (Tr.node
    (17179869184, 29609832910) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29991983484) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30856964410) (Tr.node
    (17179869184, 29776808539) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30096285055) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29574223234) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch49989 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32263500940) (Tr.node (17179869184, 30331427752) (Tr.node
    (17179869184, 29609802269) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29991639857) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30856620954) (Tr.node
    (17179869184, 29776778718) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30096065304) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29574063076) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch50003 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32248300052) (Tr.node (17179869184, 30331398666) (Tr.node
    (17179869184, 29609771636) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29991296362) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30856277815) (Tr.node
    (17179869184, 29776748907) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30095845657) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29573902956) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch50017 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32228484883) (Tr.node (17179869184, 30331314555) (Tr.node
    (17179869184, 29609741012) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29991016394) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30855639516) (Tr.node
    (17179869184, 29776702194) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30095693720) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29573719288) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch50031 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32213329380) (Tr.node (17179869184, 30331146993) (Tr.node
    (17179869184, 29609721322) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29990673186) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30854615982) (Tr.node
    (17179869184, 29776634811) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30095597004) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29573535663) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch50045 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32198200211) (Tr.node (17179869184, 30330867663) (Tr.node
    (17179869184, 29609710157) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29990260361) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30853117635) (Tr.node
    (17179869184, 29776543002) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30095543057) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29573326901) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch50059 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32183097286) (Tr.node (17179869184, 30330588507) (Tr.node
    (17179869184, 29609698995) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29989847692) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30851620665) (Tr.node
    (17179869184, 29776451222) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30095489135) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29573118188) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch50073 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32171990666) (Tr.node (17179869184, 30330169553) (Tr.node
    (17179869184, 29609693951) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29989435181) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30850125069) (Tr.node
    (17179869184, 29776383890) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30095465537) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29572882751) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch50087 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32160903245) (Tr.node (17179869184, 30329750861) (Tr.node
    (17179869184, 29609688908) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29989092420) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30848067728) (Tr.node
    (17179869184, 29776337214) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30095459898) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29572674132) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch50101 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32145893210) (Tr.node (17179869184, 30329472071) (Tr.node
    (17179869184, 29609687581) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29988680251) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30845360541) (Tr.node
    (17179869184, 29776269932) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30095454261) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29572490699) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch50115 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32130909033) (Tr.node (17179869184, 30329193454) (Tr.node
    (17179869184, 29609686255) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29988268238) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30842655831) (Tr.node
    (17179869184, 29776202671) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30095448627) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29572307310) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch50129 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32111441859) (Tr.node (17179869184, 30328775736) (Tr.node
    (17179869184, 29609686251) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29987780541) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30839215049) (Tr.node
    (17179869184, 29776135432) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30095425107) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29572123965) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch50143 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32096501904) (Tr.node (17179869184, 30328191071) (Tr.node
    (17179869184, 29609686248) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29987368815) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30836514648) (Tr.node
    (17179869184, 29776043877) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30095419473) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29571964153) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch50157 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32077109655) (Tr.node (17179869184, 30327411721) (Tr.node
    (17179869184, 29609684924) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29986881518) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30833080861) (Tr.node
    (17179869184, 29775924281) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30095395987) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29571804380) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch50171 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32057750584) (Tr.node (17179869184, 30326632854) (Tr.node
    (17179869184, 29609683600) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29986394407) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30829650206) (Tr.node
    (17179869184, 29775804723) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30095372513) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29571644644) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch50185 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32038424577) (Tr.node (17179869184, 30325631950) (Tr.node
    (17179869184, 29609678578) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29985983094) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30825401281) (Tr.node
    (17179869184, 29775713239) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30095366875) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29571506796) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch50199 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32014119823) (Tr.node (17179869184, 30324853922) (Tr.node
    (17179869184, 29609667480) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29985641123) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30821156224) (Tr.node
    (17179869184, 29775621784) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30095343434) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29571389212) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch50213 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31994851574) (Tr.node (17179869184, 30324076376) (Tr.node
    (17179869184, 29609647937) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29985362051) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30817733517) (Tr.node
    (17179869184, 29775502358) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30095290047) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29571290275) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch50227 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31975616067) (Tr.node (17179869184, 30323299312) (Tr.node
    (17179869184, 29609628399) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29985083085) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30814313920) (Tr.node
    (17179869184, 29775382971) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30095236686) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29571191362) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch50241 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31951452875) (Tr.node (17179869184, 30322301328) (Tr.node
    (17179869184, 29609617306) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29984804225) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30811625680) (Tr.node
    (17179869184, 29775231929) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30095183350) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29571073872) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch50255 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31932274605) (Tr.node (17179869184, 30321055145) (Tr.node
    (17179869184, 29609612282) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29984462847) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30808212986) (Tr.node
    (17179869184, 29775080935) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30095088046) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29570975002) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch50269 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31908201944) (Tr.node (17179869184, 30319533588) (Tr.node
    (17179869184, 29609607260) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29984184176) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30803991057) (Tr.node
    (17179869184, 29774894614) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30094938737) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29570876155) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch50283 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31884169911) (Tr.node (17179869184, 30318012972) (Tr.node
    (17179869184, 29609602239) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29983905610) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30799772950) (Tr.node
    (17179869184, 29774708353) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30094789498) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29570777332) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch50297 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31865072966) (Tr.node (17179869184, 30316493296) (Tr.node
    (17179869184, 29609600909) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29983564670) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30794662946) (Tr.node
    (17179869184, 29774483107) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30094694284) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29570659969) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch50311 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31846008144) (Tr.node (17179869184, 30315249707) (Tr.node
    (17179869184, 29609600905) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29983155113) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30788577417) (Tr.node
    (17179869184, 29774296952) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30094545213) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29570561189) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch50325 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31831283967) (Tr.node (17179869184, 30313732086) (Tr.node
    (17179869184, 29609599864) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29982670712) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30782497383) (Tr.node
    (17179869184, 29774071862) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30094450065) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29570443886) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch50339 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31816584474) (Tr.node (17179869184, 30312215402) (Tr.node
    (17179869184, 29609598823) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29982186494) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30776422834) (Tr.node
    (17179869184, 29773846843) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30094354962) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29570326612) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch50353 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31797630679) (Tr.node (17179869184, 30310398190) (Tr.node
    (17179869184, 29609594390) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29981702458) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30769293482) (Tr.node
    (17179869184, 29773660841) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30094259904) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29570227894) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch50367 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31782973620) (Tr.node (17179869184, 30308883198) (Tr.node
    (17179869184, 29609593350) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29981218606) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30763228957) (Tr.node
    (17179869184, 29773435978) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30094206608) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29570146129) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch50381 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31772050188) (Tr.node (17179869184, 30307642637) (Tr.node
    (17179869184, 29609593345) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29980809714) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30758141499) (Tr.node
    (17179869184, 29773211185) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30094183053) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29570079712) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch50395 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31761144947) (Tr.node (17179869184, 30306402839) (Tr.node
    (17179869184, 29609593341) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29980400977) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30753058615) (Tr.node
    (17179869184, 29772986464) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30094159509) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29570013312) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch50409 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31753405657) (Tr.node (17179869184, 30305163805) (Tr.node
    (17179869184, 29609592022) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29979917731) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30747012248) (Tr.node
    (17179869184, 29772719280) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30094153705) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29569946927) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch50423 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31748282981) (Tr.node (17179869184, 30303653067) (Tr.node
    (17179869184, 29609587043) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29979434668) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30741937654) (Tr.node
    (17179869184, 29772405991) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30094130194) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29569894279) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch50437 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31743168793) (Tr.node (17179869184, 30301844097) (Tr.node
    (17179869184, 29609582064) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29978870988) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30737748243) (Tr.node
    (17179869184, 29772138961) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30094124390) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29569853770) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch50451 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31738063066) (Tr.node (17179869184, 30300036239) (Tr.node
    (17179869184, 29609577087) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29978307520) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30733562585) (Tr.node
    (17179869184, 29771872016) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30094118589) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29569813272) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch50465 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31732965770) (Tr.node (17179869184, 30298229489) (Tr.node
    (17179869184, 29609566114) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29977657351) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30728503263) (Tr.node
    (17179869184, 29771647586) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30094118588) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29569783315) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch50479 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31729921989) (Tr.node (17179869184, 30296098890) (Tr.node
    (17179869184, 29609546809) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29976914352) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30722489317) (Tr.node
    (17179869184, 29771380824) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30094118587) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29569742838) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch50493 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31728401067) (Tr.node (17179869184, 30294294165) (Tr.node
    (17179869184, 29609535840) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29976171634) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30717438214) (Tr.node
    (17179869184, 29771156522) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30094112542) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29569690268) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch50507 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31726882645) (Tr.node (17179869184, 30292490545) (Tr.node
    (17179869184, 29609524873) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29975429194) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30712391619) (Tr.node
    (17179869184, 29770932291) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30094106500) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29569637710) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch50521 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31726358774) (Tr.node (17179869184, 30290985061) (Tr.node
    (17179869184, 29609513910) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29974779903) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30708220907) (Tr.node
    (17179869184, 29770746796) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30094106499) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29569597257) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch50535 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31726311684) (Tr.node (17179869184, 30289183838) (Tr.node
    (17179869184, 29609494634) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29974217455) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30704841319) (Tr.node
    (17179869184, 29770596344) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30094100468) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29569556813) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch50549 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31725790721) (Tr.node (17179869184, 30287060783) (Tr.node
    (17179869184, 29609483675) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29973735560) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30700678768) (Tr.node
    (17179869184, 29770477252) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30094100467) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29569526883) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch50563 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31725270609) (Tr.node (17179869184, 30284939026) (Tr.node
    (17179869184, 29609472718) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29973253847) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30696519919) (Tr.node
    (17179869184, 29770358198) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30094100466) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29569496960) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch50577 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31725223034) (Tr.node (17179869184, 30282469874) (Tr.node
    (17179869184, 29609453463) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29972692096) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30692364764) (Tr.node
    (17179869184, 29770207909) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30094094749) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29569475963) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch50591 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31724705792) (Tr.node (17179869184, 30280002230) (Tr.node
    (17179869184, 29609423592) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29972130556) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30688995197) (Tr.node
    (17179869184, 29770057668) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30094089034) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29569462311) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch50605 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31724658016) (Tr.node (17179869184, 30277883946) (Tr.node
    (17179869184, 29609404344) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29971649327) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30685628619) (Tr.node
    (17179869184, 29769907474) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30094083322) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29569441326) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch50619 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31724610319) (Tr.node (17179869184, 30275766953) (Tr.node
    (17179869184, 29609385102) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29971168279) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30682265024) (Tr.node
    (17179869184, 29769757328) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30094077612) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29569420345) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch50633 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31724532263) (Tr.node (17179869184, 30273971907) (Tr.node
    (17179869184, 29609355261) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29970761240) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30678126765) (Tr.node
    (17179869184, 29769607228) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30094077612) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29569390470) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch50647 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31723930770) (Tr.node (17179869184, 30272471924) (Tr.node
    (17179869184, 29609325429) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29970421984) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30673135217) (Tr.node
    (17179869184, 29769488353) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30094071663) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29569350135) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch50661 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31722317537) (Tr.node (17179869184, 30271240218) (Tr.node
    (17179869184, 29609282696) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29970144297) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30667212179) (Tr.node
    (17179869184, 29769369514) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30094071663) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29569309811) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch50675 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31720706904) (Tr.node (17179869184, 30270009261) (Tr.node
    (17179869184, 29609239975) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29969866714) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30661294371) (Tr.node
    (17179869184, 29769250713) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30094071662) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29569269495) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch50689 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31719098863) (Tr.node (17179869184, 30268512353) (Tr.node
    (17179869184, 29609210160) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29969527887) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30656314456) (Tr.node
    (17179869184, 29769159449) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30094065992) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29569229190) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch50703 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31718497546) (Tr.node (17179869184, 30267282737) (Tr.node
    (17179869184, 29609190931) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29969121769) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30651338930) (Tr.node
    (17179869184, 29769092083) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30094065992) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29569176883) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch50717 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31718416670) (Tr.node (17179869184, 30266053867) (Tr.node
    (17179869184, 29609179972) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29968783172) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30647217520) (Tr.node
    (17179869184, 29769000884) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30094060333) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29569136594) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch50731 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31718335924) (Tr.node (17179869184, 30264825743) (Tr.node
    (17179869184, 29609169017) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29968444701) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30643099737) (Tr.node
    (17179869184, 29768909714) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30094054676) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29569096315) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch50745 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31718255307) (Tr.node (17179869184, 30263837800) (Tr.node
    (17179869184, 29609149809) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29968106357) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30639753085) (Tr.node
    (17179869184, 29768818573) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30094054676) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29569044052) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch50759 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31718214012) (Tr.node (17179869184, 30262850455) (Tr.node
    (17179869184, 29609130606) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29967829266) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30637096546) (Tr.node
    (17179869184, 29768727460) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30094048803) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29568978253) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch50773 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31718134091) (Tr.node (17179869184, 30262076688) (Tr.node
    (17179869184, 29609111409) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29967552279) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30635049519) (Tr.node
    (17179869184, 29768660172) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30094025564) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29568897369) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch50787 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31718054298) (Tr.node (17179869184, 30261303390) (Tr.node
    (17179869184, 29609092216) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29967275395) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30633004288) (Tr.node
    (17179869184, 29768592904) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30094002335) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29568816505) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch50801 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31718013822) (Tr.node (17179869184, 30260318109) (Tr.node
    (17179869184, 29609062494) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29967053534) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30631487499) (Tr.node
    (17179869184, 29768501893) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30093996460) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29568750747) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch50815 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31717973411) (Tr.node (17179869184, 30259545625) (Tr.node
    (17179869184, 29609019957) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29966880573) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30630419601) (Tr.node
    (17179869184, 29768383575) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30093990588) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29568685004) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch50829 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31717894856) (Tr.node (17179869184, 30258959871) (Tr.node
    (17179869184, 29608977430) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29966750402) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30629352638) (Tr.node
    (17179869184, 29768292613) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30093990587) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29568604204) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch50843 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31717816426) (Tr.node (17179869184, 30258374470) (Tr.node
    (17179869184, 29608934916) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29966620279) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30628286606) (Tr.node
    (17179869184, 29768201679) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30093990586) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29568523424) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch50857 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31717776812) (Tr.node (17179869184, 30257603624) (Tr.node
    (17179869184, 29608905216) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29966447545) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30627589108) (Tr.node
    (17179869184, 29768083490) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30093990585) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29568426053) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch50871 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31717319015) (Tr.node (17179869184, 30257018825) (Tr.node
    (17179869184, 29608862728) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29966274876) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30626525290) (Tr.node
    (17179869184, 29767934497) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30093985039) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29568345308) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch50885 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31715990344) (Tr.node (17179869184, 30256249027) (Tr.node
    (17179869184, 29608833042) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29966144869) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30625828721) (Tr.node
    (17179869184, 29767785551) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30093962577) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29568247987) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch50899 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31714663761) (Tr.node (17179869184, 30255479693) (Tr.node
    (17179869184, 29608803363) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29966014911) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30625132759) (Tr.node
    (17179869184, 29767636652) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30093940125) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29568150690) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch50913 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31713339258) (Tr.node (17179869184, 30254895742) (Tr.node
    (17179869184, 29608760917) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29965921520) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30624725672) (Tr.node
    (17179869184, 29767453453) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30093889449) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29568053415) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch50927 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31712881308) (Tr.node (17179869184, 30254127453) (Tr.node
    (17179869184, 29608731251) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29965858650) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30624318938) (Tr.node
    (17179869184, 29767232428) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30093799257) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29567972735) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch50941 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31712424074) (Tr.node (17179869184, 30253149844) (Tr.node
    (17179869184, 29608712078) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29965820264) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30623625355) (Tr.node
    (17179869184, 29766970055) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30093709107) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29567907091) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch50955 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31711967553) (Tr.node (17179869184, 30252172824) (Tr.node
    (17179869184, 29608692910) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29965781892) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30622932374) (Tr.node
    (17179869184, 29766707765) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30093618997) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29567841463) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch50969 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31711925444) (Tr.node (17179869184, 30251196389) (Tr.node
    (17179869184, 29608681945) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29965761972) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30621877805) (Tr.node
    (17179869184, 29766486922) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30093478211) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29567775851) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch50983 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31711855860) (Tr.node (17179869184, 30250220541) (Tr.node
    (17179869184, 29608662790) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29965754501) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30621185744) (Tr.node
    (17179869184, 29766224809) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30093337490) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29567723708) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch50997 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31711321027) (Tr.node (17179869184, 30249011350) (Tr.node
    (17179869184, 29608651829) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29965747033) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30620779695) (Tr.node
    (17179869184, 29766004091) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30093247463) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29567683482) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch51011 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31710787025) (Tr.node (17179869184, 30247802883) (Tr.node
    (17179869184, 29608640872) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29965739567) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30620373998) (Tr.node
    (17179869184, 29765783442) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30093157478) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29567643267) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch51025 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31709357193) (Tr.node (17179869184, 30246336724) (Tr.node
    (17179869184, 29608629917) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29965738556) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30620177882) (Tr.node
    (17179869184, 29765521601) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30093017002) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29567591166) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch51039 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31706603859) (Tr.node (17179869184, 30244588341) (Tr.node
    (17179869184, 29608618965) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29965738038) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30619773097) (Tr.node
    (17179869184, 29765301078) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30092814897) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29567539078) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch51053 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31702103325) (Tr.node (17179869184, 30243123774) (Tr.node
    (17179869184, 29608599846) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29965737520) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30619577172) (Tr.node
    (17179869184, 29765039413) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30092540059) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29567473582) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch51067 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31697609731) (Tr.node (17179869184, 30241660084) (Tr.node
    (17179869184, 29608580731) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29965737002) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30619381415) (Tr.node
    (17179869184, 29764777831) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30092265347) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29567408102) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch51081 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31694864391) (Tr.node (17179869184, 30240454494) (Tr.node
    (17179869184, 29608561622) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29965731040) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30619185827) (Tr.node
    (17179869184, 29764557489) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30092063458) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29567327695) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch51095 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31692123272) (Tr.node (17179869184, 30239249625) (Tr.node
    (17179869184, 29608550677) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29965713711) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30618783069) (Tr.node
    (17179869184, 29764296082) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30091789033) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29567230837) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch51109 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31687656353) (Tr.node (17179869184, 30238045474) (Tr.node
    (17179869184, 29608531580) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29965679107) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30618099667) (Tr.node
    (17179869184, 29764034757) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30091514733) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29567134002) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch51123 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31683196280) (Tr.node (17179869184, 30236842042) (Tr.node
    (17179869184, 29608512489) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29965644516) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30617416852) (Tr.node
    (17179869184, 29763773513) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30091240558) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29567037191) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch51137 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31676605189) (Tr.node (17179869184, 30235383356) (Tr.node
    (17179869184, 29608493402) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29965627196) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30617014712) (Tr.node
    (17179869184, 29763512351) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30090882975) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29566956848) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch51151 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31667476680) (Tr.node (17179869184, 30234181213) (Tr.node
    (17179869184, 29608474321) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29965592639) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30616333340) (Tr.node
    (17179869184, 29763206730) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30090431013) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29566860086) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch51165 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31660902133) (Tr.node (17179869184, 30233210559) (Tr.node
    (17179869184, 29608444859) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29965534968) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30615931680) (Tr.node
    (17179869184, 29762853189) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30089873735) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29566763347) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch51179 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31654337600) (Tr.node (17179869184, 30232240483) (Tr.node
    (17179869184, 29608415405) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29965477318) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30615530365) (Tr.node
    (17179869184, 29762499759) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30089316710) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29566666630) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch51193 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31647783051) (Tr.node (17179869184, 30231270984) (Tr.node
    (17179869184, 29608373338) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29965442784) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30615334664) (Tr.node
    (17179869184, 29762194394) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30088865276) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29566551995) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch51207 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31638722455) (Tr.node (17179869184, 30230302062) (Tr.node
    (17179869184, 29608316426) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29965425464) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30615139130) (Tr.node
    (17179869184, 29761841199) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30088308810) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29566455320) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch51221 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31626760449) (Tr.node (17179869184, 30229333715) (Tr.node
    (17179869184, 29608242439) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29965390963) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30614739254) (Tr.node
    (17179869184, 29761536010) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30087636448) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29566340743) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch51235 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31614816553) (Tr.node (17179869184, 30228365942) (Tr.node
    (17179869184, 29608168472) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29965356474) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30614339719) (Tr.node
    (17179869184, 29761230915) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30086964391) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29566226193) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40852446677)`. -/
def tailBranch51236 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40852446677) (Tr.node (17179869184, 33421063140) (Tr.node (17179869184,
    31053303281) (Tr.node (17179869184, 30141635204) (Tr.node (17179869184, 29593667385) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29791831847) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30395346015) (Tr.node (17179869184, 29628685161) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30007046724) .nil .nil) .nil))) tailBranch51235

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch51249 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31599589773) (Tr.node (17179869184, 30227603508) (Tr.node
    (17179869184, 29608075214) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29965321999) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30613664552) (Tr.node
    (17179869184, 29760970269) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30086292641) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29566092241) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40783983280)`. -/
def tailBranch51250 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40783983280) (Tr.node (17179869184, 33416993669) (Tr.node (17179869184,
    31052627338) (Tr.node (17179869184, 30141539662) (Tr.node (17179869184, 29593614640) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29791402990) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30393246985) (Tr.node (17179869184, 29628464878) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30006744757) .nil .nil) .nil))) tailBranch51249

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch51263 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31587677259) (Tr.node (17179869184, 30226637012) (Tr.node
    (17179869184, 29608001282) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29965264534) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30613265493) (Tr.node
    (17179869184, 29760709703) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30085737036) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29565937378) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40715974792)`. -/
def tailBranch51264 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40715974792) (Tr.node (17179869184, 33415821275) (Tr.node (17179869184,
    31051952131) (Tr.node (17179869184, 30141381134) (Tr.node (17179869184, 29593547091) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29791033894) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30390720925) (Tr.node (17179869184, 29628278184) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30006370022) .nil .nil) .nil))) tailBranch51263

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch51277 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31572501634) (Tr.node (17179869184, 30225875367) (Tr.node
    (17179869184, 29607927369) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29965178264) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30612866774) (Tr.node
    (17179869184, 29760404921) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30085065952) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29565803483) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40699045548)`. -/
def tailBranch51278 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40699045548) (Tr.node (17179869184, 33411780977) (Tr.node (17179869184,
    31051652392) (Tr.node (17179869184, 30141143846) (Tr.node (17179869184, 29593494369) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29790605347) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30388196630) (Tr.node (17179869184, 29628091543) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30006068273) .nil .nil) .nil))) tailBranch51277

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch51291 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31557348848) (Tr.node (17179869184, 30225114173) (Tr.node
    (17179869184, 29607853476) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29965092025) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30612468394) (Tr.node
    (17179869184, 29760100234) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30084395172) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29565669620) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40682227316)`. -/
def tailBranch51292 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40682227316) (Tr.node (17179869184, 33407750569) (Tr.node (17179869184,
    31051352979) (Tr.node (17179869184, 30140906680) (Tr.node (17179869184, 29593441660) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29790176944) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30385674096) (Tr.node (17179869184, 29627904955) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30005766647) .nil .nil) .nil))) tailBranch51291

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch51305 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31538561302) (Tr.node (17179869184, 30224533056) (Tr.node
    (17179869184, 29607796641) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29964971203) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30612273025) (Tr.node
    (17179869184, 29759795641) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30083598254) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29565555183) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40665518650)`. -/
def tailBranch51306 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40665518650) (Tr.node (17179869184, 33406576970) (Tr.node (17179869184,
    31050680944) (Tr.node (17179869184, 30140575131) (Tr.node (17179869184, 29593388964) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29789684743) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30383580070) (Tr.node (17179869184, 29627718421) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30005465144) .nil .nil) .nil))) tailBranch51305

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch51319 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31519801944) (Tr.node (17179869184, 30223952283) (Tr.node
    (17179869184, 29607754621) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29964810011) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30611875523) (Tr.node
    (17179869184, 29759443460) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30082928029) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29565440773) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40665510789)`. -/
def tailBranch51320 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40665510789) (Tr.node (17179869184, 33406550215) (Tr.node (17179869184,
    31049488970) (Tr.node (17179869184, 30140338164) (Tr.node (17179869184, 29593349243) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29789192708) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30381874177) (Tr.node (17179869184, 29627498495) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30005228577) .nil .nil) .nil))) tailBranch51319

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch51333 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31504706915) (Tr.node (17179869184, 30223526973) (Tr.node
    (17179869184, 29607697820) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29964602678) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30611478358) (Tr.node
    (17179869184, 29759040269) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30082373435) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29565307014) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40649224561)`. -/
def tailBranch51334 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40649224561) (Tr.node (17179869184, 33405387139) (Tr.node (17179869184,
    31047630696) (Tr.node (17179869184, 30140179861) (Tr.node (17179869184, 29593296577) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29788632541) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30380516212) (Tr.node (17179869184, 29627278632) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30004927347) .nil .nil) .nil))) tailBranch51333

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch51347 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31489634466) (Tr.node (17179869184, 30223101914) (Tr.node
    (17179869184, 29607641035) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29964395422) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30611081529) (Tr.node
    (17179869184, 29758637204) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30081819093) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29565173286) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40633042400)`. -/
def tailBranch51348 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40633042400) (Tr.node (17179869184, 33404226882) (Tr.node (17179869184,
    31045774432) (Tr.node (17179869184, 30140021639) (Tr.node (17179869184, 29593243925) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29788072563) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30379159191) (Tr.node (17179869184, 29627058832) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30004626239) .nil .nil) .nil))) tailBranch51347

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch51361 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31477809958) (Tr.node (17179869184, 30222522367) (Tr.node
    (17179869184, 29607567265) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29964136303) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30610413030) (Tr.node
    (17179869184, 29758285319) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30081265003) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29565018719) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40633023417)`. -/
def tailBranch51362 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40633023417) (Tr.node (17179869184, 33400289430) (Tr.node (17179869184,
    31043920174) (Tr.node (17179869184, 30139926151) (Tr.node (17179869184, 29593204227) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29787580979) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30377457368) (Tr.node (17179869184, 29626872485) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30004389911) .nil .nil) .nil))) tailBranch51361

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch51375 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31462787564) (Tr.node (17179869184, 30221943162) (Tr.node
    (17179869184, 29607510505) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29963877280) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30609403053) (Tr.node
    (17179869184, 29757882519) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30080596156) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29564841814) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40617240155)`. -/
def tailBranch51376 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40617240155) (Tr.node (17179869184, 33396361476) (Tr.node (17179869184,
    31041257871) (Tr.node (17179869184, 30139830712) (Tr.node (17179869184, 29593175653) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29787153296) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30375372311) (Tr.node (17179869184, 29626652821) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30004210483) .nil .nil) .nil))) tailBranch51375

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch51389 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31450993776) (Tr.node (17179869184, 30221186012) (Tr.node
    (17179869184, 29607468523) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29963560698) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30608393929) (Tr.node
    (17179869184, 29757479844) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30080042518) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29564641077) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40557026794)`. -/
def tailBranch51390 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40557026794) (Tr.node (17179869184, 33388058916) (Tr.node (17179869184,
    31038598438) (Tr.node (17179869184, 30139782166) (Tr.node (17179869184, 29593135978) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29786725756) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30373672598) (Tr.node (17179869184, 29626397124) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30004080093) .nil .nil) .nil))) tailBranch51389

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch51403 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31439217526) (Tr.node (17179869184, 30220429309) (Tr.node
    (17179869184, 29607426552) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29963244232) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30607385658) (Tr.node
    (17179869184, 29757077294) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30079489130) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29564440387) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40497188596)`. -/
def tailBranch51404 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40497188596) (Tr.node (17179869184, 33379776290) (Tr.node (17179869184,
    31035941870) (Tr.node (17179869184, 30139733645) (Tr.node (17179869184, 29593096313) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29786298360) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30371974066) (Tr.node (17179869184, 29626141500) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30003949757) .nil .nil) .nil))) tailBranch51403

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch51417 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31424272116) (Tr.node (17179869184, 30219471356) (Tr.node
    (17179869184, 29607369846) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29962985454) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30605967904) (Tr.node
    (17179869184, 29756620493) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30078935993) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29564239744) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40366305594)`. -/
def tailBranch51418 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40366305594) (Tr.node (17179869184, 33365563958) (Tr.node (17179869184,
    31034093219) (Tr.node (17179869184, 30139685149) (Tr.node (17179869184, 29593043743) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29785930301) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30369893907) (Tr.node (17179869184, 29625847152) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30003770590) .nil .nil) .nil))) tailBranch51417

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch51431 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31412526345) (Tr.node (17179869184, 30218288731) (Tr.node
    (17179869184, 29607327894) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29962778528) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30604961016) (Tr.node
    (17179869184, 29756163833) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30078268520) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29564062989) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40236228031)`. -/
def tailBranch51432 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40236228031) (Tr.node (17179869184, 33357308624) (Tr.node (17179869184,
    31031443303) (Tr.node (17179869184, 30139589989) (Tr.node (17179869184, 29593004095) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29785617109) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30368197478) (Tr.node (17179869184, 29625591664) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30003591495) .nil .nil) .nil))) tailBranch51431

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch51445 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31400797962) (Tr.node (17179869184, 30216858093) (Tr.node
    (17179869184, 29607298470) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29962617631) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30603546024) (Tr.node
    (17179869184, 29755649568) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30077715834) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29563862446) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40176788700)`. -/
def tailBranch51446 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40176788700) (Tr.node (17179869184, 33353385190) (Tr.node (17179869184,
    31028796232) (Tr.node (17179869184, 30139541523) (Tr.node (17179869184, 29592951555) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29785304023) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30366845237) (Tr.node (17179869184, 29625372265) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30003355914) .nil .nil) .nil))) tailBranch51445

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch51459 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31389086916) (Tr.node (17179869184, 30215428296) (Tr.node
    (17179869184, 29607269053) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29962456794) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30602132222) (Tr.node
    (17179869184, 29755135461) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30077163397) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29563661950) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40117710704)`. -/
def tailBranch51460 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40117710704) (Tr.node (17179869184, 33349471087) (Tr.node (17179869184,
    31026152000) (Tr.node (17179869184, 30139493081) (Tr.node (17179869184, 29592899029) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29784991042) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30365493933) (Tr.node (17179869184, 29625152929) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30003120427) .nil .nil) .nil))) tailBranch51459

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch51473 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31374244597) (Tr.node (17179869184, 30213999339) (Tr.node
    (17179869184, 29607249939) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29962296015) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30601127245) (Tr.node
    (17179869184, 29754679190) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30076714744) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29563436189) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40101156232)`. -/
def tailBranch51474 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40101156232) (Tr.node (17179869184, 33348275632) (Tr.node (17179869184,
    31022569011) (Tr.node (17179869184, 30139398123) (Tr.node (17179869184, 29592846515) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29784728405) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30364143563) (Tr.node (17179869184, 29624897681) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30002941508) .nil .nil) .nil))) tailBranch51473

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch51487 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31355911345) (Tr.node (17179869184, 30212299763) (Tr.node
    (17179869184, 29607230830) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29962089447) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30600460980) (Tr.node
    (17179869184, 29754165420) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30076266294) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29563235781) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40043117265)`. -/
def tailBranch51488 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40043117265) (Tr.node (17179869184, 33344388300) (Tr.node (17179869184,
    31017907401) (Tr.node (17179869184, 30139349711) (Tr.node (17179869184, 29592806898) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29784511670) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30363097187) (Tr.node (17179869184, 29624603824) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30002811361) .nil .nil) .nil))) tailBranch51487

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch51501 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31341107820) (Tr.node (17179869184, 30210872332) (Tr.node
    (17179869184, 29607211726) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29961882954) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30600063667) (Tr.node
    (17179869184, 29753590777) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30075714704) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29563035421) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40026588004)`. -/
def tailBranch51502 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40026588004) (Tr.node (17179869184, 33340510147) (Tr.node (17179869184,
    31014330992) (Tr.node (17179869184, 30139254877) (Tr.node (17179869184, 29592754414) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29784336407) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30362315753) (Tr.node (17179869184, 29624348712) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30002722211) .nil .nil) .nil))) tailBranch51501

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch51515 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31326326049) (Tr.node (17179869184, 30209445738) (Tr.node
    (17179869184, 29607192627) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29961676537) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30599666687) (Tr.node
    (17179869184, 29753016311) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30075163362) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29562835107) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40010156840)`. -/
def tailBranch51516 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40010156840) (Tr.node (17179869184, 33336641130) (Tr.node (17179869184,
    31010758401) (Tr.node (17179869184, 30139160091) (Tr.node (17179869184, 29592701943) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29784161202) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30361534858) (Tr.node (17179869184, 29624093673) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30002633097) .nil .nil) .nil))) tailBranch51515

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch51529 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31314679295) (Tr.node (17179869184, 30207749483) (Tr.node
    (17179869184, 29607173533) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29961418717) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30599002604) (Tr.node
    (17179869184, 29752377647) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30074498428) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29562658605) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39993822616)`. -/
def tailBranch51530 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39993822616) (Tr.node (17179869184, 33332781206) (Tr.node (17179869184,
    31008123646) (Tr.node (17179869184, 30139003561) (Tr.node (17179869184, 29592662349) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29783944715) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30360754502) (Tr.node (17179869184, 29623800090) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30002503144) .nil .nil) .nil))) tailBranch51529

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch51543 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31299945668) (Tr.node (17179869184, 30206324410) (Tr.node
    (17179869184, 29607162509) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29961103830) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30598003698) (Tr.node
    (17179869184, 29751671427) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30073709385) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29562482144) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39993471332)`. -/
def tailBranch51544 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39993471332) (Tr.node (17179869184, 33331581828) (Tr.node (17179869184,
    31006282673) (Tr.node (17179869184, 30138847110) (Tr.node (17179869184, 29592609908) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29783769614) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30359974684) (Tr.node (17179869184, 29623465278) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30002414087) .nil .nil) .nil))) tailBranch51543

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch51557 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31281773356) (Tr.node (17179869184, 30205146637) (Tr.node
    (17179869184, 29607157350) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29960726222) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30597340474) (Tr.node
    (17179869184, 29751033137) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30072785746) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29562327967) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39993122096)`. -/
def tailBranch51558 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39993122096) (Tr.node (17179869184, 33327747910) (Tr.node (17179869184,
    31003654443) (Tr.node (17179869184, 30138613678) (Tr.node (17179869184, 29592542825) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29783631490) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30359420019) (Tr.node (17179869184, 29623171852) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30002325067) .nil .nil) .nil))) tailBranch51557

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch51571 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31263627592) (Tr.node (17179869184, 30203969553) (Tr.node
    (17179869184, 29607152193) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29960348752) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30596677804) (Tr.node
    (17179869184, 29750395043) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30071862524) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29562173827) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39992774885)`. -/
def tailBranch51572 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39992774885) (Tr.node (17179869184, 33323922939) (Tr.node (17179869184,
    31001029008) (Tr.node (17179869184, 30138380364) (Tr.node (17179869184, 29592475759) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29783493413) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30358865737) (Tr.node (17179869184, 29622878510) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30002236082) .nil .nil) .nil))) tailBranch51571

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch51585 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31248948902) (Tr.node (17179869184, 30202547282) (Tr.node
    (17179869184, 29607147037) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29960034166) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30596015688) (Tr.node
    (17179869184, 29749821366) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30071074430) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29562040448) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39985154378)`. -/
def tailBranch51586 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39985154378) (Tr.node (17179869184, 33322723151) (Tr.node (17179869184,
    30999192376) (Tr.node (17179869184, 30138224082) (Tr.node (17179869184, 29592392268) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29783355382) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30358497872) (Tr.node (17179869184, 29622585251) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30002106393) .nil .nil) .nil))) tailBranch51585

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch51599 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31234291593) (Tr.node (17179869184, 30201125843) (Tr.node
    (17179869184, 29607145540) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29959776699) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30595619531) (Tr.node
    (17179869184, 29749308642) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30070410670) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29561926322) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39948286605)`. -/
def tailBranch51600 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39948286605) (Tr.node (17179869184, 33322666058) (Tr.node (17179869184,
    30998002771) (Tr.node (17179869184, 30137991048) (Tr.node (17179869184, 29592308797) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29783249885) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30357944493) (Tr.node (17179869184, 29622330585) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30002017465) .nil .nil) .nil))) tailBranch51599

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch51613 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31222716910) (Tr.node (17179869184, 30199950549) (Tr.node
    (17179869184, 29607140388) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29959570597) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30595421131) (Tr.node
    (17179869184, 29748735338) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30069747209) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29561793011) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39911628905)`. -/
def tailBranch51614 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39911628905) (Tr.node (17179869184, 33322289677) (Tr.node (17179869184,
    30996170789) (Tr.node (17179869184, 30137666084) (Tr.node (17179869184, 29592207123) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29783172539) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30357577019) (Tr.node (17179869184, 29622037505) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30001961608) .nil .nil) .nil))) tailBranch51613

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch51627 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31211159038) (Tr.node (17179869184, 30198775942) (Tr.node
    (17179869184, 29607135237) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29959364571) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30595222896) (Tr.node
    (17179869184, 29748162210) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30069084046) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29561659731) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39875178899)`. -/
def tailBranch51628 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39875178899) (Tr.node (17179869184, 33321914165) (Tr.node (17179869184,
    30994340747) (Tr.node (17179869184, 30137341284) (Tr.node (17179869184, 29592105474) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29783095219) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30357209797) (Tr.node (17179869184, 29621744509) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30001905773) .nil .nil) .nil))) tailBranch51627

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch51641 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31202305316) (Tr.node (17179869184, 30197823596) (Tr.node
    (17179869184, 29607124247) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29959107425) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30594828113) (Tr.node
    (17179869184, 29747589258) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30068421181) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29561505796) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39867422529)`. -/
def tailBranch51642 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39867422529) (Tr.node (17179869184, 33319787380) (Tr.node (17179869184,
    30992512641) (Tr.node (17179869184, 30136909534) (Tr.node (17179869184, 29591983848) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29783041659) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30356657837) (Tr.node (17179869184, 29621410451) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30001875317) .nil .nil) .nil))) tailBranch51641

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch51655 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31195789645) (Tr.node (17179869184, 30197070004) (Tr.node
    (17179869184, 29607113260) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29958850373) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30594630072) (Tr.node
    (17179869184, 29747016483) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30067635089) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29561372574) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39867236843)`. -/
def tailBranch51656 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39867236843) (Tr.node (17179869184, 33314497303) (Tr.node (17179869184,
    30991326247) (Tr.node (17179869184, 30136585013) (Tr.node (17179869184, 29591862252) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29782964399) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30356106255) (Tr.node (17179869184, 29621032663) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30001819539) .nil .nil) .nil))) tailBranch51655

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch51669 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31186965145) (Tr.node (17179869184, 30196316851) (Tr.node
    (17179869184, 29607108110) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29958536629) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30594561417) (Tr.node
    (17179869184, 29746504475) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30066715394) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29561239383) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39859665570)`. -/
def tailBranch51670 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39859665570) (Tr.node (17179869184, 33304651422) (Tr.node (17179869184,
    30990642460) (Tr.node (17179869184, 30136260658) (Tr.node (17179869184, 29591718910) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29782910869) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30355739560) (Tr.node (17179869184, 29620698782) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30001789100) .nil .nil) .nil))) tailBranch51669

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch51683 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31178153388) (Tr.node (17179869184, 30195564136) (Tr.node
    (17179869184, 29607102963) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29958222999) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30594492818) (Tr.node
    (17179869184, 29745992625) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30065796113) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29561106223) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39852136244)`. -/
def tailBranch51684 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39852136244) (Tr.node (17179869184, 33294828098) (Tr.node (17179869184,
    30989959394) (Tr.node (17179869184, 30135936467) (Tr.node (17179869184, 29591575604) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29782857356) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30355373117) (Tr.node (17179869184, 29620364997) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30001758672) .nil .nil) .nil))) tailBranch51683

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch51697 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31169354337) (Tr.node (17179869184, 30194986355) (Tr.node
    (17179869184, 29607091988) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29957847127) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30594486506) (Tr.node
    (17179869184, 29745538067) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30064733015) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29560952447) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39817736109)`. -/
def tailBranch51698 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39817736109) (Tr.node (17179869184, 33289556689) (Tr.node (17179869184,
    30988777947) (Tr.node (17179869184, 30135703961) (Tr.node (17179869184, 29591408789) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29782803861) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30354822945) (Tr.node (17179869184, 29620031307) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30001702985) .nil .nil) .nil))) tailBranch51697

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch51711 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31162866971) (Tr.node (17179869184, 30194560242) (Tr.node
    (17179869184, 29607073010) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29957403432) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30594480199) (Tr.node
    (17179869184, 29745026549) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30063814495) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29560819344) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39737595750)`. -/
def tailBranch51712 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39737595750) (Tr.node (17179869184, 33279790070) (Tr.node (17179869184,
    30987597742) (Tr.node (17179869184, 30135380149) (Tr.node (17179869184, 29591265548) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29782769718) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30354456890) (Tr.node (17179869184, 29619697712) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30001614491) .nil .nil) .nil))) tailBranch51711

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch51725 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31158334557) (Tr.node (17179869184, 30194134377) (Tr.node
    (17179869184, 29607043860) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29957027810) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30594469689) (Tr.node
    (17179869184, 29744454749) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30062752417) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29560705415) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39703372985)`. -/
def tailBranch51726 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39703372985) (Tr.node (17179869184, 33264182941) (Tr.node (17179869184,
    30985786349) (Tr.node (17179869184, 30135056500) (Tr.node (17179869184, 29591122343) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29782716266) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30354237396) (Tr.node (17179869184, 29619405221) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30001558837) .nil .nil) .nil))) tailBranch51725

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch51739 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31153808650) (Tr.node (17179869184, 30193708760) (Tr.node
    (17179869184, 29607014717) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29956652325) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30594459188) (Tr.node
    (17179869184, 29743883125) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30061690815) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29560591512) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39669335710)`. -/
def tailBranch51740 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39669335710) (Tr.node (17179869184, 33248611244) (Tr.node (17179869184,
    30983976858) (Tr.node (17179869184, 30134733015) (Tr.node (17179869184, 29590979174) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29782662831) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30354018052) (Tr.node (17179869184, 29619112813) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30001503205) .nil .nil) .nil))) tailBranch51739

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch51753 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31150879658) (Tr.node (17179869184, 30193132604) (Tr.node
    (17179869184, 29606973239) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29956276976) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30594452944) (Tr.node
    (17179869184, 29743372042) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30060773405) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29560495276) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39661549026)`. -/
def tailBranch51754 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39661549026) (Tr.node (17179869184, 33233074816) (Tr.node (17179869184,
    30982799184) (Tr.node (17179869184, 30134303473) (Tr.node (17179869184, 29590836041) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29782585812) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30353652971) (Tr.node (17179869184, 29618779527) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30001472796) .nil .nil) .nil))) tailBranch51753

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch51767 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31149198404) (Tr.node (17179869184, 30192707400) (Tr.node
    (17179869184, 29606944109) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29955963902) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30594446705) (Tr.node
    (17179869184, 29742861116) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30059712819) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29560415212) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39628064923)`. -/
def tailBranch51768 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39628064923) (Tr.node (17179869184, 33210438793) (Tr.node (17179869184,
    30981622743) (Tr.node (17179869184, 30133980265) (Tr.node (17179869184, 29590714645) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29782480927) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30353105501) (Tr.node (17179869184, 29618487274) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30001460038) .nil .nil) .nil))) tailBranch51767

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch51781 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31148418680) (Tr.node (17179869184, 30192132006) (Tr.node
    (17179869184, 29606914986) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29955707418) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30594436291) (Tr.node
    (17179869184, 29742407276) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30058796168) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29560319025) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39620272119)`. -/
def tailBranch51782 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39620272119) (Tr.node (17179869184, 33179412200) (Tr.node (17179869184,
    30979820390) (Tr.node (17179869184, 30133748211) (Tr.node (17179869184, 29590571588) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29782403950) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30352558404) (Tr.node (17179869184, 29618233339) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30001457379) .nil .nil) .nil))) tailBranch51781

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch51795 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31147640070) (Tr.node (17179869184, 30191556947) (Tr.node
    (17179869184, 29606885871) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29955451027) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30594425886) (Tr.node
    (17179869184, 29741953575) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30057879927) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29560222861) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39612520656)`. -/
def tailBranch51796 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39612520656) (Tr.node (17179869184, 33148455408) (Tr.node (17179869184,
    30978019920) (Tr.node (17179869184, 30133516274) (Tr.node (17179869184, 29590428567) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29782326999) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30352011679) (Tr.node (17179869184, 29617979476) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30001454721) .nil .nil) .nil))) tailBranch51795

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch51809 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31145969047) (Tr.node (17179869184, 30190982220) (Tr.node
    (17179869184, 29606856764) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29955138337) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30594419709) (Tr.node
    (17179869184, 29741443155) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30057096897) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29560142845) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39604810097)`. -/
def tailBranch51810 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39604810097) (Tr.node (17179869184, 33125937026) (Tr.node (17179869184,
    30976845997) (Tr.node (17179869184, 30133193654) (Tr.node (17179869184, 29590262130) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29782273618) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30351246686) (Tr.node (17179869184, 29617761200) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30001452064) .nil .nil) .nil))) tailBranch51809

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch51823 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31144300402) (Tr.node (17179869184, 30190557760) (Tr.node
    (17179869184, 29606837808) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29954825762) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30594409351) (Tr.node
    (17179869184, 29740989716) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30056436515) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29560077489) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39572561351)`. -/
def tailBranch51824 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39572561351) (Tr.node (17179869184, 33110488313) (Tr.node (17179869184,
    30975050005) (Tr.node (17179869184, 30132765539) (Tr.node (17179869184, 29590119174) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29782220255) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30350482212) (Tr.node (17179869184, 29617507492) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30001439343) .nil .nil) .nil))) tailBranch51823

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch51837 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31143523055) (Tr.node (17179869184, 30190260704) (Tr.node
    (17179869184, 29606818857) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29954451396) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30594399001) (Tr.node
    (17179869184, 29740479627) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30055888244) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29560025305) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39499450992)`. -/
def tailBranch51838 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39499450992) (Tr.node (17179869184, 33100758570) (Tr.node (17179869184,
    30972501897) (Tr.node (17179869184, 30132217157) (Tr.node (17179869184, 29589997904) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29782186140) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30349936330) (Tr.node (17179869184, 29617253857) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30001436685) .nil .nil) .nil))) tailBranch51837

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch51851 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31142746812) (Tr.node (17179869184, 30189963820) (Tr.node
    (17179869184, 29606799911) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29954077167) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30594388660) (Tr.node
    (17179869184, 29739969694) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30055340218) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29559973132) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39426720428)`. -/
def tailBranch51852 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39426720428) (Tr.node (17179869184, 33091050522) (Tr.node (17179869184,
    30969956441) (Tr.node (17179869184, 30131669052) (Tr.node (17179869184, 29589876663) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29782152037) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30349390819) (Tr.node (17179869184, 29617000293) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30001434029) .nil .nil) .nil))) tailBranch51851

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch51865 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31141088249) (Tr.node (17179869184, 30189540256) (Tr.node
    (17179869184, 29606788936) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29953635680) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30594382574) (Tr.node
    (17179869184, 29739399853) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30054792436) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29559907829) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39297944429)`. -/
def tailBranch51866 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39297944429) (Tr.node (17179869184, 33075732997) (Tr.node (17179869184,
    30967413633) (Tr.node (17179869184, 30130986095) (Tr.node (17179869184, 29589775305) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29782098741) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30348628223) (Tr.node (17179869184, 29616708699) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30001433937) .nil .nil) .nil))) tailBranch51865

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch51879 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31140313188) (Tr.node (17179869184, 30188967748) (Tr.node
    (17179869184, 29606783767) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29953194354) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30594372280) (Tr.node
    (17179869184, 29738890215) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30054346082) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29559827928) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39225713605)`. -/
def tailBranch51880 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39225713605) (Tr.node (17179869184, 33060449472) (Tr.node (17179869184,
    30965622966) (Tr.node (17179869184, 30130438478) (Tr.node (17179869184, 29589692043) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29782064654) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30348083317) (Tr.node (17179869184, 29616455269) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30001428937) .nil .nil) .nil))) tailBranch51879

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch51893 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31140088464) (Tr.node (17179869184, 30188544593) (Tr.node
    (17179869184, 29606772800) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29952680323) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30594293519) (Tr.node
    (17179869184, 29738380732) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30053990704) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29559762651) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39098580488)`. -/
def tailBranch51894 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39098580488) (Tr.node (17179869184, 33050783892) (Tr.node (17179869184,
    30963834157) (Tr.node (17179869184, 30130011155) (Tr.node (17179869184, 29589590741) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29782011401) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30347538780) (Tr.node (17179869184, 29616163853) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30001423939) .nil .nil) .nil))) tailBranch51893

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch51907 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31139864057) (Tr.node (17179869184, 30188121683) (Tr.node
    (17179869184, 29606761835) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29952166479) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30594214823) (Tr.node
    (17179869184, 29737871406) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30053635483) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29559697390) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 38972094362)`. -/
def tailBranch51908 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 38972094362) (Tr.node (17179869184, 33041139671) (Tr.node (17179869184,
    30962047202) (Tr.node (17179869184, 30129584048) (Tr.node (17179869184, 29589489463) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29781958165) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30346994612) (Tr.node (17179869184, 29615872519) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30001418944) .nil .nil) .nil))) tailBranch51907

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch51921 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31139094279) (Tr.node (17179869184, 30187550351) (Tr.node
    (17179869184, 29606756668) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29951725582) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30594204495) (Tr.node
    (17179869184, 29737302319) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30053189811) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29559632144) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 38776825810)`. -/
def tailBranch51922 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 38776825810) (Tr.node (17179869184, 33035797925) (Tr.node (17179869184,
    30959517453) (Tr.node (17179869184, 30129157155) (Tr.node (17179869184, 29589406255) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29781924101) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30346234557) (Tr.node (17179869184, 29615581267) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30001401610) .nil .nil) .nil))) tailBranch51921

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch51935 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31137456171) (Tr.node (17179869184, 30186979347) (Tr.node
    (17179869184, 29606745712) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29951212138) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30594198569) (Tr.node
    (17179869184, 29736670197) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30052643532) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29559552328) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 38582540984)`. -/
def tailBranch51936 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 38582540984) (Tr.node (17179869184, 33033486242) (Tr.node (17179869184,
    30956118072) (Tr.node (17179869184, 30128835356) (Tr.node (17179869184, 29589305032) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29781870908) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30345222996) (Tr.node (17179869184, 29615328093) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30001384283) .nil .nil) .nil))) tailBranch51935

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch51949 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31135820364) (Tr.node (17179869184, 30186557010) (Tr.node
    (17179869184, 29606726820) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29950771535) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30594133397) (Tr.node
    (17179869184, 29736101439) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30052198213) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29559487109) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 38306383649)`. -/
def tailBranch51950 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 38306383649) (Tr.node (17179869184, 33028175929) (Tr.node (17179869184,
    30953592718) (Tr.node (17179869184, 30128408948) (Tr.node (17179869184, 29589221860) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29781817732) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30344463811) (Tr.node (17179869184, 29615110311) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30001379286) .nil .nil) .nil))) tailBranch51949

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch51963 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31134186854) (Tr.node (17179869184, 30186134916) (Tr.node
    (17179869184, 29606707933) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29950331092) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30594068277) (Tr.node
    (17179869184, 29735532855) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30051753093) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29559421905) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 38031603663)`. -/
def tailBranch51964 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 38031603663) (Tr.node (17179869184, 33022877248) (Tr.node (17179869184,
    30951069972) (Tr.node (17179869184, 30127982754) (Tr.node (17179869184, 29589138709) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29781764574) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30343705138) (Tr.node (17179869184, 29614892590) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30001374291) .nil .nil) .nil))) tailBranch51963

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch51977 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31133418427) (Tr.node (17179869184, 30185713065) (Tr.node
    (17179869184, 29606696981) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29949957825) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30594003211) (Tr.node
    (17179869184, 29734901353) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30051207637) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29559342153) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37839467127)`. -/
def tailBranch51978 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37839467127) (Tr.node (17179869184, 33013391592) (Tr.node (17179869184,
    30949288737) (Tr.node (17179869184, 30127661341) (Tr.node (17179869184, 29589055579) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29781730539) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30343162139) (Tr.node (17179869184, 29614707561) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30001374195) .nil .nil) .nil))) tailBranch51977

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch51991 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31133191629) (Tr.node (17179869184, 30185143650) (Tr.node
    (17179869184, 29606678106) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29949646138) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30593997237) (Tr.node
    (17179869184, 29734203672) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30050662423) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29559246395) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37714633271)`. -/
def tailBranch51992 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37714633271) (Tr.node (17179869184, 33008108202) (Tr.node (17179869184,
    30948119170) (Tr.node (17179869184, 30127235631) (Tr.node (17179869184, 29588954470) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29781677423) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30342404646) (Tr.node (17179869184, 29614552550) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30001371594) .nil .nil) .nil))) tailBranch51991

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch52005 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31132426328) (Tr.node (17179869184, 30184722205) (Tr.node
    (17179869184, 29606667159) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29949334564) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30593987194) (Tr.node
    (17179869184, 29733506204) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30050217811) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29559166676) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37642198939)`. -/
def tailBranch52006 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37642198939) (Tr.node (17179869184, 33002836309) (Tr.node (17179869184,
    30947432225) (Tr.node (17179869184, 30126691119) (Tr.node (17179869184, 29588871377) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29781601014) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30341862246) (Tr.node (17179869184, 29614424888) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30001371498) .nil .nil) .nil))) tailBranch52005

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch52019 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31131662095) (Tr.node (17179869184, 30184301002) (Tr.node
    (17179869184, 29606656214) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29949023102) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30593977158) (Tr.node
    (17179869184, 29732808948) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30049773396) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29559086976) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37570118810)`. -/
def tailBranch52020 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37570118810) (Tr.node (17179869184, 32997575865) (Tr.node (17179869184,
    30946745985) (Tr.node (17179869184, 30126146880) (Tr.node (17179869184, 29588788303) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29781524632) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30341320212) (Tr.node (17179869184, 29614297261) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30001371403) .nil .nil) .nil))) tailBranch52019

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch52033 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31131435188) (Tr.node (17179869184, 30183732751) (Tr.node
    (17179869184, 29606645272) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29948650445) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30593971244) (Tr.node
    (17179869184, 29732042347) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30049229002) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558991293) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37535624757)`. -/
def tailBranch52034 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37535624757) (Tr.node (17179869184, 32988203348) (Tr.node (17179869184,
    30945581141) (Tr.node (17179869184, 30125721697) (Tr.node (17179869184, 29588721463) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29781420772) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30340778542) (Tr.node (17179869184, 29614194303) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30001366435) .nil .nil) .nil))) tailBranch52033

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch52047 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31131428852) (Tr.node (17179869184, 30182995681) (Tr.node
    (17179869184, 29606626425) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29948211158) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30593961253) (Tr.node
    (17179869184, 29731345497) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30048684848) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558895632) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37524855622)`. -/
def tailBranch52048 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37524855622) (Tr.node (17179869184, 32982958025) (Tr.node (17179869184,
    30943813175) (Tr.node (17179869184, 30125296727) (Tr.node (17179869184, 29588654640) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29781344431) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30340023557) (Tr.node (17179869184, 29614066756) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30001366339) .nil .nil) .nil))) tailBranch52047

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch52061 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31131203099) (Tr.node (17179869184, 30182068099) (Tr.node
    (17179869184, 29606615487) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29947699819) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30593955371) (Tr.node
    (17179869184, 29730579385) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30048240941) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558815980) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37514138387)`. -/
def tailBranch52062 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37514138387) (Tr.node (17179869184, 32973636069) (Tr.node (17179869184,
    30942047022) (Tr.node (17179869184, 30124975939) (Tr.node (17179869184, 29588571637) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29781240650) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30339482484) (Tr.node (17179869184, 29613963850) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30001366243) .nil .nil) .nil))) tailBranch52061

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch52075 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130977659) (Tr.node (17179869184, 30181141049) (Tr.node
    (17179869184, 29606604552) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29947188664) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30593949493) (Tr.node
    (17179869184, 29729813506) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30047797230) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558736347) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37503472554)`. -/
def tailBranch52076 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37503472554) (Tr.node (17179869184, 32964334182) (Tr.node (17179869184,
    30940282677) (Tr.node (17179869184, 30124655312) (Tr.node (17179869184, 29588488654) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29781136903) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30338941774) (Tr.node (17179869184, 29613860974) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30001366147) .nil .nil) .nil))) tailBranch52075

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch52089 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130971174) (Tr.node (17179869184, 30180405040) (Tr.node
    (17179869184, 29606585724) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29946600102) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30593943620) (Tr.node
    (17179869184, 29728975175) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30047253893) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558671244) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37502930838)`. -/
def tailBranch52090 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37502930838) (Tr.node (17179869184, 32949840297) (Tr.node (17179869184,
    30939120941) (Tr.node (17179869184, 30124424072) (Tr.node (17179869184, 29588387758) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29781033190) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30338578984) (Tr.node (17179869184, 29613758126) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30001361198) .nil .nil) .nil))) tailBranch52089

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch52103 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130964698) (Tr.node (17179869184, 30179669453) (Tr.node
    (17179869184, 29606556877) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29945928740) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30593933748) (Tr.node
    (17179869184, 29728209741) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30046600950) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558619203) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37499798650)`. -/
def tailBranch52104 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37499798650) (Tr.node (17179869184, 32940568365) (Tr.node (17179869184,
    30938435519) (Tr.node (17179869184, 30124103813) (Tr.node (17179869184, 29588286886) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29780897898) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30338358564) (Tr.node (17179869184, 29613677241) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30001361101) .nil .nil) .nil))) tailBranch52103

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch52117 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130867420) (Tr.node (17179869184, 30178744224) (Tr.node
    (17179869184, 29606538057) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29945340574) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30593927906) (Tr.node
    (17179869184, 29727444541) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30045948297) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558578759) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37499279262)`. -/
def tailBranch52118 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37499279262) (Tr.node (17179869184, 32926148803) (Tr.node (17179869184,
    30937276704) (Tr.node (17179869184, 30123872763) (Tr.node (17179869184, 29588166372) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29780794244) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30338245105) (Tr.node (17179869184, 29613615675) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30001356159) .nil .nil) .nil))) tailBranch52117

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch52131 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130770276) (Tr.node (17179869184, 30177819525) (Tr.node
    (17179869184, 29606519242) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29944752620) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30593922069) (Tr.node
    (17179869184, 29726679574) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30045295932) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558538325) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37498762318)`. -/
def tailBranch52132 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37498762318) (Tr.node (17179869184, 32911760019) (Tr.node (17179869184,
    30936119070) (Tr.node (17179869184, 30123641829) (Tr.node (17179869184, 29588045887) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29780690624) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30338131722) (Tr.node (17179869184, 29613554125) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30001351219) .nil .nil) .nil))) tailBranch52131

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch52145 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130673266) (Tr.node (17179869184, 30176683962) (Tr.node
    (17179869184, 29606490424) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29944242252) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30593858719) (Tr.node
    (17179869184, 29725914839) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30044753417) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558508018) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37495755268)`. -/
def tailBranch52146 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37495755268) (Tr.node (17179869184, 32902527804) (Tr.node (17179869184,
    30934962616) (Tr.node (17179869184, 30123322145) (Tr.node (17179869184, 29587904035) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29780614401) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30338089950) (Tr.node (17179869184, 29613509245) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30001334141) .nil .nil) .nil))) tailBranch52145

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch52159 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130576390) (Tr.node (17179869184, 30175549048) (Tr.node
    (17179869184, 29606461614) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29943654750) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30593852870) (Tr.node
    (17179869184, 29725219520) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30044101680) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558467604) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37478414075)`. -/
def tailBranch52160 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37478414075) (Tr.node (17179869184, 32888212262) (Tr.node (17179869184,
    30933213076) (Tr.node (17179869184, 30123091400) (Tr.node (17179869184, 29587783605) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29780561363) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30338048207) (Tr.node (17179869184, 29613447735) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30001297647) .nil .nil) .nil))) tailBranch52159

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch52173 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130570299) (Tr.node (17179869184, 30174625704) (Tr.node
    (17179869184, 29606442809) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29943067461) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30593789692) (Tr.node
    (17179869184, 29724455272) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30043330820) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558427200) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37435224331)`. -/
def tailBranch52174 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37435224331) (Tr.node (17179869184, 32879009580) (Tr.node (17179869184,
    30932058432) (Tr.node (17179869184, 30122860770) (Tr.node (17179869184, 29587682835) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29780527306) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30338042982) (Tr.node (17179869184, 29613366994) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30001234477) .nil .nil) .nil))) tailBranch52173

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch52187 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130564217) (Tr.node (17179869184, 30173702887) (Tr.node
    (17179869184, 29606424009) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29942480383) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30593726566) (Tr.node
    (17179869184, 29723691257) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30042560300) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558386805) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37392234079)`. -/
def tailBranch52188 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37392234079) (Tr.node (17179869184, 32869826376) (Tr.node (17179869184,
    30930904961) (Tr.node (17179869184, 30122630255) (Tr.node (17179869184, 29587582090) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29780493261) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30338037761) (Tr.node (17179869184, 29613286275) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30001171332) .nil .nil) .nil))) tailBranch52187

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch52201 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130558143) (Tr.node (17179869184, 30172570167) (Tr.node
    (17179869184, 29606395227) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29941810928) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30593720688) (Tr.node
    (17179869184, 29722996531) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30041909325) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558356520) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37312568161)`. -/
def tailBranch52202 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37312568161) (Tr.node (17179869184, 32864600940) (Tr.node (17179869184,
    30929162073) (Tr.node (17179869184, 30122399855) (Tr.node (17179869184, 29587461759) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29780459226) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30337996173) (Tr.node (17179869184, 29613183738) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30001134863) .nil .nil) .nil))) tailBranch52201

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch52215 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130342318) (Tr.node (17179869184, 30171648288) (Tr.node
    (17179869184, 29606376434) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29941053755) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30593714815) (Tr.node
    (17179869184, 29722233001) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30041367731) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558316146) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37185493764)`. -/
def tailBranch52216 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37185493764) (Tr.node (17179869184, 32855465888) (Tr.node (17179869184,
    30928010403) (Tr.node (17179869184, 30122081156) (Tr.node (17179869184, 29587361058) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29780406279) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30337990946) (Tr.node (17179869184, 29613081230) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30001117781) .nil .nil) .nil))) tailBranch52215

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch52229 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130336178) (Tr.node (17179869184, 30170726934) (Tr.node
    (17179869184, 29606347671) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29940384751) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30593705318) (Tr.node
    (17179869184, 29721397465) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30040925381) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558285873) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37000576351)`. -/
def tailBranch52230 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37000576351) (Tr.node (17179869184, 32846350048) (Tr.node (17179869184,
    30927327082) (Tr.node (17179869184, 30121850944) (Tr.node (17179869184, 29587260383) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29780372261) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30337987445) (Tr.node (17179869184, 29613000568) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30001100706) .nil .nil) .nil))) tailBranch52229

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch52243 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130330046) (Tr.node (17179869184, 30169806104) (Tr.node
    (17179869184, 29606318915) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29939715988) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30593695829) (Tr.node
    (17179869184, 29720562182) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30040483227) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558255606) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 36816497568)`. -/
def tailBranch52244 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 36816497568) (Tr.node (17179869184, 32837253338) (Tr.node (17179869184,
    30926644452) (Tr.node (17179869184, 30121620847) (Tr.node (17179869184, 29587159732) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29780338255) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30337983948) (Tr.node (17179869184, 29612919929) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30001083638) .nil .nil) .nil))) tailBranch52243

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch52257 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130116079) (Tr.node (17179869184, 30169073802) (Tr.node
    (17179869184, 29606300133) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29939047465) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30593690012) (Tr.node
    (17179869184, 29719651741) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30040130131) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558233981) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 36565069206)`. -/
def tailBranch52258 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 36565069206) (Tr.node (17179869184, 32828175679) (Tr.node (17179869184,
    30925497339) (Tr.node (17179869184, 30121464742) (Tr.node (17179869184, 29587076940) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29780285374) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30337978756) (Tr.node (17179869184, 29612839312) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30001066576) .nil .nil) .nil))) tailBranch52257

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch52271 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130109882) (Tr.node (17179869184, 30168154133) (Tr.node
    (17179869184, 29606271395) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29938291479) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30593627679) (Tr.node
    (17179869184, 29718741577) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30039856023) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558203730) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 36382363349)`. -/
def tailBranch52272 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 36382363349) (Tr.node (17179869184, 32822976804) (Tr.node (17179869184,
    30924351384) (Tr.node (17179869184, 30121368268) (Tr.node (17179869184, 29586976343) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29780232510) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30337937520) (Tr.node (17179869184, 29612758718) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30001061605) .nil .nil) .nil))) tailBranch52271

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch52285 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130103693) (Tr.node (17179869184, 30167026027) (Tr.node
    (17179869184, 29606242665) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29937535764) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30593621851) (Tr.node
    (17179869184, 29717753113) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30039503274) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558182113) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 36256965421)`. -/
def tailBranch52286 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 36256965421) (Tr.node (17179869184, 32813946156) (Tr.node (17179869184,
    30923670003) (Tr.node (17179869184, 30121317107) (Tr.node (17179869184, 29586893587) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29780198526) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30337896311) (Tr.node (17179869184, 29612656380) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30001056636) .nil .nil) .nil))) tailBranch52285

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch52299 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130097512) (Tr.node (17179869184, 30165898562) (Tr.node
    (17179869184, 29606213942) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29936780320) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30593616027) (Tr.node
    (17179869184, 29716764950) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30039150681) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558160500) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 36132126061)`. -/
def tailBranch52300 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 36132126061) (Tr.node (17179869184, 32804934303) (Tr.node (17179869184,
    30922989309) (Tr.node (17179869184, 30121265972) (Tr.node (17179869184, 29586810852) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29780164553) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30337855129) (Tr.node (17179869184, 29612554071) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30001051669) .nil .nil) .nil))) tailBranch52299

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch52313 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130005929) (Tr.node (17179869184, 30164980234) (Tr.node
    (17179869184, 29606195172) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29936112666) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30593553982) (Tr.node
    (17179869184, 29715855567) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30038876870) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558146068) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 36007840313)`. -/
def tailBranch52314 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 36007840313) (Tr.node (17179869184, 32799754090) (Tr.node (17179869184,
    30921847866) (Tr.node (17179869184, 30121245847) (Tr.node (17179869184, 29586710338) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29780111755) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30337849914) (Tr.node (17179869184, 29612473534) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30001046704) .nil .nil) .nil))) tailBranch52313

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch52327 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31129914470) (Tr.node (17179869184, 30164249407) (Tr.node
    (17179869184, 29606184242) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29935357797) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30593491986) (Tr.node
    (17179869184, 29715021647) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30038671836) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558137368) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35829168689)`. -/
def tailBranch52328 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35829168689) (Tr.node (17179869184, 32797342132) (Tr.node (17179869184,
    30921168136) (Tr.node (17179869184, 30121194781) (Tr.node (17179869184, 29586590329) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29780058975) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30337846512) (Tr.node (17179869184, 29612371289) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30001029700) .nil .nil) .nil))) tailBranch52327

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch52341 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31129908475) (Tr.node (17179869184, 30163684518) (Tr.node
    (17179869184, 29606179043) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29934690591) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30593430040) (Tr.node
    (17179869184, 29714259880) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30038466893) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558122943) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35705756599)`. -/
def tailBranch52342 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35705756599) (Tr.node (17179869184, 32792190115) (Tr.node (17179869184,
    30920029508) (Tr.node (17179869184, 30121098675) (Tr.node (17179869184, 29586470349) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29780025025) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30337841316) (Tr.node (17179869184, 29612269073) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30001024736) .nil .nil) .nil))) tailBranch52341

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch52355 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31129902488) (Tr.node (17179869184, 30163119949) (Tr.node
    (17179869184, 29606173845) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29934023625) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30593368144) (Tr.node
    (17179869184, 29713498344) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30038262040) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558108522) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35582884607)`. -/
def tailBranch52356 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35582884607) (Tr.node (17179869184, 32787048732) (Tr.node (17179869184,
    30918892023) (Tr.node (17179869184, 30121002617) (Tr.node (17179869184, 29586350399) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29779991086) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30337836124) (Tr.node (17179869184, 29612166885) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30001019773) .nil .nil) .nil))) tailBranch52355

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch52369 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31129695072) (Tr.node (17179869184, 30162699669) (Tr.node
    (17179869184, 29606162927) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29933269632) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30593362259) (Tr.node
    (17179869184, 29712805614) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30038057277) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558094104) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35504360313)`. -/
def tailBranch52370 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35504360313) (Tr.node (17179869184, 32784642515) (Tr.node (17179869184,
    30918213536) (Tr.node (17179869184, 30120847523) (Tr.node (17179869184, 29586249970) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29779971822) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30337795254) (Tr.node (17179869184, 29612086421) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30001002803) .nil .nil) .nil))) tailBranch52369

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch52383 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31129002071) (Tr.node (17179869184, 30162402297) (Tr.node
    (17179869184, 29606157731) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29932515910) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30593353216) (Tr.node
    (17179869184, 29712178394) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30037911166) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558085409) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35460041032)`. -/
def tailBranch52384 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35460041032) (Tr.node (17179869184, 32782241245) (Tr.node (17179869184,
    30917078845) (Tr.node (17179869184, 30120751535) (Tr.node (17179869184, 29586167324) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29779963100) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30337790056) (Tr.node (17179869184, 29612025078) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30000997841) .nil .nil) .nil))) tailBranch52383

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch52397 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31127541622) (Tr.node (17179869184, 30161982568) (Tr.node
    (17179869184, 29606146821) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29931669961) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30593282128) (Tr.node
    (17179869184, 29711551365) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30037706610) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558071000) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35440040791)`. -/
def tailBranch52398 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35440040791) (Tr.node (17179869184, 32777144720) (Tr.node (17179869184,
    30915945290) (Tr.node (17179869184, 30120655593) (Tr.node (17179869184, 29586066949) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29779960794) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30337786715) (Tr.node (17179869184, 29611980257) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30000992881) .nil .nil) .nil))) tailBranch52397

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch52411 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31126083136) (Tr.node (17179869184, 30161563077) (Tr.node
    (17179869184, 29606135914) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29930824316) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30593211097) (Tr.node
    (17179869184, 29710924525) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30037502144) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558056593) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35420126572)`. -/
def tailBranch52412 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35420126572) (Tr.node (17179869184, 32772058629) (Tr.node (17179869184,
    30914812869) (Tr.node (17179869184, 30120559699) (Tr.node (17179869184, 29585966600) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29779958489) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30337783376) (Tr.node (17179869184, 29611935448) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30000987923) .nil .nil) .nil))) tailBranch52411

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch52425 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31125391244) (Tr.node (17179869184, 30161266082) (Tr.node
    (17179869184, 29606130719) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29929978973) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30593019629) (Tr.node
    (17179869184, 29710232694) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30037356179) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558042190) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35414789905)`. -/
def tailBranch52426 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35414789905) (Tr.node (17179869184, 32769663118) (Tr.node (17179869184,
    30914135901) (Tr.node (17179869184, 30120463852) (Tr.node (17179869184, 29585846822) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29779949781) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30337778214) (Tr.node (17179869184, 29611874166) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30000970997) .nil .nil) .nil))) tailBranch52425

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch52439 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31125182461) (Tr.node (17179869184, 30161070384) (Tr.node
    (17179869184, 29606119819) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29929036295) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30592948638) (Tr.node
    (17179869184, 29709472709) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30037258840) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558020648) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35409475997)`. -/
def tailBranch52440 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35409475997) (Tr.node (17179869184, 32767272492) (Tr.node (17179869184,
    30913797305) (Tr.node (17179869184, 30120309272) (Tr.node (17179869184, 29585746517) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29779941076) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30337737686) (Tr.node (17179869184, 29611829379) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30000954078) .nil .nil) .nil))) tailBranch52439

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch52453 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31124973956) (Tr.node (17179869184, 30160773788) (Tr.node
    (17179869184, 29606101128) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29927991057) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30592939502) (Tr.node
    (17179869184, 29708781276) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30037113025) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558006250) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35389976171)`. -/
def tailBranch52454 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35389976171) (Tr.node (17179869184, 32762230327) (Tr.node (17179869184,
    30913122080) (Tr.node (17179869184, 30120213494) (Tr.node (17179869184, 29585646237) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29779932374) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30337732518) (Tr.node (17179869184, 29611768136) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30000949119) .nil .nil) .nil))) tailBranch52453

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch52467 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31124765731) (Tr.node (17179869184, 30160477359) (Tr.node
    (17179869184, 29606082443) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29926946192) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30592930373) (Tr.node
    (17179869184, 29708090053) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30036967274) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557991855) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35370558798)`. -/
def tailBranch52468 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35370558798) (Tr.node (17179869184, 32757198399) (Tr.node (17179869184,
    30912447528) (Tr.node (17179869184, 30120117763) (Tr.node (17179869184, 29585545981) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29779923675) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30337727353) (Tr.node (17179869184, 29611706911) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30000944162) .nil .nil) .nil))) tailBranch52467

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch52481 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31124758684) (Tr.node (17179869184, 30160181097) (Tr.node
    (17179869184, 29606053889) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29925793627) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30592859695) (Tr.node
    (17179869184, 29707330799) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30036763394) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557983166) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35328489401)`. -/
def tailBranch52482 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35328489401) (Tr.node (17179869184, 32754813550) (Tr.node (17179869184,
    30912109387) (Tr.node (17179869184, 30120066750) (Tr.node (17179869184, 29585445750) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29779921368) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30337686974) (Tr.node (17179869184, 29611662153) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30000939207) .nil .nil) .nil))) tailBranch52481

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch52495 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31124751646) (Tr.node (17179869184, 30159985687) (Tr.node
    (17179869184, 29606025344) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29924749471) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30592669693) (Tr.node
    (17179869184, 29706639973) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30036559603) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557968780) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35309157917)`. -/
def tailBranch52496 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35309157917) (Tr.node (17179869184, 32749808279) (Tr.node (17179869184,
    30911436565) (Tr.node (17179869184, 30119971140) (Tr.node (17179869184, 29585363232) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29779912677) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30337578168) (Tr.node (17179869184, 29611600967) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30000939090) .nil .nil) .nil))) tailBranch52495

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch52509 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31124545152) (Tr.node (17179869184, 30159790387) (Tr.node
    (17179869184, 29605984859) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29923705688) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30592302869) (Tr.node
    (17179869184, 29706014305) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30036413996) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557954397) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35303752979)`. -/
def tailBranch52510 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35303752979) (Tr.node (17179869184, 32744813111) (Tr.node (17179869184,
    30910316054) (Tr.node (17179869184, 30119817101) (Tr.node (17179869184, 29585263055) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29779893526) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30337469435) (Tr.node (17179869184, 29611556229) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30000936724) .nil .nil) .nil))) tailBranch52509

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch52523 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31124338933) (Tr.node (17179869184, 30159595197) (Tr.node
    (17179869184, 29605944385) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29922662278) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30591936334) (Tr.node
    (17179869184, 29705388825) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30036268454) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557940017) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35298370515)`. -/
def tailBranch52524 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35298370515) (Tr.node (17179869184, 32739828003) (Tr.node (17179869184,
    30909196653) (Tr.node (17179869184, 30119663138) (Tr.node (17179869184, 29585162902) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29779874381) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30337360772) (Tr.node (17179869184, 29611511504) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30000934360) .nil .nil) .nil))) tailBranch52523

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch52537 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31124331758) (Tr.node (17179869184, 30159299789) (Tr.node
    (17179869184, 29605903922) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29921511478) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30591746549) (Tr.node
    (17179869184, 29704825204) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30036171260) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557918522) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35298293179)`. -/
def tailBranch52538 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35298293179) (Tr.node (17179869184, 32737449453) (Tr.node (17179869184,
    30908525056) (Tr.node (17179869184, 30119437033) (Tr.node (17179869184, 29585043398) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29779865693) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30337252182) (Tr.node (17179869184, 29611450379) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30000934243) .nil .nil) .nil))) tailBranch52537

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch52551 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31124126528) (Tr.node (17179869184, 30158883621) (Tr.node
    (17179869184, 29605875398) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29920248110) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30591675722) (Tr.node
    (17179869184, 29704200121) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30036112659) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557897032) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35298216161)`. -/
def tailBranch52552 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35298216161) (Tr.node (17179869184, 32732490496) (Tr.node (17179869184,
    30908186943) (Tr.node (17179869184, 30119211040) (Tr.node (17179869184, 29584902846) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29779846565) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30337042517) (Tr.node (17179869184, 29611405675) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30000931883) .nil .nil) .nil))) tailBranch52551

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch52565 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31124119289) (Tr.node (17179869184, 30158588483) (Tr.node
    (17179869184, 29605856725) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29918867011) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30591486353) (Tr.node
    (17179869184, 29703510437) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30036015569) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557867009) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35298139460)`. -/
def tailBranch52566 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35298139460) (Tr.node (17179869184, 32724029700) (Tr.node (17179869184,
    30907517058) (Tr.node (17179869184, 30119057240) (Tr.node (17179869184, 29584783396) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29779812939) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30336934013) (Tr.node (17179869184, 29611374821) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30000929524) .nil .nil) .nil))) tailBranch52565

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch52579 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31124112060) (Tr.node (17179869184, 30158293511) (Tr.node
    (17179869184, 29605838058) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29917486403) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30591297133) (Tr.node
    (17179869184, 29702820961) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30035918522) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557836994) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35298063073)`. -/
def tailBranch52580 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35298063073) (Tr.node (17179869184, 32715585808) (Tr.node (17179869184,
    30906847835) (Tr.node (17179869184, 30118903515) (Tr.node (17179869184, 29584663975) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29779779324) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30336825581) (Tr.node (17179869184, 29611343975) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30000927165) .nil .nil) .nil))) tailBranch52579

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch52593 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31123908520) (Tr.node (17179869184, 30158098617) (Tr.node
    (17179869184, 29605827156) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29916224305) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30591108062) (Tr.node
    (17179869184, 29702063790) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30035859967) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557815515) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35297986997)`. -/
def tailBranch52594 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35297986997) (Tr.node (17179869184, 32710644406) (Tr.node (17179869184,
    30906510179) (Tr.node (17179869184, 30118808031) (Tr.node (17179869184, 29584523537) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29779727176) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30336717219) (Tr.node (17179869184, 29611313137) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30000915537) .nil .nil) .nil))) tailBranch52593

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch52607 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31123901227) (Tr.node (17179869184, 30157903832) (Tr.node
    (17179869184, 29605808501) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29914844725) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30591037246) (Tr.node
    (17179869184, 29701235799) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30035830212) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557785515) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35295096646)`. -/
def tailBranch52608 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35295096646) (Tr.node (17179869184, 32708264387) (Tr.node (17179869184,
    30906172856) (Tr.node (17179869184, 30118654489) (Tr.node (17179869184, 29584383133) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29779693577) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30336676774) (Tr.node (17179869184, 29611268496) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30000903914) .nil .nil) .nil))) tailBranch52607

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch52621 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31123698656) (Tr.node (17179869184, 30157609479) (Tr.node
    (17179869184, 29605797603) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29913583484) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30590848587) (Tr.node
    (17179869184, 29700479064) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30035800470) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557764044) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35295025506)`. -/
def tailBranch52622 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35295025506) (Tr.node (17179869184, 32703348586) (Tr.node (17179869184,
    30906054084) (Tr.node (17179869184, 30118559074) (Tr.node (17179869184, 29584263790) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29779674460) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30336568609) (Tr.node (17179869184, 29611223867) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30000876026) .nil .nil) .nil))) tailBranch52621

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch52635 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31123496351) (Tr.node (17179869184, 30157315292) (Tr.node
    (17179869184, 29605786708) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29912322692) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30590660077) (Tr.node
    (17179869184, 29699722556) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30035770741) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557742578) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35294954652)`. -/
def tailBranch52636 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35294954652) (Tr.node (17179869184, 32698442530) (Tr.node (17179869184,
    30905935429) (Tr.node (17179869184, 30118463705) (Tr.node (17179869184, 29584144476) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29779655349) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30336460515) (Tr.node (17179869184, 29611179250) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30000848148) .nil .nil) .nil))) tailBranch52635

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch52649 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31122835720) (Tr.node (17179869184, 30157120734) (Tr.node
    (17179869184, 29605768071) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29911062350) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30590297733) (Tr.node
    (17179869184, 29698966276) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30035760114) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557712603) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35290090666)`. -/
def tailBranch52650 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35290090666) (Tr.node (17179869184, 32696068409) (Tr.node (17179869184,
    30905816890) (Tr.node (17179869184, 30118310452) (Tr.node (17179869184, 29584004186) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29779646651) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30336252346) (Tr.node (17179869184, 29611134646) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30000797040) .nil .nil) .nil))) tailBranch52649

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch52663 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31121455452) (Tr.node (17179869184, 30156826937) (Tr.node
    (17179869184, 29605749440) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29909684861) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30589935674) (Tr.node
    (17179869184, 29698277925) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30035758970) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557672707) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35285246096)`. -/
def tailBranch52664 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35285246096) (Tr.node (17179869184, 32691187588) (Tr.node (17179869184,
    30905481696) (Tr.node (17179869184, 30118085729) (Tr.node (17179869184, 29583841234) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29779644317) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30336044312) (Tr.node (17179869184, 29611073729) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30000769177) .nil .nil) .nil))) tailBranch52663

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch52677 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31120795780) (Tr.node (17179869184, 30156413668) (Tr.node
    (17179869184, 29605721014) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29908425374) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30589573898) (Tr.node
    (17179869184, 29697654270) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30035757827) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557632821) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35285167704)`. -/
def tailBranch52678 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35285167704) (Tr.node (17179869184, 32686316385) (Tr.node (17179869184,
    30905363231) (Tr.node (17179869184, 30117861116) (Tr.node (17179869184, 29583653936) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29779635627) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30335936321) (Tr.node (17179869184, 29610993975) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30000718119) .nil .nil) .nil))) tailBranch52677

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch52691 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31120136971) (Tr.node (17179869184, 30156000630) (Tr.node
    (17179869184, 29605692595) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29907166335) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30589212406) (Tr.node
    (17179869184, 29697030802) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30035756685) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557592943) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35285089622)`. -/
def tailBranch52692 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35285089622) (Tr.node (17179869184, 32681454761) (Tr.node (17179869184,
    30905244883) (Tr.node (17179869184, 30117636612) (Tr.node (17179869184, 29583466683) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29779626940) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30335828400) (Tr.node (17179869184, 29610914243) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30000667081) .nil .nil) .nil))) tailBranch52691

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch52705 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31119479023) (Tr.node (17179869184, 30155448115) (Tr.node
    (17179869184, 29605673973) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29906019857) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30589024178) (Tr.node
    (17179869184, 29696407521) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30035755437) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557541744) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35280368197)`. -/
def tailBranch52706 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35280368197) (Tr.node (17179869184, 32673236257) (Tr.node (17179869184,
    30905232772) (Tr.node (17179869184, 30117327263) (Tr.node (17179869184, 29583253417) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29779618256) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30335787871) (Tr.node (17179869184, 29610853367) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30000585930) .nil .nil) .nil))) tailBranch52705

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch52719 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31119275751) (Tr.node (17179869184, 30154736060) (Tr.node
    (17179869184, 29605645572) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29904980595) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30588836097) (Tr.node
    (17179869184, 29695720058) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30035754298) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557490558) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35263953968)`. -/
def tailBranch52720 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35263953968) (Tr.node (17179869184, 32668387953) (Tr.node (17179869184,
    30905217529) (Tr.node (17179869184, 30116919601) (Tr.node (17179869184, 29583012459) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29779599207) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30335782352) (Tr.node (17179869184, 29610792509) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30000534921) .nil .nil) .nil))) tailBranch52719

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35259237548)`. -/
def tailBranch52733 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35259237548) (Tr.node (17179869184, 31119267377) (Tr.node (17179869184,
    30154024402) (Tr.node (17179869184, 29605626958) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29904043217) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30588764942) (Tr.node (17179869184, 29694965308) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30035753159) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557450703) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch52734 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch52733 tailBranch49149

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35254539516)`. -/
def tailBranch52747 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35254539516) (Tr.node (17179869184, 31119259013) (Tr.node (17179869184,
    30153313142) (Tr.node (17179869184, 29605608349) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29903106172) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30588693842) (Tr.node (17179869184, 29694210785) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30035752020) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557410857) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch52748 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch52747 tailBranch49163

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35254441362)`. -/
def tailBranch52761 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35254441362) (Tr.node (17179869184, 31119057372) (Tr.node (17179869184,
    30152761609) (Tr.node (17179869184, 29605597460) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29902169460) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30588683808) (Tr.node (17179869184, 29693523901) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30035741479) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557380918) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch52762 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch52761 tailBranch49177

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35252110978)`. -/
def tailBranch52775 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35252110978) (Tr.node (17179869184, 31119048945) (Tr.node (17179869184,
    30152349376) (Tr.node (17179869184, 29605578863) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29901329174) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30588612888) (Tr.node (17179869184, 29692837224) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30035712054) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557341093) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch52776 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch52775 tailBranch49191

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35252017954)`. -/
def tailBranch52789 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35252017954) (Tr.node (17179869184, 31118978974) (Tr.node (17179869184,
    30152056080) (Tr.node (17179869184, 29605560271) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29900393162) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30588602844) (Tr.node (17179869184, 29692214934) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30035654288) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557289979) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch52790 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch52789 tailBranch49205

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35251925288)`. -/
def tailBranch52803 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35251925288) (Tr.node (17179869184, 31118909093) (Tr.node (17179869184,
    30151762947) (Tr.node (17179869184, 29605541683) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29899457480) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30588592807) (Tr.node (17179869184, 29691592831) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30035596548) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557238876) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch52804 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch52803 tailBranch49219

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35251832976)`. -/
def tailBranch52817 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35251832976) (Tr.node (17179869184, 31118900866) (Tr.node (17179869184,
    30151568355) (Tr.node (17179869184, 29605530801) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29898421055) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30588522190) (Tr.node (17179869184, 29691031874) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30035567140) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557175090) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch52818 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch52817 tailBranch49233

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35247420600)`. -/
def tailBranch52831 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35247420600) (Tr.node (17179869184, 31118892650) (Tr.node (17179869184,
    30151275608) (Tr.node (17179869184, 29605512225) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29897278812) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30588336395) (Tr.node (17179869184, 29690410163) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30035556585) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557124008) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch52832 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch52831 tailBranch49247

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35247324813)`. -/
def tailBranch52845 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35247324813) (Tr.node (17179869184, 31118884445) (Tr.node (17179869184,
    30151081183) (Tr.node (17179869184, 29605483918) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29896243084) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30588150745) (Tr.node (17179869184, 29689849525) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30035555426) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557084217) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch52846 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch52845 tailBranch49261

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35247229388)`. -/
def tailBranch52859 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35247229388) (Tr.node (17179869184, 31118876251) (Tr.node (17179869184,
    30150886866) (Tr.node (17179869184, 29605455619) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29895207723) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30587965238) (Tr.node (17179869184, 29689289055) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30035554267) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557044434) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch52860 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch52859 tailBranch49275

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35242922819)`. -/
def tailBranch52873 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35242922819) (Tr.node (17179869184, 31118680348) (Tr.node (17179869184,
    30150594727) (Tr.node (17179869184, 29605437053) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29894172728) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30587894636) (Tr.node (17179869184, 29688667941) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30035553109) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557004661) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch52874 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch52873 tailBranch49289

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35242823985)`. -/
def tailBranch52887 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35242823985) (Tr.node (17179869184, 31118672092) (Tr.node (17179869184,
    30150185034) (Tr.node (17179869184, 29605418492) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29893138100) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30587709527) (Tr.node (17179869184, 29687983105) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30035551918) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29556953634) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch52888 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch52887 tailBranch49303

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35238576729)`. -/
def tailBranch52901 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35238576729) (Tr.node (17179869184, 31118604500) (Tr.node (17179869184,
    30149893160) (Tr.node (17179869184, 29605390220) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29892204491) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30587638966) (Tr.node (17179869184, 29687298475) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30035550763) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29556889960) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch52902 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch52901 tailBranch49317

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35234345292)`. -/
def tailBranch52915 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35234345292) (Tr.node (17179869184, 31118536994) (Tr.node (17179869184,
    30149601447) (Tr.node (17179869184, 29605361956) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29891271214) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30587568460) (Tr.node (17179869184, 29686614049) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30035549608) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29556826301) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch52916 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch52915 tailBranch49331

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35234239300)`. -/
def tailBranch52929 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35234239300) (Tr.node (17179869184, 31118165998) (Tr.node (17179869184,
    30149309896) (Tr.node (17179869184, 29605321957) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29890237755) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30587383999) (Tr.node (17179869184, 29685862914) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30035539128) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29556762656) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch52930 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch52929 tailBranch49345

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35234133699)`. -/
def tailBranch52943 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35234133699) (Tr.node (17179869184, 31118098433) (Tr.node (17179869184,
    30149115932) (Tr.node (17179869184, 29605268199) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29889099085) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30587032118) (Tr.node (17179869184, 29685178879) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30035537972) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29556684985) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch52944 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch52943 tailBranch49359

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35232217635)`. -/
def tailBranch52957 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35232217635) (Tr.node (17179869184, 31118030954) (Tr.node (17179869184,
    30148999664) (Tr.node (17179869184, 29605198662) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29888066320) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30586847832) (Tr.node (17179869184, 29684558767) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30035527506) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29556621366) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch52958 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch52957 tailBranch49373

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35230308601)`. -/
def tailBranch52971 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35230308601) (Tr.node (17179869184, 31117963561) (Tr.node (17179869184,
    30148883460) (Tr.node (17179869184, 29605129142) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29887033919) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30586663690) (Tr.node (17179869184, 29683938840) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30035517045) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29556557762) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch52972 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch52971 tailBranch49387

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35220889824)`. -/
def tailBranch52985 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35220889824) (Tr.node (17179869184, 31117596070) (Tr.node (17179869184,
    30148767320) (Tr.node (17179869184, 29605041834) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29885896532) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30586593120) (Tr.node (17179869184, 29683379631) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30035487982) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29556506798) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch52986 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch52985 tailBranch49401

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35218977712)`. -/
def tailBranch52999 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35218977712) (Tr.node (17179869184, 31117528619) (Tr.node (17179869184,
    30148573930) (Tr.node (17179869184, 29604934723) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29884649153) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30586582628) (Tr.node (17179869184, 29682877976) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30035458931) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29556467070) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53000 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch52999 tailBranch49415

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35217072541)`. -/
def tailBranch53013 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35217072541) (Tr.node (17179869184, 31117521239) (Tr.node (17179869184,
    30148283817) (Tr.node (17179869184, 29604847455) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29883402215) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30586512233) (Tr.node (17179869184, 29682430720) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30035402028) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29556416132) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53014 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch53013 tailBranch49429

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35215174261)`. -/
def tailBranch53027 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35215174261) (Tr.node (17179869184, 31117513869) (Tr.node (17179869184,
    30147993864) (Tr.node (17179869184, 29604760210) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29882155716) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30586441893) (Tr.node (17179869184, 29681983598) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30035345151) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29556365206) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53028 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch53027 tailBranch49443

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53029 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch51236 tailBranch53028

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35206001234)`. -/
def tailBranch53041 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35206001234) (Tr.node (17179869184, 31117447127) (Tr.node (17179869184,
    30147704071) (Tr.node (17179869184, 29604672987) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29880794398) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30586431373) (Tr.node (17179869184, 29681482426) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30035288297) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29556301690) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53042 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch53041 tailBranch49457

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53043 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch51250 tailBranch53042

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35204100250)`. -/
def tailBranch53055 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35204100250) (Tr.node (17179869184, 31117439850) (Tr.node (17179869184,
    30147510963) (Tr.node (17179869184, 29604603549) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29879548738) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30586361207) (Tr.node (17179869184, 29680981403) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30035194422) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29556238188) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53056 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch53055 tailBranch49471

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53057 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch51264 tailBranch53056

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35202206068)`. -/
def tailBranch53069 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35202206068) (Tr.node (17179869184, 31117373501) (Tr.node (17179869184,
    30147317962) (Tr.node (17179869184, 29604516376) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29878413526) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30586350678) (Tr.node (17179869184, 29680423318) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30035054333) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29556174701) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53070 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch53069 tailBranch49485

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53071 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch51278 tailBranch53070

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35200318638)`. -/
def tailBranch53083 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35200318638) (Tr.node (17179869184, 31117307235) (Tr.node (17179869184,
    30147125066) (Tr.node (17179869184, 29604429226) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29877278714) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30586340158) (Tr.node (17179869184, 29679865399) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30034914304) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29556111228) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53084 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch53083 tailBranch49499

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53085 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch51292 tailBranch53084

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35191380678)`. -/
def tailBranch53097 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35191380678) (Tr.node (17179869184, 31116948674) (Tr.node (17179869184,
    30147009067) (Tr.node (17179869184, 29604359834) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29876249078) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30586329645) (Tr.node (17179869184, 29679247413) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30034718944) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29556060349) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53098 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch53097 tailBranch49513

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53099 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch51306 tailBranch53098

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35170275862)`. -/
def tailBranch53111 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35170275862) (Tr.node (17179869184, 31116066353) (Tr.node (17179869184,
    30146893132) (Tr.node (17179869184, 29604306170) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29875219804) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30586259890) (Tr.node (17179869184, 29678566329) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30034579014) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29555996908) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53112 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch53111 tailBranch49527

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53113 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch51320 tailBranch53112

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35131996631)`. -/
def tailBranch53125 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35131996631) (Tr.node (17179869184, 31115708181) (Tr.node (17179869184,
    30146834534) (Tr.node (17179869184, 29604266211) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29874086265) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30586249368) (Tr.node (17179869184, 29677948693) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30034439143) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29555946050) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53126 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch53125 tailBranch49541

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53127 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch51334 tailBranch53126

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35093851950)`. -/
def tailBranch53139 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35093851950) (Tr.node (17179869184, 31115350458) (Tr.node (17179869184,
    30146775969) (Tr.node (17179869184, 29604226262) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29872953124) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30586238854) (Tr.node (17179869184, 29677331241) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30034299333) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29555895203) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53140 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch53139 tailBranch49555

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53141 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch51348 tailBranch53140

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35033795181)`. -/
def tailBranch53153 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35033795181) (Tr.node (17179869184, 31115283506) (Tr.node (17179869184,
    30146755299) (Tr.node (17179869184, 29604197989) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29871924864) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30586235425) (Tr.node (17179869184, 29676713973) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30034205615) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29555855539) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53154 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch53153 tailBranch49569

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53155 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch51362 tailBranch53154

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34947079704)`. -/
def tailBranch53167 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34947079704) (Tr.node (17179869184, 31114927186) (Tr.node (17179869184,
    30146753215) (Tr.node (17179869184, 29604169723) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29870996324) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30586187279) (Tr.node (17179869184, 29676156946) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30034148773) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29555804718) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53168 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch53167 tailBranch49583

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53169 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch51376 tailBranch53168

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34887356024)`. -/
def tailBranch53181 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34887356024) (Tr.node (17179869184, 31114054355) (Tr.node (17179869184,
    30146732584) (Tr.node (17179869184, 29604141465) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29869968822) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30586042853) (Tr.node (17179869184, 29675657035) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30034055152) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29555753908) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53182 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch53181 tailBranch49597

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53183 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch51390 tailBranch53182

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34827839359)`. -/
def tailBranch53195 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34827839359) (Tr.node (17179869184, 31113182615) (Tr.node (17179869184,
    30146711963) (Tr.node (17179869184, 29604113213) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29868941680) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30585898538) (Tr.node (17179869184, 29675157272) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30033961572) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29555703110) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53196 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch53195 tailBranch49611

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53197 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch51404 tailBranch53196

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34768528279)`. -/
def tailBranch53209 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34768528279) (Tr.node (17179869184, 31112311962) (Tr.node (17179869184,
    30146691354) (Tr.node (17179869184, 29604094606) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29867810715) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30585850394) (Tr.node (17179869184, 29674711473) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30033904775) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29555663476) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53210 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch53209 tailBranch49625

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53211 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch51418 tailBranch53210

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34683304980)`. -/
def tailBranch53223 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34683304980) (Tr.node (17179869184, 31110703336) (Tr.node (17179869184,
    30146633137) (Tr.node (17179869184, 29604066372) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29866680147) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30585802288) (Tr.node (17179869184, 29674265806) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30033875606) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29555633616) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53224 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch53223 tailBranch49639

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53225 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch51432 tailBranch53224

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34624319530)`. -/
def tailBranch53237 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34624319530) (Tr.node (17179869184, 31108134659) (Tr.node (17179869184,
    30146574951) (Tr.node (17179869184, 29604038146) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29865440912) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30585798773) (Tr.node (17179869184, 29673870962) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30033864932) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29555612147) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53238 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch53237 tailBranch49653

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53239 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch51446 tailBranch53238

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34565535739)`. -/
def tailBranch53251 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34565535739) (Tr.node (17179869184, 31105569175) (Tr.node (17179869184,
    30146516797) (Tr.node (17179869184, 29604009926) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29864202112) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30585795261) (Tr.node (17179869184, 29673476236) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30033854263) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29555590683) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53252 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch53251 tailBranch49667

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53253 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch51460 tailBranch53252

end TernaryGoldbach.MinorArcs.G2TailNum
