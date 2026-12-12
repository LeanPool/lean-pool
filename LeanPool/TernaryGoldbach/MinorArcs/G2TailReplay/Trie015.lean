/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Trie014
public import LeanPool.TernaryGoldbach.MinorArcs.T2Kernel

/-! # Shared branches of the rounded tail weights -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.G2TailNum

open TernaryGoldbach.MinorArcs.T2K (Tr)

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch72753 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31599589773) (Tr.node (17179869184, 30227603508) (Tr.node
    (17179869184, 29608075214) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504941913) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29965321999) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551211517) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30613664552) (Tr.node (17179869184, 29760970269) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524453472) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30086292641) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29566092241) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40783983280)`. -/
def tailBranch72754 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40783983280) tailBranch69169 tailBranch72753

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch72767 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31587677259) (Tr.node (17179869184, 30226637012) (Tr.node
    (17179869184, 29608001282) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504906809) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29965264534) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551190690) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30613265493) (Tr.node (17179869184, 29760709703) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524439570) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30085737036) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29565937378) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40715974792)`. -/
def tailBranch72768 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40715974792) tailBranch69183 tailBranch72767

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch72781 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31572501634) (Tr.node (17179869184, 30225875367) (Tr.node
    (17179869184, 29607927369) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504877911) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29965178264) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551176033) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30612866774) (Tr.node (17179869184, 29760404921) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524429974) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30085065952) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29565803483) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40699045548)`. -/
def tailBranch72782 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40699045548) tailBranch69197 tailBranch72781

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch72795 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31557348848) (Tr.node (17179869184, 30225114173) (Tr.node
    (17179869184, 29607853476) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504849017) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29965092025) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551161379) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30612468394) (Tr.node (17179869184, 29760100234) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524420380) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30084395172) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29565669620) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40682227316)`. -/
def tailBranch72796 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40682227316) tailBranch69211 tailBranch72795

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch72809 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31538561302) (Tr.node (17179869184, 30224533056) (Tr.node
    (17179869184, 29607796641) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504825721) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29964971203) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551146729) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30612273025) (Tr.node (17179869184, 29759795641) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524414293) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30083598254) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29565555183) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40665518650)`. -/
def tailBranch72810 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40665518650) tailBranch69225 tailBranch72809

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch72823 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31519801944) (Tr.node (17179869184, 30223952283) (Tr.node
    (17179869184, 29607754621) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504807421) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29964810011) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551125923) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30611875523) (Tr.node (17179869184, 29759443460) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524408208) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30082928029) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29565440773) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40665510789)`. -/
def tailBranch72824 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40665510789) tailBranch69239 tailBranch72823

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch72837 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31504706915) (Tr.node (17179869184, 30223526973) (Tr.node
    (17179869184, 29607697820) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504789123) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29964602678) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551097888) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30611478358) (Tr.node (17179869184, 29759040269) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524402124) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30082373435) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29565307014) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40649224561)`. -/
def tailBranch72838 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40649224561) tailBranch69253 tailBranch72837

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch72851 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31489634466) (Tr.node (17179869184, 30223101914) (Tr.node
    (17179869184, 29607641035) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504770828) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29964395422) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551069859) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30611081529) (Tr.node (17179869184, 29758637204) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524396041) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30081819093) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29565173286) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40633042400)`. -/
def tailBranch72852 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40633042400) tailBranch69267 tailBranch72851

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch72865 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31477809958) (Tr.node (17179869184, 30222522367) (Tr.node
    (17179869184, 29607567265) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504747552) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29964136303) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29551033533) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30610413030) (Tr.node (17179869184, 29758285319) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524386459) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30081265003) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29565018719) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40633023417)`. -/
def tailBranch72866 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40633023417) tailBranch69281 tailBranch72865

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch72879 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31462787564) (Tr.node (17179869184, 30221943162) (Tr.node
    (17179869184, 29607510505) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504718696) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29963877280) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29550987839) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30609403053) (Tr.node (17179869184, 29757882519) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524372588) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30080596156) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29564841814) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40617240155)`. -/
def tailBranch72880 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40617240155) tailBranch69295 tailBranch72879

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch72893 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31450993776) (Tr.node (17179869184, 30221186012) (Tr.node
    (17179869184, 29607468523) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504695426) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29963560698) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29550951526) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30608393929) (Tr.node (17179869184, 29757479844) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524363009) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30080042518) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29564641077) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40557026794)`. -/
def tailBranch72894 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40557026794) tailBranch69309 tailBranch72893

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch72907 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31439217526) (Tr.node (17179869184, 30220429309) (Tr.node
    (17179869184, 29607426552) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504672161) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29963244232) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29550915221) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30607385658) (Tr.node (17179869184, 29757077294) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524353432) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30079489130) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29564440387) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40497188596)`. -/
def tailBranch72908 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40497188596) tailBranch69323 tailBranch72907

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch72921 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31424272116) (Tr.node (17179869184, 30219471356) (Tr.node
    (17179869184, 29607369846) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504643322) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29962985454) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29550869560) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30605967904) (Tr.node (17179869184, 29756620493) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524347351) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30078935993) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29564239744) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40366305594)`. -/
def tailBranch72922 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40366305594) tailBranch69337 tailBranch72921

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch72935 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31412526345) (Tr.node (17179869184, 30218288731) (Tr.node
    (17179869184, 29607327894) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504608315) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29962778528) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29550823908) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30604961016) (Tr.node (17179869184, 29756163833) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524343976) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30078268520) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29564062989) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40236228031)`. -/
def tailBranch72936 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40236228031) tailBranch69351 tailBranch72935

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch72949 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31400797962) (Tr.node (17179869184, 30216858093) (Tr.node
    (17179869184, 29607298470) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504579485) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29962617631) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29550767839) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30603546024) (Tr.node (17179869184, 29755649568) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524340602) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30077715834) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29563862446) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40176788700)`. -/
def tailBranch72950 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40176788700) tailBranch69365 tailBranch72949

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch72963 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31389086916) (Tr.node (17179869184, 30215428296) (Tr.node
    (17179869184, 29607269053) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504550660) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29962456794) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29550711782) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30602132222) (Tr.node (17179869184, 29755135461) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524337228) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30077163397) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29563661950) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40117710704)`. -/
def tailBranch72964 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40117710704) tailBranch69379 tailBranch72963

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch72977 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31374244597) (Tr.node (17179869184, 30213999339) (Tr.node
    (17179869184, 29607249939) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504527410) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29962296015) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29550666155) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30601127245) (Tr.node (17179869184, 29754679190) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524335767) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30076714744) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29563436189) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40101156232)`. -/
def tailBranch72978 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40101156232) tailBranch69393 tailBranch72977

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch72991 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31355911345) (Tr.node (17179869184, 30212299763) (Tr.node
    (17179869184, 29607230830) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504509135) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29962089447) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29550610123) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30600460980) (Tr.node (17179869184, 29754165420) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524335430) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30076266294) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29563235781) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40043117265)`. -/
def tailBranch72992 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40043117265) tailBranch69407 tailBranch72991

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch73005 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31341107820) (Tr.node (17179869184, 30210872332) (Tr.node
    (17179869184, 29607211726) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504485894) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29961882954) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29550554103) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30600063667) (Tr.node (17179869184, 29753590777) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524333970) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30075714704) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29563035421) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40026588004)`. -/
def tailBranch73006 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40026588004) tailBranch69421 tailBranch73005

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch73019 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31326326049) (Tr.node (17179869184, 30209445738) (Tr.node
    (17179869184, 29607192627) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504462657) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29961676537) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29550498095) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30599666687) (Tr.node (17179869184, 29753016311) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524332510) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30075163362) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29562835107) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40010156840)`. -/
def tailBranch73020 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40010156840) tailBranch69435 tailBranch73019

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch73033 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31314679295) (Tr.node (17179869184, 30207749483) (Tr.node
    (17179869184, 29607173533) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504444389) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29961418717) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29550430628) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30599002604) (Tr.node (17179869184, 29752377647) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524332173) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30074498428) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29562658605) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39993822616)`. -/
def tailBranch73034 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39993822616) tailBranch69449 tailBranch73033

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch73047 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31299945668) (Tr.node (17179869184, 30206324410) (Tr.node
    (17179869184, 29607162509) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504430493) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29961103830) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29550350644) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30598003698) (Tr.node (17179869184, 29751671427) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524331835) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30073709385) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29562482144) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39993471332)`. -/
def tailBranch73048 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39993471332) tailBranch69463 tailBranch73047

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch73061 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31281773356) (Tr.node (17179869184, 30205146637) (Tr.node
    (17179869184, 29607157350) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504412233) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29960726222) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29550270677) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30597340474) (Tr.node (17179869184, 29751033137) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524331833) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30072785746) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29562327967) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39993122096)`. -/
def tailBranch73062 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39993122096) tailBranch69477 tailBranch73061

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch73075 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31263627592) (Tr.node (17179869184, 30203969553) (Tr.node
    (17179869184, 29607152193) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504393976) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29960348752) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29550190726) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30596677804) (Tr.node (17179869184, 29750395043) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524331831) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30071862524) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29562173827) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39992774885)`. -/
def tailBranch73076 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39992774885) tailBranch69491 tailBranch73075

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch73089 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31248948902) (Tr.node (17179869184, 30202547282) (Tr.node
    (17179869184, 29607147037) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504375722) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29960034166) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29550097211) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30596015688) (Tr.node (17179869184, 29749821366) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524331494) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30071074430) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29562040448) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39985154378)`. -/
def tailBranch73090 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39985154378) tailBranch69505 tailBranch73089

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch73103 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31234291593) (Tr.node (17179869184, 30201125843) (Tr.node
    (17179869184, 29607145540) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504352514) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29959776699) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29550017291) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30595619531) (Tr.node (17179869184, 29749308642) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524330038) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30070410670) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29561926322) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39948286605)`. -/
def tailBranch73104 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39948286605) tailBranch69519 tailBranch73103

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch73117 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31222716910) (Tr.node (17179869184, 30199950549) (Tr.node
    (17179869184, 29607140388) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504334266) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29959570597) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29549949894) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30595421131) (Tr.node (17179869184, 29748735338) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524329701) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30069747209) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29561793011) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39911628905)`. -/
def tailBranch73118 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39911628905) tailBranch69533 tailBranch73117

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch73131 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31211159038) (Tr.node (17179869184, 30198775942) (Tr.node
    (17179869184, 29607135237) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504316021) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29959364571) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29549882512) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30595222896) (Tr.node (17179869184, 29748162210) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524329364) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30069084046) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29561659731) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39875178899)`. -/
def tailBranch73132 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39875178899) tailBranch69547 tailBranch73131

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch73145 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31202305316) (Tr.node (17179869184, 30197823596) (Tr.node
    (17179869184, 29607124247) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504292827) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29959107425) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29549802647) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30594828113) (Tr.node (17179869184, 29747589258) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524329362) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30068421181) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29561505796) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39867422529)`. -/
def tailBranch73146 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39867422529) tailBranch69561 tailBranch73145

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch73159 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31195789645) (Tr.node (17179869184, 30197070004) (Tr.node
    (17179869184, 29607113260) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504264094) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29958850373) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29549709247) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30594630072) (Tr.node (17179869184, 29747016483) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524328912) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30067635089) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29561372574) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39867236843)`. -/
def tailBranch73160 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39867236843) tailBranch69575 tailBranch73159

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch73173 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31186965145) (Tr.node (17179869184, 30196316851) (Tr.node
    (17179869184, 29607108110) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504240907) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29958536629) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29549629413) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30594561417) (Tr.node (17179869184, 29746504475) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524328910) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30066715394) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29561239383) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39859665570)`. -/
def tailBranch73174 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39859665570) tailBranch69589 tailBranch73173

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch73187 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31178153388) (Tr.node (17179869184, 30195564136) (Tr.node
    (17179869184, 29607102963) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504217724) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29958222999) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29549549596) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30594492818) (Tr.node (17179869184, 29745992625) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524328908) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30065796113) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29561106223) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39852136244)`. -/
def tailBranch73188 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39852136244) tailBranch69603 tailBranch73187

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch73201 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31169354337) (Tr.node (17179869184, 30194986355) (Tr.node
    (17179869184, 29607091988) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504199491) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29957847127) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29549482272) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30594486506) (Tr.node (17179869184, 29745538067) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524328906) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30064733015) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29560952447) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39817736109)`. -/
def tailBranch73202 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39817736109) tailBranch69617 tailBranch73201

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch73215 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31162866971) (Tr.node (17179869184, 30194560242) (Tr.node
    (17179869184, 29607073010) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504181260) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29957403432) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29549426372) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30594480199) (Tr.node (17179869184, 29745026549) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524328456) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30063814495) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29560819344) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39737595750)`. -/
def tailBranch73216 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39737595750) tailBranch69631 tailBranch73215

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch73229 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31158334557) (Tr.node (17179869184, 30194134377) (Tr.node
    (17179869184, 29607043860) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504158091) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29957027810) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29549359078) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30594469689) (Tr.node (17179869184, 29744454749) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524326779) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30062752417) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29560705415) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39703372985)`. -/
def tailBranch73230 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39703372985) tailBranch69645 tailBranch73229

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch73243 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31153808650) (Tr.node (17179869184, 30193708760) (Tr.node
    (17179869184, 29607014717) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504134926) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29956652325) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29549291798) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30594459188) (Tr.node (17179869184, 29743883125) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524325102) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30061690815) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29560591512) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39669335710)`. -/
def tailBranch73244 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39669335710) tailBranch69659 tailBranch73243

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch73257 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31150879658) (Tr.node (17179869184, 30193132604) (Tr.node
    (17179869184, 29606973239) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504116704) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29956276976) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29549235930) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30594452944) (Tr.node (17179869184, 29743372042) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524324653) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30060773405) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29560495276) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39661549026)`. -/
def tailBranch73258 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39661549026) tailBranch69673 tailBranch73257

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch73271 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31149198404) (Tr.node (17179869184, 30192707400) (Tr.node
    (17179869184, 29606944109) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504093548) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29955963902) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29549168680) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30594446705) (Tr.node (17179869184, 29742861116) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524322977) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30059712819) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29560415212) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39628064923)`. -/
def tailBranch73272 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39628064923) tailBranch69687 tailBranch73271

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch73285 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31148418680) (Tr.node (17179869184, 30192132006) (Tr.node
    (17179869184, 29606914986) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504070396) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29955707418) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29549112832) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30594436291) (Tr.node (17179869184, 29742407276) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524319296) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30058796168) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29560319025) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39620272119)`. -/
def tailBranch73286 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39620272119) tailBranch69701 tailBranch73285

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch73299 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31147640070) (Tr.node (17179869184, 30191556947) (Tr.node
    (17179869184, 29606885871) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504047247) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29955451027) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29549056996) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30594425886) (Tr.node (17179869184, 29741953575) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524315616) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30057879927) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29560222861) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39612520656)`. -/
def tailBranch73300 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39612520656) tailBranch69715 tailBranch73299

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch73313 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31145969047) (Tr.node (17179869184, 30190982220) (Tr.node
    (17179869184, 29606856764) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504029035) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29955138337) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29549001172) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30594419709) (Tr.node (17179869184, 29741443155) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524309156) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30057096897) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29560142845) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39604810097)`. -/
def tailBranch73314 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39604810097) tailBranch69729 tailBranch73313

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch73327 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31144300402) (Tr.node (17179869184, 30190557760) (Tr.node
    (17179869184, 29606837808) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504015165) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29954825762) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29548933986) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30594409351) (Tr.node (17179869184, 29740989716) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524302696) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30056436515) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29560077489) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39572561351)`. -/
def tailBranch73328 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39572561351) tailBranch69743 tailBranch73327

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch73341 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31143523055) (Tr.node (17179869184, 30190260704) (Tr.node
    (17179869184, 29606818857) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29504001298) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29954451396) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29548878182) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30594399001) (Tr.node (17179869184, 29740479627) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524299018) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30055888244) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29560025305) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39499450992)`. -/
def tailBranch73342 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39499450992) tailBranch69757 tailBranch73341

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch73355 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31142746812) (Tr.node (17179869184, 30189963820) (Tr.node
    (17179869184, 29606799911) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503987434) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29954077167) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29548822390) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30594388660) (Tr.node (17179869184, 29739969694) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524295340) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30055340218) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29559973132) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39426720428)`. -/
def tailBranch73356 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39426720428) tailBranch69771 tailBranch73355

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch73369 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31141088249) (Tr.node (17179869184, 30189540256) (Tr.node
    (17179869184, 29606788936) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503973571) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29953635680) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29548776917) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30594382574) (Tr.node (17179869184, 29739399853) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524293664) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30054792436) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29559907829) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39297944429)`. -/
def tailBranch73370 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39297944429) tailBranch69785 tailBranch73369

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch73383 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31140313188) (Tr.node (17179869184, 30188967748) (Tr.node
    (17179869184, 29606783767) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503963457) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29953194354) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29548731453) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30594372280) (Tr.node (17179869184, 29738890215) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524293212) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30054346082) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29559827928) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39225713605)`. -/
def tailBranch73384 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39225713605) tailBranch69799 tailBranch73383

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch73397 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31140088464) (Tr.node (17179869184, 30188544593) (Tr.node
    (17179869184, 29606772800) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503956499) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29952680323) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29548675701) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30594293519) (Tr.node (17179869184, 29738380732) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524293210) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30053990704) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29559762651) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39098580488)`. -/
def tailBranch73398 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39098580488) tailBranch69813 tailBranch73397

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch73411 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31139864057) (Tr.node (17179869184, 30188121683) (Tr.node
    (17179869184, 29606761835) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503949543) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29952166479) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29548619960) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30594214823) (Tr.node (17179869184, 29737871406) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524293207) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30053635483) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29559697390) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 38972094362)`. -/
def tailBranch73412 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 38972094362) tailBranch69827 tailBranch73411

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch73425 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31139094279) (Tr.node (17179869184, 30187550351) (Tr.node
    (17179869184, 29606756668) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503945153) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29951725582) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29548564230) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30594204495) (Tr.node (17179869184, 29737302319) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524292879) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30053189811) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29559632144) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 38776825810)`. -/
def tailBranch73426 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 38776825810) tailBranch69841 tailBranch73425

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch73439 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31137456171) (Tr.node (17179869184, 30186979347) (Tr.node
    (17179869184, 29606745712) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503938199) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29951212138) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29548508513) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30594198569) (Tr.node (17179869184, 29736670197) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524291451) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30052643532) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29559552328) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 38582540984)`. -/
def tailBranch73440 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 38582540984) tailBranch69855 tailBranch73439

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch73453 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31135820364) (Tr.node (17179869184, 30186557010) (Tr.node
    (17179869184, 29606726820) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503931247) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29950771535) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29548463088) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30594133397) (Tr.node (17179869184, 29736101439) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524290022) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30052198213) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29559487109) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 38306383649)`. -/
def tailBranch73454 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 38306383649) tailBranch69869 tailBranch73453

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch73467 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31134186854) (Tr.node (17179869184, 30186134916) (Tr.node
    (17179869184, 29606707933) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503924296) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29950331092) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29548417672) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30594068277) (Tr.node (17179869184, 29735532855) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524288594) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30051753093) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29559421905) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 38031603663)`. -/
def tailBranch73468 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 38031603663) tailBranch69883 tailBranch73467

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch73481 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31133418427) (Tr.node (17179869184, 30185713065) (Tr.node
    (17179869184, 29606696981) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503914198) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29949957825) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29548381492) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30594003211) (Tr.node (17179869184, 29734901353) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524285295) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30051207637) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29559342153) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37839467127)`. -/
def tailBranch73482 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37839467127) tailBranch69897 tailBranch73481

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch73495 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31133191629) (Tr.node (17179869184, 30185143650) (Tr.node
    (17179869184, 29606678106) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503900367) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29949646138) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29548336098) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30593997237) (Tr.node (17179869184, 29734203672) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524283868) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30050662423) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29559246395) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37714633271)`. -/
def tailBranch73496 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37714633271) tailBranch69911 tailBranch73495

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch73509 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31132426328) (Tr.node (17179869184, 30184722205) (Tr.node
    (17179869184, 29606667159) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503890271) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29949334564) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29548280449) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30593987194) (Tr.node (17179869184, 29733506204) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524283539) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30050217811) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29559166676) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37642198939)`. -/
def tailBranch73510 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37642198939) tailBranch69925 tailBranch73509

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch73523 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31131662095) (Tr.node (17179869184, 30184301002) (Tr.node
    (17179869184, 29606656214) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503880177) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29949023102) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29548224812) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30593977158) (Tr.node (17179869184, 29732808948) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524283210) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30049773396) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29559086976) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37570118810)`. -/
def tailBranch73524 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37570118810) tailBranch69939 tailBranch73523

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch73537 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31131435188) (Tr.node (17179869184, 30183732751) (Tr.node
    (17179869184, 29606645272) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503866355) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29948650445) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29548179442) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30593971244) (Tr.node (17179869184, 29732042347) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524282881) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30049229002) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558991293) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37535624757)`. -/
def tailBranch73538 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37535624757) tailBranch69953 tailBranch73537

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch73551 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31131428852) (Tr.node (17179869184, 30182995681) (Tr.node
    (17179869184, 29606626425) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503848222) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29948211158) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29548143289) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30593961253) (Tr.node (17179869184, 29731345497) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524281455) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30048684848) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558895632) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37524855622)`. -/
def tailBranch73552 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37524855622) tailBranch69967 tailBranch73551

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch73565 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31131203099) (Tr.node (17179869184, 30182068099) (Tr.node
    (17179869184, 29606615487) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503834404) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29947699819) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29548107143) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30593955371) (Tr.node (17179869184, 29730579385) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524278163) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30048240941) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558815980) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37514138387)`. -/
def tailBranch73566 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37514138387) tailBranch69981 tailBranch73565

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch73579 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130977659) (Tr.node (17179869184, 30181141049) (Tr.node
    (17179869184, 29606604552) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503820588) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29947188664) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29548071005) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30593949493) (Tr.node (17179869184, 29729813506) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524274872) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30047797230) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558736347) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37503472554)`. -/
def tailBranch73580 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37503472554) tailBranch69995 tailBranch73579

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch73593 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130971174) (Tr.node (17179869184, 30180405040) (Tr.node
    (17179869184, 29606585724) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503806775) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29946600102) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29548043029) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30593943620) (Tr.node (17179869184, 29728975175) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524271581) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30047253893) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558671244) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37502930838)`. -/
def tailBranch73594 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37502930838) tailBranch70009 tailBranch73593

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch73607 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130964698) (Tr.node (17179869184, 30179669453) (Tr.node
    (17179869184, 29606556877) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503796688) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29945928740) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29548006907) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30593933748) (Tr.node (17179869184, 29728209741) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524265657) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30046600950) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558619203) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37499798650)`. -/
def tailBranch73608 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37499798650) tailBranch70023 tailBranch73607

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch73621 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130867420) (Tr.node (17179869184, 30178744224) (Tr.node
    (17179869184, 29606538057) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503789742) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29945340574) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29547961606) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30593927906) (Tr.node (17179869184, 29727444541) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524256333) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30045948297) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558578759) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37499279262)`. -/
def tailBranch73622 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37499279262) tailBranch70037 tailBranch73621

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch73635 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130770276) (Tr.node (17179869184, 30177819525) (Tr.node
    (17179869184, 29606519242) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503782796) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29944752620) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29547916313) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30593922069) (Tr.node (17179869184, 29726679574) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524247011) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30045295932) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558538325) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37498762318)`. -/
def tailBranch73636 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37498762318) tailBranch70051 tailBranch73635

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch73649 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130673266) (Tr.node (17179869184, 30176683962) (Tr.node
    (17179869184, 29606490424) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503778406) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29944242252) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29547860811) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30593858719) (Tr.node (17179869184, 29725914839) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524241089) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30044753417) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558508018) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37495755268)`. -/
def tailBranch73650 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37495755268) tailBranch70065 tailBranch73649

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch73663 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130576390) (Tr.node (17179869184, 30175549048) (Tr.node
    (17179869184, 29606461614) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503775987) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29943654750) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29547794068) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30593852870) (Tr.node (17179869184, 29725219520) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524231771) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30044101680) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558467604) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37478414075)`. -/
def tailBranch73664 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37478414075) tailBranch70079 tailBranch73663

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch73677 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130570299) (Tr.node (17179869184, 30174625704) (Tr.node
    (17179869184, 29606442809) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503771599) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29943067461) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29547738587) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30593789692) (Tr.node (17179869184, 29724455272) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524225851) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30043330820) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558427200) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37435224331)`. -/
def tailBranch73678 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37435224331) tailBranch70093 tailBranch73677

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch73691 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130564217) (Tr.node (17179869184, 30173702887) (Tr.node
    (17179869184, 29606424009) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503767212) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29942480383) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29547683117) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30593726566) (Tr.node (17179869184, 29723691257) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524219933) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30042560300) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558386805) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37392234079)`. -/
def tailBranch73692 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37392234079) tailBranch70107 tailBranch73691

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch73705 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130558143) (Tr.node (17179869184, 30172570167) (Tr.node
    (17179869184, 29606395227) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503764793) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29941810928) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29547627659) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30593720688) (Tr.node (17179869184, 29722996531) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524214015) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30041909325) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558356520) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37312568161)`. -/
def tailBranch73706 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37312568161) tailBranch70121 tailBranch73705

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch73719 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130342318) (Tr.node (17179869184, 30171648288) (Tr.node
    (17179869184, 29606376434) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503762375) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29941053755) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29547582411) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30593714815) (Tr.node (17179869184, 29722233001) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524210725) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30041367731) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558316146) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37185493764)`. -/
def tailBranch73720 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37185493764) tailBranch70135 tailBranch73719

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch73733 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130336178) (Tr.node (17179869184, 30170726934) (Tr.node
    (17179869184, 29606347671) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503761343) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29940384751) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29547526978) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30593705318) (Tr.node (17179869184, 29721397465) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524204810) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30040925381) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558285873) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37000576351)`. -/
def tailBranch73734 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37000576351) tailBranch70149 tailBranch73733

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch73747 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130330046) (Tr.node (17179869184, 30169806104) (Tr.node
    (17179869184, 29606318915) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503760312) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29939715988) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29547471556) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30593695829) (Tr.node (17179869184, 29720562182) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524198896) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30040483227) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558255606) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 36816497568)`. -/
def tailBranch73748 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 36816497568) tailBranch70163 tailBranch73747

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch73761 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130116079) (Tr.node (17179869184, 30169073802) (Tr.node
    (17179869184, 29606300133) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503757895) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29939047465) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29547404927) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30593690012) (Tr.node (17179869184, 29719651741) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524192983) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30040130131) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558233981) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 36565069206)`. -/
def tailBranch73762 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 36565069206) tailBranch70177 tailBranch73761

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch73775 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130109882) (Tr.node (17179869184, 30168154133) (Tr.node
    (17179869184, 29606271395) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503753515) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29938291479) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29547349526) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30593627679) (Tr.node (17179869184, 29718741577) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524183685) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30039856023) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558203730) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 36382363349)`. -/
def tailBranch73776 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 36382363349) tailBranch70191 tailBranch73775

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch73789 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130103693) (Tr.node (17179869184, 30167026027) (Tr.node
    (17179869184, 29606242665) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503746592) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29937535764) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29547304315) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30593621851) (Tr.node (17179869184, 29717753113) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524177774) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30039503274) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558182113) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 36256965421)`. -/
def tailBranch73790 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 36256965421) tailBranch70205 tailBranch73789

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch73803 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130097512) (Tr.node (17179869184, 30165898562) (Tr.node
    (17179869184, 29606213942) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503739670) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29936780320) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29547259113) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30593616027) (Tr.node (17179869184, 29716764950) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524171863) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30039150681) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558160500) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 36132126061)`. -/
def tailBranch73804 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 36132126061) tailBranch70219 tailBranch73803

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch73817 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130005929) (Tr.node (17179869184, 30164980234) (Tr.node
    (17179869184, 29606195172) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503735291) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29936112666) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29547213920) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30593553982) (Tr.node (17179869184, 29715855567) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524162572) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30038876870) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558146068) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 36007840313)`. -/
def tailBranch73818 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 36007840313) tailBranch70233 tailBranch73817

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch73831 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31129914470) (Tr.node (17179869184, 30164249407) (Tr.node
    (17179869184, 29606184242) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503732875) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29935357797) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29547158572) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30593491986) (Tr.node (17179869184, 29715021647) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524153282) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30038671836) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558137368) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35829168689)`. -/
def tailBranch73832 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35829168689) tailBranch70247 tailBranch73831

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch73845 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31129908475) (Tr.node (17179869184, 30163684518) (Tr.node
    (17179869184, 29606179043) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503730460) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29934690591) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29547092044) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30593430040) (Tr.node (17179869184, 29714259880) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524147374) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30038466893) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558122943) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35705756599)`. -/
def tailBranch73846 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35705756599) tailBranch70261 tailBranch73845

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch73859 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31129902488) (Tr.node (17179869184, 30163119949) (Tr.node
    (17179869184, 29606173845) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503728044) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29934023625) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29547025530) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30593368144) (Tr.node (17179869184, 29713498344) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524141467) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30038262040) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558108522) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35582884607)`. -/
def tailBranch73860 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35582884607) tailBranch70275 tailBranch73859

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch73873 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31129695072) (Tr.node (17179869184, 30162699669) (Tr.node
    (17179869184, 29606162927) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503727012) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29933269632) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29546946819) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30593362259) (Tr.node (17179869184, 29712805614) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524132184) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30038057277) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558094104) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35504360313)`. -/
def tailBranch73874 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35504360313) tailBranch70289 tailBranch73873

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch73887 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31129002071) (Tr.node (17179869184, 30162402297) (Tr.node
    (17179869184, 29606157731) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503726783) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29932515910) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29546880331) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30593353216) (Tr.node (17179869184, 29712178394) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524122903) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30037911166) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558085409) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35460041032)`. -/
def tailBranch73888 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35460041032) tailBranch70303 tailBranch73887

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch73901 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31127541622) (Tr.node (17179869184, 30161982568) (Tr.node
    (17179869184, 29606146821) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503726779) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29931669961) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29546801655) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30593282128) (Tr.node (17179869184, 29711551365) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524116998) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30037706610) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558071000) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35440040791)`. -/
def tailBranch73902 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35440040791) tailBranch70317 tailBranch73901

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch73915 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31126083136) (Tr.node (17179869184, 30161563077) (Tr.node
    (17179869184, 29606135914) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503726776) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29930824316) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29546722995) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30593211097) (Tr.node (17179869184, 29710924525) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524111095) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30037502144) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558056593) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35420126572)`. -/
def tailBranch73916 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35420126572) tailBranch70331 tailBranch73915

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch73929 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31125391244) (Tr.node (17179869184, 30161266082) (Tr.node
    (17179869184, 29606130719) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503726547) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29929978973) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29546631136) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30593019629) (Tr.node (17179869184, 29710232694) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524101820) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30037356179) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558042190) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35414789905)`. -/
def tailBranch73930 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35414789905) tailBranch70345 tailBranch73929

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch73943 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31125182461) (Tr.node (17179869184, 30161070384) (Tr.node
    (17179869184, 29606119819) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503726544) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29929036295) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29546539295) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30592948638) (Tr.node (17179869184, 29709472709) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524088417) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30037258840) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558020648) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35409475997)`. -/
def tailBranch73944 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35409475997) tailBranch70359 tailBranch73943

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch73957 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31124973956) (Tr.node (17179869184, 30160773788) (Tr.node
    (17179869184, 29606101128) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503726189) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29927991057) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29546433243) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30592939502) (Tr.node (17179869184, 29708781276) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524075016) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30037113025) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558006250) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35389976171)`. -/
def tailBranch73958 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35389976171) tailBranch70373 tailBranch73957

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch73971 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31124765731) (Tr.node (17179869184, 30160477359) (Tr.node
    (17179869184, 29606082443) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503725834) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29926946192) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29546327212) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30592930373) (Tr.node (17179869184, 29708090053) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524061618) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30036967274) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557991855) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35370558798)`. -/
def tailBranch73972 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35370558798) tailBranch70387 tailBranch73971

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch73985 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31124758684) (Tr.node (17179869184, 30160181097) (Tr.node
    (17179869184, 29606053889) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503724553) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29925793627) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29546205961) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30592859695) (Tr.node (17179869184, 29707330799) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524043340) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30036763394) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557983166) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35328489401)`. -/
def tailBranch73986 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35328489401) tailBranch70401 tailBranch73985

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch73999 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31124751646) (Tr.node (17179869184, 30159985687) (Tr.node
    (17179869184, 29606025344) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503721770) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29924749471) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29546068475) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30592669693) (Tr.node (17179869184, 29706639973) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524019428) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30036559603) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557968780) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35309157917)`. -/
def tailBranch74000 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35309157917) tailBranch70415 tailBranch73999

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74013 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31124545152) (Tr.node (17179869184, 30159790387) (Tr.node
    (17179869184, 29605984859) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503716910) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29923705688) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29545913743) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30592302869) (Tr.node (17179869184, 29706014305) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29523989129) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30036413996) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557954397) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35303752979)`. -/
def tailBranch74014 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35303752979) tailBranch70429 tailBranch74013

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74027 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31124338933) (Tr.node (17179869184, 30159595197) (Tr.node
    (17179869184, 29605944385) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503712051) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29922662278) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29545759043) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30591936334) (Tr.node (17179869184, 29705388825) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29523958835) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30036268454) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557940017) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35298370515)`. -/
def tailBranch74028 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35298370515) tailBranch70443 tailBranch74027

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44125254987)`. -/
def tailBranch74029 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44125254987) tailBranch74028 tailBranch72236

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74041 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31124331758) (Tr.node (17179869184, 30159299789) (Tr.node
    (17179869184, 29605903922) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503709269) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29921511478) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29545586093) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30591746549) (Tr.node (17179869184, 29704825204) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29523921404) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30036171260) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557918522) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35298293179)`. -/
def tailBranch74042 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35298293179) tailBranch70457 tailBranch74041

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 43783261201)`. -/
def tailBranch74043 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 43783261201) tailBranch74042 tailBranch72250

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74055 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31124126528) (Tr.node (17179869184, 30158883621) (Tr.node
    (17179869184, 29605875398) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503707987) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29920248110) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29545413179) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30591675722) (Tr.node (17179869184, 29704200121) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29523891120) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30036112659) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557897032) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35298216161)`. -/
def tailBranch74056 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35298216161) tailBranch70471 tailBranch74055

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 43174824277)`. -/
def tailBranch74057 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 43174824277) tailBranch74056 tailBranch72264

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74069 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31124119289) (Tr.node (17179869184, 30158588483) (Tr.node
    (17179869184, 29605856725) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503706706) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29918867011) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29545240300) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30591486353) (Tr.node (17179869184, 29703510437) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29523853704) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30036015569) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557867009) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35298139460)`. -/
def tailBranch74070 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35298139460) tailBranch70485 tailBranch74069

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 42836764224)`. -/
def tailBranch74071 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 42836764224) tailBranch74070 tailBranch72278

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74083 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31124112060) (Tr.node (17179869184, 30158293511) (Tr.node
    (17179869184, 29605838058) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503705425) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29917486403) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29545067457) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30591297133) (Tr.node (17179869184, 29702820961) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29523816295) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30035918522) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557836994) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35298063073)`. -/
def tailBranch74084 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35298063073) tailBranch70499 tailBranch74083

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 42501606009)`. -/
def tailBranch74085 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 42501606009) tailBranch74084 tailBranch72292

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74097 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31123908520) (Tr.node (17179869184, 30158098617) (Tr.node
    (17179869184, 29605827156) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503704144) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29916224305) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29544875379) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30591108062) (Tr.node (17179869184, 29702063790) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29523786026) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30035859967) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557815515) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35297986997)`. -/
def tailBranch74098 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35297986997) tailBranch70513 tailBranch74097

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 42169300240)`. -/
def tailBranch74099 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 42169300240) tailBranch74098 tailBranch72306

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74111 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31123901227) (Tr.node (17179869184, 30157903832) (Tr.node
    (17179869184, 29605808501) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503703788) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29914844725) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29544702603) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30591037246) (Tr.node (17179869184, 29701235799) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29523748632) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30035830212) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557785515) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35295096646)`. -/
def tailBranch74112 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35295096646) tailBranch70527 tailBranch74111

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 42020150900)`. -/
def tailBranch74113 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 42020150900) tailBranch74112 tailBranch72320

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74125 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31123698656) (Tr.node (17179869184, 30157609479) (Tr.node
    (17179869184, 29605797603) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503702508) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29913583484) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29544510609) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30590848587) (Tr.node (17179869184, 29700479064) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29523703366) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30035800470) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557764044) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35295025506)`. -/
def tailBranch74126 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35295025506) tailBranch70541 tailBranch74125

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41980504147)`. -/
def tailBranch74127 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41980504147) tailBranch74126 tailBranch72334

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74139 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31123496351) (Tr.node (17179869184, 30157315292) (Tr.node
    (17179869184, 29605786708) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503701228) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29912322692) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29544318653) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30590660077) (Tr.node (17179869184, 29699722556) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29523658108) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30035770741) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557742578) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35294954652)`. -/
def tailBranch74140 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35294954652) tailBranch70555 tailBranch74139

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41941186417)`. -/
def tailBranch74141 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41941186417) tailBranch74140 tailBranch72348

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74153 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31122835720) (Tr.node (17179869184, 30157120734) (Tr.node
    (17179869184, 29605768071) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503698452) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29911062350) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29544106483) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30590297733) (Tr.node (17179869184, 29698966276) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29523620733) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30035760114) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557712603) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35290090666)`. -/
def tailBranch74154 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35290090666) tailBranch70569 tailBranch74153

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41902192292)`. -/
def tailBranch74155 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41902192292) tailBranch74154 tailBranch72362

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74167 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31121455452) (Tr.node (17179869184, 30156826937) (Tr.node
    (17179869184, 29605749440) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503693608) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29909684861) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29543914602) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30589935674) (Tr.node (17179869184, 29698277925) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29523575493) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30035758970) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557672707) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35285246096)`. -/
def tailBranch74168 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35285246096) tailBranch70583 tailBranch74167

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41901868767)`. -/
def tailBranch74169 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41901868767) tailBranch74168 tailBranch72376

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74181 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31120795780) (Tr.node (17179869184, 30156413668) (Tr.node
    (17179869184, 29605721014) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503686126) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29908425374) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29543702523) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30589573898) (Tr.node (17179869184, 29697654270) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29523521643) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30035757827) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557632821) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35285167704)`. -/
def tailBranch74182 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35285167704) tailBranch70597 tailBranch74181

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41876718170)`. -/
def tailBranch74183 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41876718170) tailBranch74182 tailBranch72390

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74195 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31120136971) (Tr.node (17179869184, 30156000630) (Tr.node
    (17179869184, 29605692595) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503678645) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29907166335) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29543490488) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30589212406) (Tr.node (17179869184, 29697030802) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29523467802) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30035756685) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557592943) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35285089622)`. -/
def tailBranch74196 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35285089622) tailBranch70611 tailBranch74195

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41851769587)`. -/
def tailBranch74197 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41851769587) tailBranch74196 tailBranch72404

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74209 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31119479023) (Tr.node (17179869184, 30155448115) (Tr.node
    (17179869184, 29605673973) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503667957) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29906019857) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29543298718) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30589024178) (Tr.node (17179869184, 29696407521) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29523413972) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30035755437) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557541744) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35280368197)`. -/
def tailBranch74210 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35280368197) tailBranch70625 tailBranch74209

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41827019801)`. -/
def tailBranch74211 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41827019801) tailBranch74210 tailBranch72418

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74223 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31119275751) (Tr.node (17179869184, 30154736060) (Tr.node
    (17179869184, 29605645572) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503657271) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29904980595) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29543086774) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30588836097) (Tr.node (17179869184, 29695720058) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29523350791) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30035754298) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557490558) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35263953968)`. -/
def tailBranch74224 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35263953968) tailBranch70639 tailBranch74223

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41802465666)`. -/
def tailBranch74225 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41802465666) tailBranch74224 tailBranch72432

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35259237548)`. -/
def tailBranch74237 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35259237548) (Tr.node (17179869184, 31119267377) (Tr.node (17179869184,
    30154024402) (Tr.node (17179869184, 29605626958) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503646587) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29904043217) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29542853656) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30588764942) (Tr.node (17179869184, 29694965308) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29523287622) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30035753159) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29557450703) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74238 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch74237 tailBranch70653

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74239 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch72446 tailBranch74238

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35254539516)`. -/
def tailBranch74251 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35254539516) (Tr.node (17179869184, 31119259013) (Tr.node (17179869184,
    30153313142) (Tr.node (17179869184, 29605608349) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503635905) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29903106172) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29542620586) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30588693842) (Tr.node (17179869184, 29694210785) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29523224464) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30035752020) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29557410857) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74252 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch74251 tailBranch70667

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74253 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch72460 tailBranch74252

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35254441362)`. -/
def tailBranch74265 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35254441362) (Tr.node (17179869184, 31119057372) (Tr.node (17179869184,
    30152761609) (Tr.node (17179869184, 29605597460) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503621450) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29902169460) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29542408764) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30588683808) (Tr.node (17179869184, 29693523901) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29523151220) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30035741479) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29557380918) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74266 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch74265 tailBranch70681

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74267 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch72474 tailBranch74266

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35252110978)`. -/
def tailBranch74279 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35252110978) (Tr.node (17179869184, 31119048945) (Tr.node (17179869184,
    30152349376) (Tr.node (17179869184, 29605578863) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503610770) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29901329174) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29542217167) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30588612888) (Tr.node (17179869184, 29692837224) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29523067146) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30035712054) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29557341093) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74280 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch74279 tailBranch70695

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74281 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch72488 tailBranch74280

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35252017954)`. -/
def tailBranch74293 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35252017954) (Tr.node (17179869184, 31118978974) (Tr.node (17179869184,
    30152056080) (Tr.node (17179869184, 29605560271) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503603295) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29900393162) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29542005436) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30588602844) (Tr.node (17179869184, 29692214934) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29522993927) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30035654288) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29557289979) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74294 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch74293 tailBranch70709

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74295 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch72502 tailBranch74294

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35251925288)`. -/
def tailBranch74307 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35251925288) (Tr.node (17179869184, 31118909093) (Tr.node (17179869184,
    30151762947) (Tr.node (17179869184, 29605541683) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503595821) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29899457480) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29541793749) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30588592807) (Tr.node (17179869184, 29691592831) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29522920721) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30035596548) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29557238876) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74308 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch74307 tailBranch70723

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74309 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch72516 tailBranch74308

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35251832976)`. -/
def tailBranch74321 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35251832976) (Tr.node (17179869184, 31118900866) (Tr.node (17179869184,
    30151568355) (Tr.node (17179869184, 29605530801) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503590979) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29898421055) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29541582105) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30588522190) (Tr.node (17179869184, 29691031874) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29522857614) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30035567140) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29557175090) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74322 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch74321 tailBranch70737

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74323 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch72530 tailBranch74322

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35247420600)`. -/
def tailBranch74335 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35247420600) (Tr.node (17179869184, 31118892650) (Tr.node (17179869184,
    30151275608) (Tr.node (17179869184, 29605512225) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503583508) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29897278812) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29541390653) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30588336395) (Tr.node (17179869184, 29690410163) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29522794518) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30035556585) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29557124008) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74336 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch74335 tailBranch70751

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74337 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch72544 tailBranch74336

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35247324813)`. -/
def tailBranch74349 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35247324813) (Tr.node (17179869184, 31118884445) (Tr.node (17179869184,
    30151081183) (Tr.node (17179869184, 29605483918) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503576039) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29896243084) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29541218373) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30588150745) (Tr.node (17179869184, 29689849525) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29522721357) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30035555426) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29557084217) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74350 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch74349 tailBranch70765

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74351 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch72558 tailBranch74350

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35247229388)`. -/
def tailBranch74363 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35247229388) (Tr.node (17179869184, 31118876251) (Tr.node (17179869184,
    30150886866) (Tr.node (17179869184, 29605455619) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503568570) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29895207723) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29541046128) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30587965238) (Tr.node (17179869184, 29689289055) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29522648210) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30035554267) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29557044434) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74364 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch74363 tailBranch70779

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74365 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch72572 tailBranch74364

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35242922819)`. -/
def tailBranch74377 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35242922819) (Tr.node (17179869184, 31118680348) (Tr.node (17179869184,
    30150594727) (Tr.node (17179869184, 29605437053) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503557907) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29894172728) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29540854802) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30587894636) (Tr.node (17179869184, 29688667941) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29522585145) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30035553109) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29557004661) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74378 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch74377 tailBranch70793

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74379 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch72586 tailBranch74378

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35242823985)`. -/
def tailBranch74391 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35242823985) (Tr.node (17179869184, 31118672092) (Tr.node (17179869184,
    30150185034) (Tr.node (17179869184, 29605418492) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503543485) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29893138100) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29540643401) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30587709527) (Tr.node (17179869184, 29687983105) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29522512027) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30035551918) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29556953634) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74392 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch74391 tailBranch70807

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74393 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch72600 tailBranch74392

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35238576729)`. -/
def tailBranch74405 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35238576729) (Tr.node (17179869184, 31118604500) (Tr.node (17179869184,
    30149893160) (Tr.node (17179869184, 29605390220) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503532825) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29892204491) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29540432043) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30587638966) (Tr.node (17179869184, 29687298475) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29522448984) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30035550763) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29556889960) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74406 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch74405 tailBranch70821

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74407 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch72614 tailBranch74406

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35234345292)`. -/
def tailBranch74419 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35234345292) (Tr.node (17179869184, 31118536994) (Tr.node (17179869184,
    30149601447) (Tr.node (17179869184, 29605361956) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503522167) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29891271214) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29540220729) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30587568460) (Tr.node (17179869184, 29686614049) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29522385953) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30035549608) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29556826301) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74420 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch74419 tailBranch70835

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74421 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch72628 tailBranch74420

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35234239300)`. -/
def tailBranch74433 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35234239300) (Tr.node (17179869184, 31118165998) (Tr.node (17179869184,
    30149309896) (Tr.node (17179869184, 29605321957) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503507753) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29890237755) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29540029548) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30587383999) (Tr.node (17179869184, 29685862914) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29522312880) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30035539128) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29556762656) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74434 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch74433 tailBranch70849

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74435 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch72642 tailBranch74434

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35234133699)`. -/
def tailBranch74447 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35234133699) (Tr.node (17179869184, 31118098433) (Tr.node (17179869184,
    30149115932) (Tr.node (17179869184, 29605268199) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503489019) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29889099085) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29539838406) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30587032118) (Tr.node (17179869184, 29685178879) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29522239820) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30035537972) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29556684985) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74448 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch74447 tailBranch70863

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74449 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch72656 tailBranch74448

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35232217635)`. -/
def tailBranch74461 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35232217635) (Tr.node (17179869184, 31118030954) (Tr.node (17179869184,
    30148999664) (Tr.node (17179869184, 29605198662) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503465401) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29888066320) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29539666374) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30586847832) (Tr.node (17179869184, 29684558767) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29522166774) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30035527506) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29556621366) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74462 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch74461 tailBranch70877

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74463 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch72670 tailBranch74462

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35230308601)`. -/
def tailBranch74475 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35230308601) (Tr.node (17179869184, 31117963561) (Tr.node (17179869184,
    30148883460) (Tr.node (17179869184, 29605129142) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503441786) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29887033919) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29539494377) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30586663690) (Tr.node (17179869184, 29683938840) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29522093741) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30035517045) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29556557762) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74476 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch74475 tailBranch70891

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74477 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch72684 tailBranch74476

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35220889824)`. -/
def tailBranch74489 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35220889824) (Tr.node (17179869184, 31117596070) (Tr.node (17179869184,
    30148767320) (Tr.node (17179869184, 29605041834) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503423060) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29885896532) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29539303360) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30586593120) (Tr.node (17179869184, 29683379631) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29522030761) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30035487982) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29556506798) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74490 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch74489 tailBranch70905

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74491 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch72698 tailBranch74490

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35218977712)`. -/
def tailBranch74503 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35218977712) (Tr.node (17179869184, 31117528619) (Tr.node (17179869184,
    30148573930) (Tr.node (17179869184, 29604934723) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503408654) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29884649153) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29539092335) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30586582628) (Tr.node (17179869184, 29682877976) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29521957757) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30035458931) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29556467070) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74504 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch74503 tailBranch70919

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74505 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch72712 tailBranch74504

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35217072541)`. -/
def tailBranch74517 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35217072541) (Tr.node (17179869184, 31117521239) (Tr.node (17179869184,
    30148283817) (Tr.node (17179869184, 29604847455) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503389935) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29883402215) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29538860313) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30586512233) (Tr.node (17179869184, 29682430720) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29521894799) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30035402028) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29556416132) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74518 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch74517 tailBranch70933

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74519 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch72726 tailBranch74518

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35215174261)`. -/
def tailBranch74531 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35215174261) (Tr.node (17179869184, 31117513869) (Tr.node (17179869184,
    30147993864) (Tr.node (17179869184, 29604760210) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503371219) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29882155716) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29538628340) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30586441893) (Tr.node (17179869184, 29681983598) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29521831852) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30035345151) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29556365206) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74532 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch74531 tailBranch70947

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74533 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch72740 tailBranch74532

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35206001234)`. -/
def tailBranch74545 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35206001234) (Tr.node (17179869184, 31117447127) (Tr.node (17179869184,
    30147704071) (Tr.node (17179869184, 29604672987) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503356819) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29880794398) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29538374392) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30586431373) (Tr.node (17179869184, 29681482426) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29521778201) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30035288297) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29556301690) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74546 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch74545 tailBranch70961

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74547 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch72754 tailBranch74546

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35204100250)`. -/
def tailBranch74559 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35204100250) (Tr.node (17179869184, 31117439850) (Tr.node (17179869184,
    30147510963) (Tr.node (17179869184, 29604603549) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503346169) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29879548738) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29538142509) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30586361207) (Tr.node (17179869184, 29680981403) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29521715280) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30035194422) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29556238188) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74560 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch74559 tailBranch70975

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74561 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch72768 tailBranch74560

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35202206068)`. -/
def tailBranch74573 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35202206068) (Tr.node (17179869184, 31117373501) (Tr.node (17179869184,
    30147317962) (Tr.node (17179869184, 29604516376) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503338704) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29878413526) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29537910673) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30586350678) (Tr.node (17179869184, 29680423318) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29521661647) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30035054333) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29556174701) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74574 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch74573 tailBranch70989

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74575 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch72782 tailBranch74574

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35200318638)`. -/
def tailBranch74587 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35200318638) (Tr.node (17179869184, 31117307235) (Tr.node (17179869184,
    30147125066) (Tr.node (17179869184, 29604429226) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503331240) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29877278714) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29537678884) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30586340158) (Tr.node (17179869184, 29679865399) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29521608024) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30034914304) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29556111228) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74588 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch74587 tailBranch71003

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74589 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch72796 tailBranch74588

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35191380678)`. -/
def tailBranch74601 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35191380678) (Tr.node (17179869184, 31116948674) (Tr.node (17179869184,
    30147009067) (Tr.node (17179869184, 29604359834) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503323777) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29876249078) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29537468132) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30586329645) (Tr.node (17179869184, 29679247413) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29521545141) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30034718944) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29556060349) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74602 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch74601 tailBranch71017

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74603 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch72810 tailBranch74602

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35170275862)`. -/
def tailBranch74615 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35170275862) (Tr.node (17179869184, 31116066353) (Tr.node (17179869184,
    30146893132) (Tr.node (17179869184, 29604306170) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503318932) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29875219804) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29537236442) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30586259890) (Tr.node (17179869184, 29678566329) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29521491536) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30034579014) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29555996908) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74616 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch74615 tailBranch71031

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74617 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch72824 tailBranch74616

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35131996631)`. -/
def tailBranch74629 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35131996631) (Tr.node (17179869184, 31115708181) (Tr.node (17179869184,
    30146834534) (Tr.node (17179869184, 29604266211) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503314088) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29874086265) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29536982834) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30586249368) (Tr.node (17179869184, 29677948693) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29521428679) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30034439143) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29555946050) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74630 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch74629 tailBranch71045

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74631 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch72838 tailBranch74630

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35093851950)`. -/
def tailBranch74643 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35093851950) (Tr.node (17179869184, 31115350458) (Tr.node (17179869184,
    30146775969) (Tr.node (17179869184, 29604226262) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503309245) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29872953124) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29536729278) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30586238854) (Tr.node (17179869184, 29677331241) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29521365832) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30034299333) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29555895203) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74644 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch74643 tailBranch71059

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74645 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch72852 tailBranch74644

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35033795181)`. -/
def tailBranch74657 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35033795181) (Tr.node (17179869184, 31115283506) (Tr.node (17179869184,
    30146755299) (Tr.node (17179869184, 29604197989) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503306454) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29871924864) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29536497722) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30586235425) (Tr.node (17179869184, 29676713973) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29521312254) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30034205615) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29555855539) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74658 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch74657 tailBranch71073

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74659 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch72866 tailBranch74658

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34947079704)`. -/
def tailBranch74671 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34947079704) (Tr.node (17179869184, 31114927186) (Tr.node (17179869184,
    30146753215) (Tr.node (17179869184, 29604169723) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503301613) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29870996324) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29536244273) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30586187279) (Tr.node (17179869184, 29676156946) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29521249433) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30034148773) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29555804718) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74672 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch74671 tailBranch71087

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74673 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch72880 tailBranch74672

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34887356024)`. -/
def tailBranch74685 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34887356024) (Tr.node (17179869184, 31114054355) (Tr.node (17179869184,
    30146732584) (Tr.node (17179869184, 29604141465) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503298823) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29869968822) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29536012807) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30586042853) (Tr.node (17179869184, 29675657035) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29521195873) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30034055152) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29555753908) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74686 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch74685 tailBranch71101

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74687 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch72894 tailBranch74686

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34827839359)`. -/
def tailBranch74699 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34827839359) (Tr.node (17179869184, 31113182615) (Tr.node (17179869184,
    30146711963) (Tr.node (17179869184, 29604113213) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503296034) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29868941680) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29535781389) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30585898538) (Tr.node (17179869184, 29675157272) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29521142323) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033961572) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29555703110) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74700 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch74699 tailBranch71115

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74701 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch72908 tailBranch74700

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34768528279)`. -/
def tailBranch74713 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34768528279) (Tr.node (17179869184, 31112311962) (Tr.node (17179869184,
    30146691354) (Tr.node (17179869184, 29604094606) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503294733) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29867810715) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29535528105) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30585850394) (Tr.node (17179869184, 29674711473) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29521088783) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033904775) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29555663476) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74714 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch74713 tailBranch71129

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74715 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch72922 tailBranch74714

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34683304980)`. -/
def tailBranch74727 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34683304980) (Tr.node (17179869184, 31110703336) (Tr.node (17179869184,
    30146633137) (Tr.node (17179869184, 29604066372) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503293432) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29866680147) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29535296776) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30585802288) (Tr.node (17179869184, 29674265806) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29521043756) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033875606) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29555633616) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74728 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch74727 tailBranch71143

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74729 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch72936 tailBranch74728

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34624319530)`. -/
def tailBranch74741 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34624319530) (Tr.node (17179869184, 31108134659) (Tr.node (17179869184,
    30146574951) (Tr.node (17179869184, 29604038146) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503290645) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29865440912) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29535086400) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30585798773) (Tr.node (17179869184, 29673870962) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520990238) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033864932) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29555612147) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74742 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch74741 tailBranch71157

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74743 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch72950 tailBranch74742

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34565535739)`. -/
def tailBranch74755 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34565535739) (Tr.node (17179869184, 31105569175) (Tr.node (17179869184,
    30146516797) (Tr.node (17179869184, 29604009926) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503287858) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29864202112) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29534876066) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30585795261) (Tr.node (17179869184, 29673476236) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520936729) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033854263) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29555590683) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74756 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch74755 tailBranch71171

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74757 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch72964 tailBranch74756

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34481375321)`. -/
def tailBranch74769 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34481375321) (Tr.node (17179869184, 31103964435) (Tr.node (17179869184,
    30146496187) (Tr.node (17179869184, 29603970099) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503285071) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29862963746) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29534665775) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30585785189) (Tr.node (17179869184, 29673030998) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520891724) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033852972) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29555576222) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74770 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch74769 tailBranch71185

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74771 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch72978 tailBranch74770

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34397500677)`. -/
def tailBranch74783 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34397500677) (Tr.node (17179869184, 31103094534) (Tr.node (17179869184,
    30146494063) (Tr.node (17179869184, 29603916678) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503283771) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29861834650) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29534434649) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30585717726) (Tr.node (17179869184, 29672585892) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520838237) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033842318) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29555554770) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74784 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch74783 tailBranch71199

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74785 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch72992 tailBranch74784

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34339156900)`. -/
def tailBranch74797 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34339156900) (Tr.node (17179869184, 31101494812) (Tr.node (17179869184,
    30146473491) (Tr.node (17179869184, 29603863270) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503280986) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29860809707) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29534224440) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30585707646) (Tr.node (17179869184, 29672191488) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520784759) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033841027) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29555524955) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74798 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch74797 tailBranch71213

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74799 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch73006 tailBranch74798

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34281009897)`. -/
def tailBranch74811 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34281009897) (Tr.node (17179869184, 31099897069) (Tr.node (17179869184,
    30146452930) (Tr.node (17179869184, 29603809876) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503278201) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29859785122) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29534014273) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30585697573) (Tr.node (17179869184, 29671797201) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520731292) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033839736) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29555495147) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74812 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch74811 tailBranch71227

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74813 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch73020 tailBranch74812

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34223058347)`. -/
def tailBranch74825 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34223058347) (Tr.node (17179869184, 31099028862) (Tr.node (17179869184,
    30146395063) (Tr.node (17179869184, 29603740919) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503275417) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29858657286) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29533804150) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30585694145) (Tr.node (17179869184, 29671352522) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520686316) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033838759) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29555473705) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74826 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch74825 tailBranch71241

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74827 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch73034 tailBranch74826

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34185628575)`. -/
def tailBranch74839 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34185628575) (Tr.node (17179869184, 31098161726) (Tr.node (17179869184,
    30146281078) (Tr.node (17179869184, 29603654423) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503270591) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29857633383) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29533613928) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30585684112) (Tr.node (17179869184, 29670958454) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520641349) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033837471) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29555452268) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74840 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch74839 tailBranch71255

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74841 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch73048 tailBranch74840

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34164160668)`. -/
def tailBranch74853 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34164160668) (Tr.node (17179869184, 31097801257) (Tr.node (17179869184,
    30146223248) (Tr.node (17179869184, 29603585498) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503265766) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29856708323) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29533403894) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30585674086) (Tr.node (17179869184, 29670611914) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520604134) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033836497) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29555422485) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74854 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch74853 tailBranch71269

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74855 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch73062 tailBranch74854

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34142764203)`. -/
def tailBranch74867 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34142764203) (Tr.node (17179869184, 31097441232) (Tr.node (17179869184,
    30146165449) (Tr.node (17179869184, 29603516591) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503260941) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29855783586) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29533193904) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30585664067) (Tr.node (17179869184, 29670265476) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520566927) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033835523) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29555392708) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74868 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch74867 tailBranch71283

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74869 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch73076 tailBranch74868

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34132789985)`. -/
def tailBranch74881 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34132789985) (Tr.node (17179869184, 31096578801) (Tr.node (17179869184,
    30146144869) (Tr.node (17179869184, 29603463247) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503258158) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29854760827) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29533003790) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30585654057) (Tr.node (17179869184, 29669963461) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520536734) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033834549) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29555353224) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74882 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch74881 tailBranch71297

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74883 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch73090 tailBranch74882

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34129898425)`. -/
def tailBranch74895 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34129898425) (Tr.node (17179869184, 31096219176) (Tr.node (17179869184,
    30146142696) (Tr.node (17179869184, 29603394379) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503256857) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29853738425) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29532832558) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30585587496) (Tr.node (17179869184, 29669702798) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520499541) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033833576) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29555302671) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74896 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch74895 tailBranch71311

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74897 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch73104 tailBranch74896

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34129834759)`. -/
def tailBranch74909 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34129834759) (Tr.node (17179869184, 31095359607) (Tr.node (17179869184,
    30146140183) (Tr.node (17179869184, 29603325529) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503256482) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29852814591) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29532642526) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30585577477) (Tr.node (17179869184, 29669442212) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520469358) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033823950) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29555263202) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74910 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch74909 tailBranch71325

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74911 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch73118 tailBranch74910

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34129771302)`. -/
def tailBranch74923 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34129771302) (Tr.node (17179869184, 31094501092) (Tr.node (17179869184,
    30146137671) (Tr.node (17179869184, 29603256697) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503256107) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29851891078) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29532452533) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30585567465) (Tr.node (17179869184, 29669181704) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520439181) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033814328) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29555223743) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74924 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch74923 tailBranch71339

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74925 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch73132 tailBranch74924

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 60335799840)`. -/
def tailBranch74926 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 60335799840) tailBranch74029 tailBranch74925

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34128379716)`. -/
def tailBranch74937 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34128379716) (Tr.node (17179869184, 31092932085) (Tr.node (17179869184,
    30146116158) (Tr.node (17179869184, 29603170390) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503256099) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29850869817) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29532262578) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30585501177) (Tr.node (17179869184, 29668880084) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520409009) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033813352) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29555184292) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74938 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch74937 tailBranch71353

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74939 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch73146 tailBranch74938

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 59841115476)`. -/
def tailBranch74940 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 59841115476) tailBranch74043 tailBranch74939

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34126992671)`. -/
def tailBranch74951 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34126992671) (Tr.node (17179869184, 31090442499) (Tr.node (17179869184,
    30146113644) (Tr.node (17179869184, 29603064643) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503255904) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29849946916) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29532072662) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30585329257) (Tr.node (17179869184, 29668619718) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520371848) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033803744) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29555133793) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74952 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch74951 tailBranch71367

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74953 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch73160 tailBranch74952

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 59356227488)`. -/
def tailBranch74954 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 59356227488) tailBranch74057 tailBranch74953

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34126934406)`. -/
def tailBranch74965 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34126934406) (Tr.node (17179869184, 31087955951) (Tr.node (17179869184,
    30146092170) (Tr.node (17179869184, 29602978375) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503255897) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29849117331) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29531862999) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30585157466) (Tr.node (17179869184, 29668318290) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520334694) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033776601) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29555070889) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74966 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch74965 tailBranch71381

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74967 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch73174 tailBranch74966

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 59355307223)`. -/
def tailBranch74968 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 59355307223) tailBranch74071 tailBranch74967

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34126876329)`. -/
def tailBranch74979 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34126876329) (Tr.node (17179869184, 31085472433) (Tr.node (17179869184,
    30146070707) (Tr.node (17179869184, 29602892130) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503255890) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29848288036) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29531653379) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30584985804) (Tr.node (17179869184, 29668016951) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520297546) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033749470) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29555008000) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74980 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch74979 tailBranch71395

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74981 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch73188 tailBranch74980

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 59354404487)`. -/
def tailBranch74982 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 59354404487) tailBranch74085 tailBranch74981

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34125524077)`. -/
def tailBranch74993 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34125524077) (Tr.node (17179869184, 31083908093) (Tr.node (17179869184,
    30146049256) (Tr.node (17179869184, 29602823365) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503255694) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29847546965) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29531463570) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30584659877) (Tr.node (17179869184, 29667715701) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520252691) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033695949) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29554957530) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74994 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch74993 tailBranch71409

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch74995 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch73202 tailBranch74994

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 58929135870)`. -/
def tailBranch74996 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 58929135870) tailBranch74099 tailBranch74995

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34125468526)`. -/
def tailBranch75007 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34125468526) (Tr.node (17179869184, 31083049979) (Tr.node (17179869184,
    30146046732) (Tr.node (17179869184, 29602770095) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503254757) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29846889101) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29531254039) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30584488376) (Tr.node (17179869184, 29667455607) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520199405) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033642450) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29554918110) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75008 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75007 tailBranch71423

end TernaryGoldbach.MinorArcs.G2TailNum
