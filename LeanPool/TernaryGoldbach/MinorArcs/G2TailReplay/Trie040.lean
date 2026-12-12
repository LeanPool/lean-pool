/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Trie036
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Trie037
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Trie038
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Trie039
public import LeanPool.TernaryGoldbach.MinorArcs.T2Kernel

/-! # Shared branches of the rounded tail weights -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.G2TailNum

open TernaryGoldbach.MinorArcs.T2K (Tr)

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131889 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131888 tailBranch124208

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40633042400)`. -/
def tailBranch131890 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40633042400) tailBranch128049 tailBranch131889

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131891 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131890 tailBranch129970

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31477809958)`. -/
def tailBranch131903 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31477809958) (Tr.node (17179869184, 30222522367) (Tr.node (17179869184,
    29607567265) (Tr.node (17179869184, 29450126830) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29504747552) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29390765044) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29964136303) (Tr.node (17179869184,
    29476677657) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551033533) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408973617) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131904 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131903 tailBranch124223

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40633023417)`. -/
def tailBranch131905 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40633023417) tailBranch128064 tailBranch131904

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131906 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131905 tailBranch129985

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31462787564)`. -/
def tailBranch131918 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31462787564) (Tr.node (17179869184, 30221943162) (Tr.node (17179869184,
    29607510505) (Tr.node (17179869184, 29450124654) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29504718696) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29390675979) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29963877280) (Tr.node (17179869184,
    29476653886) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29550987839) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408969111) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131919 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131918 tailBranch124238

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40617240155)`. -/
def tailBranch131920 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40617240155) tailBranch128079 tailBranch131919

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131921 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131920 tailBranch130000

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31450993776)`. -/
def tailBranch131933 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31450993776) (Tr.node (17179869184, 30221186012) (Tr.node (17179869184,
    29607468523) (Tr.node (17179869184, 29450122478) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29504695426) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29390582231) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29963560698) (Tr.node (17179869184,
    29476625754) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29550951526) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408965750) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131934 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131933 tailBranch124253

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40557026794)`. -/
def tailBranch131935 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40557026794) tailBranch128094 tailBranch131934

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131936 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131935 tailBranch130015

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31439217526)`. -/
def tailBranch131948 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31439217526) (Tr.node (17179869184, 30220429309) (Tr.node (17179869184,
    29607426552) (Tr.node (17179869184, 29450120302) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29504672161) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29390488492) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29963244232) (Tr.node (17179869184,
    29476597625) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29550915221) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408962389) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131949 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131948 tailBranch124268

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40497188596)`. -/
def tailBranch131950 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40497188596) tailBranch128109 tailBranch131949

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131951 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131950 tailBranch130030

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31424272116)`. -/
def tailBranch131963 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31424272116) (Tr.node (17179869184, 30219471356) (Tr.node (17179869184,
    29607369846) (Tr.node (17179869184, 29450119030) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29504643322) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29390389953) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29962985454) (Tr.node (17179869184,
    29476573864) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29550869560) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408959029) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131964 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131963 tailBranch124283

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40366305594)`. -/
def tailBranch131965 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40366305594) tailBranch128124 tailBranch131964

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131966 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131965 tailBranch130045

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31412526345)`. -/
def tailBranch131978 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31412526345) (Tr.node (17179869184, 30218288731) (Tr.node (17179869184,
    29607327894) (Tr.node (17179869184, 29450118422) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29504608315) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29390296233) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29962778528) (Tr.node (17179869184,
    29476545745) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29550823908) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408954526) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131979 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131978 tailBranch124298

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40236228031)`. -/
def tailBranch131980 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40236228031) tailBranch128139 tailBranch131979

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131981 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131980 tailBranch130060

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31400797962)`. -/
def tailBranch131993 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31400797962) (Tr.node (17179869184, 30216858093) (Tr.node (17179869184,
    29607298470) (Tr.node (17179869184, 29450118234) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29504579485) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29390202523) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29962617631) (Tr.node (17179869184,
    29476521989) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29550767839) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408951166) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131994 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131993 tailBranch124313

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40176788700)`. -/
def tailBranch131995 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40176788700) tailBranch128154 tailBranch131994

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131996 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131995 tailBranch130075

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31389086916)`. -/
def tailBranch132008 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31389086916) (Tr.node (17179869184, 30215428296) (Tr.node (17179869184,
    29607269053) (Tr.node (17179869184, 29450118047) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29504550660) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29390108822) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29962456794) (Tr.node (17179869184,
    29476498238) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29550711782) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408947806) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132009 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132008 tailBranch124328

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40117710704)`. -/
def tailBranch132010 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40117710704) tailBranch128169 tailBranch132009

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132011 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132010 tailBranch130090

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31374244597)`. -/
def tailBranch132023 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31374244597) (Tr.node (17179869184, 30213999339) (Tr.node (17179869184,
    29607249939) (Tr.node (17179869184, 29450118040) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29504527410) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29390019816) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29962296015) (Tr.node (17179869184,
    29476478480) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29550666155) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408944447) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132024 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132023 tailBranch124343

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40101156232)`. -/
def tailBranch132025 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40101156232) tailBranch128184 tailBranch132024

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132026 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132025 tailBranch130105

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31355911345)`. -/
def tailBranch132038 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31355911345) (Tr.node (17179869184, 30212299763) (Tr.node (17179869184,
    29607230830) (Tr.node (17179869184, 29450117853) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29504509135) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29389935385) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29962089447) (Tr.node (17179869184,
    29476458725) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29550610123) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408942064) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132039 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132038 tailBranch124358

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40043117265)`. -/
def tailBranch132040 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40043117265) tailBranch128199 tailBranch132039

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132041 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132040 tailBranch130120

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31341107820)`. -/
def tailBranch132053 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31341107820) (Tr.node (17179869184, 30210872332) (Tr.node (17179869184,
    29607211726) (Tr.node (17179869184, 29450117846) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29504485894) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29389855407) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29961882954) (Tr.node (17179869184,
    29476434985) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29550554103) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408938706) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132054 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132053 tailBranch124373

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40026588004)`. -/
def tailBranch132055 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40026588004) tailBranch128214 tailBranch132054

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132056 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132055 tailBranch130135

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31326326049)`. -/
def tailBranch132068 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31326326049) (Tr.node (17179869184, 30209445738) (Tr.node (17179869184,
    29607192627) (Tr.node (17179869184, 29450117838) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29504462657) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29389775437) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29961676537) (Tr.node (17179869184,
    29476411249) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29550498095) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408935348) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132069 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132068 tailBranch124388

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40010156840)`. -/
def tailBranch132070 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40010156840) tailBranch128229 tailBranch132069

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132071 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132070 tailBranch130150

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31314679295)`. -/
def tailBranch132083 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31314679295) (Tr.node (17179869184, 30207749483) (Tr.node (17179869184,
    29607173533) (Tr.node (17179869184, 29450117651) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29504444389) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29389699796) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29961418717) (Tr.node (17179869184,
    29476387516) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29550430628) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408930849) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132084 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132083 tailBranch124403

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39993822616)`. -/
def tailBranch132085 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39993822616) tailBranch128244 tailBranch132084

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132086 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132085 tailBranch130165

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31299945668)`. -/
def tailBranch132098 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31299945668) (Tr.node (17179869184, 30206324410) (Tr.node (17179869184,
    29607162509) (Tr.node (17179869184, 29450117464) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29504430493) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29389624164) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29961103830) (Tr.node (17179869184,
    29476367771) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29550350644) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408926351) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132099 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132098 tailBranch124418

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39993471332)`. -/
def tailBranch132100 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39993471332) tailBranch128259 tailBranch132099

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132101 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132100 tailBranch130180

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31281773356)`. -/
def tailBranch132113 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31281773356) (Tr.node (17179869184, 30205146637) (Tr.node (17179869184,
    29607157350) (Tr.node (17179869184, 29450116857) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29504412233) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29389552740) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29960726222) (Tr.node (17179869184,
    29476344045) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29550270677) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408921854) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132114 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132113 tailBranch124433

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39993122096)`. -/
def tailBranch132115 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39993122096) tailBranch128274 tailBranch132114

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132116 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132115 tailBranch130195

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31263627592)`. -/
def tailBranch132128 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31263627592) (Tr.node (17179869184, 30203969553) (Tr.node (17179869184,
    29607152193) (Tr.node (17179869184, 29450116250) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29504393976) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29389481323) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29960348752) (Tr.node (17179869184,
    29476320323) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29550190726) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408917357) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132129 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132128 tailBranch124448

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39992774885)`. -/
def tailBranch132130 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39992774885) tailBranch128289 tailBranch132129

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132131 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132130 tailBranch130210

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31248948902)`. -/
def tailBranch132143 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31248948902) (Tr.node (17179869184, 30202547282) (Tr.node (17179869184,
    29607147037) (Tr.node (17179869184, 29450116063) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29504375722) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29389405714) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29960034166) (Tr.node (17179869184,
    29476292258) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29550097211) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408914001) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132144 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132143 tailBranch124463

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39985154378)`. -/
def tailBranch132145 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39985154378) tailBranch128304 tailBranch132144

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132146 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132145 tailBranch130225

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31234291593)`. -/
def tailBranch132158 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31234291593) (Tr.node (17179869184, 30201125843) (Tr.node (17179869184,
    29607145540) (Tr.node (17179869184, 29450116056) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29504352514) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29389334311) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29959776699) (Tr.node (17179869184,
    29476259486) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29550017291) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408911618) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132159 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132158 tailBranch124478

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39948286605)`. -/
def tailBranch132160 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39948286605) tailBranch128319 tailBranch132159

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132161 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132160 tailBranch130240

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31222716910)`. -/
def tailBranch132173 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31222716910) (Tr.node (17179869184, 30199950549) (Tr.node (17179869184,
    29607140388) (Tr.node (17179869184, 29450115869) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29504334266) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29389266992) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29959570597) (Tr.node (17179869184,
    29476226719) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29549949894) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408908263) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132174 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132173 tailBranch124493

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39911628905)`. -/
def tailBranch132175 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39911628905) tailBranch128334 tailBranch132174

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132176 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132175 tailBranch130255

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31211159038)`. -/
def tailBranch132188 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31211159038) (Tr.node (17179869184, 30198775942) (Tr.node (17179869184,
    29607135237) (Tr.node (17179869184, 29450115682) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29504316021) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29389199680) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29959364571) (Tr.node (17179869184,
    29476193956) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29549882512) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408904907) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132189 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132188 tailBranch124508

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39875178899)`. -/
def tailBranch132190 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39875178899) tailBranch128349 tailBranch132189

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132191 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132190 tailBranch130270

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31202305316)`. -/
def tailBranch132203 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31202305316) (Tr.node (17179869184, 30197823596) (Tr.node (17179869184,
    29607124247) (Tr.node (17179869184, 29450115495) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29504292827) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29389128299) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29959107425) (Tr.node (17179869184,
    29476156127) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29549802647) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408900414) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132204 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132203 tailBranch124523

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39867422529)`. -/
def tailBranch132205 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39867422529) tailBranch128364 tailBranch132204

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132206 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132205 tailBranch130285

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31195789645)`. -/
def tailBranch132218 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31195789645) (Tr.node (17179869184, 30197070004) (Tr.node (17179869184,
    29607113260) (Tr.node (17179869184, 29450114889) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29504264094) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29389061001) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29958850373) (Tr.node (17179869184,
    29476123373) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29549709247) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408894615) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132219 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132218 tailBranch124538

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39867236843)`. -/
def tailBranch132220 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39867236843) tailBranch128379 tailBranch132219

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132221 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132220 tailBranch130300

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31186965145)`. -/
def tailBranch132233 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31186965145) (Tr.node (17179869184, 30196316851) (Tr.node (17179869184,
    29607108110) (Tr.node (17179869184, 29450113624) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29504240907) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29388989635) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29958536629) (Tr.node (17179869184,
    29476095328) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29549629413) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408888818) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132234 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132233 tailBranch124553

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39859665570)`. -/
def tailBranch132235 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39859665570) tailBranch128394 tailBranch132234

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132236 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132235 tailBranch130315

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31178153388)`. -/
def tailBranch132248 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31178153388) (Tr.node (17179869184, 30195564136) (Tr.node (17179869184,
    29607102963) (Tr.node (17179869184, 29450112359) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29504217724) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29388918276) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29958222999) (Tr.node (17179869184,
    29476067288) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29549549596) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408883021) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132249 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132248 tailBranch124568

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39852136244)`. -/
def tailBranch132250 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39852136244) tailBranch128409 tailBranch132249

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132251 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132250 tailBranch130330

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31169354337)`. -/
def tailBranch132263 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31169354337) (Tr.node (17179869184, 30194986355) (Tr.node (17179869184,
    29607091988) (Tr.node (17179869184, 29450110196) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29504199491) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29388846925) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29957847127) (Tr.node (17179869184,
    29476034550) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29549482272) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408875755) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132264 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132263 tailBranch124583

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39817736109)`. -/
def tailBranch132265 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39817736109) tailBranch128424 tailBranch132264

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132266 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132265 tailBranch130345

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31162866971)`. -/
def tailBranch132278 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31162866971) (Tr.node (17179869184, 30194560242) (Tr.node (17179869184,
    29607073010) (Tr.node (17179869184, 29450106896) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29504181260) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29388771389) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29957403432) (Tr.node (17179869184,
    29475996753) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29549426372) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408869959) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132279 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132278 tailBranch124598

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39737595750)`. -/
def tailBranch132280 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39737595750) tailBranch128439 tailBranch132279

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132281 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132280 tailBranch130360

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31158334557)`. -/
def tailBranch132293 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31158334557) (Tr.node (17179869184, 30194134377) (Tr.node (17179869184,
    29607043860) (Tr.node (17179869184, 29450102218) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29504158091) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29388691552) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29957027810) (Tr.node (17179869184,
    29475964024) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29549359078) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408865467) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132294 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132293 tailBranch124613

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39703372985)`. -/
def tailBranch132295 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39703372985) tailBranch128454 tailBranch132294

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132296 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132295 tailBranch130375

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31153808650)`. -/
def tailBranch132308 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31153808650) (Tr.node (17179869184, 30193708760) (Tr.node (17179869184,
    29607014717) (Tr.node (17179869184, 29450097542) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29504134926) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29388611723) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29956652325) (Tr.node (17179869184,
    29475931300) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29549291798) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408860976) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132309 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132308 tailBranch124628

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39669335710)`. -/
def tailBranch132310 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39669335710) tailBranch128469 tailBranch132309

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132311 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132310 tailBranch130390

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31150879658)`. -/
def tailBranch132323 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31150879658) (Tr.node (17179869184, 30193132604) (Tr.node (17179869184,
    29606973239) (Tr.node (17179869184, 29450092866) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29504116704) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29388536209) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29956276976) (Tr.node (17179869184,
    29475893520) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29549235930) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408855183) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132324 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132323 tailBranch124643

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39661549026)`. -/
def tailBranch132325 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39661549026) tailBranch128484 tailBranch132324

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132326 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132325 tailBranch130405

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31149198404)`. -/
def tailBranch132338 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31149198404) (Tr.node (17179869184, 30192707400) (Tr.node (17179869184,
    29606944109) (Tr.node (17179869184, 29450088191) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29504093548) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29388464891) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29955963902) (Tr.node (17179869184,
    29475850325) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29549168680) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408847922) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132339 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132338 tailBranch124658

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39628064923)`. -/
def tailBranch132340 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39628064923) tailBranch128499 tailBranch132339

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132341 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132340 tailBranch130420

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31148418680)`. -/
def tailBranch132353 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31148418680) (Tr.node (17179869184, 30192132006) (Tr.node (17179869184,
    29606914986) (Tr.node (17179869184, 29450084892) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29504070396) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29388389394) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29955707418) (Tr.node (17179869184,
    29475812557) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29549112832) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408839028) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132354 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132353 tailBranch124673

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39620272119)`. -/
def tailBranch132355 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39620272119) tailBranch128514 tailBranch132354

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132356 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132355 tailBranch130435

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31147640070)`. -/
def tailBranch132368 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31147640070) (Tr.node (17179869184, 30191556947) (Tr.node (17179869184,
    29606885871) (Tr.node (17179869184, 29450081593) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29504047247) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29388313904) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29955451027) (Tr.node (17179869184,
    29475774793) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29549056996) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408830135) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132369 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132368 tailBranch124688

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39612520656)`. -/
def tailBranch132370 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39612520656) tailBranch128529 tailBranch132369

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132371 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132370 tailBranch130450

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31145969047)`. -/
def tailBranch132383 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31145969047) (Tr.node (17179869184, 30190982220) (Tr.node (17179869184,
    29606856764) (Tr.node (17179869184, 29450079431) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29504029035) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29388242607) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29955138337) (Tr.node (17179869184,
    29475737036) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29549001172) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408822876) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132384 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132383 tailBranch124703

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39604810097)`. -/
def tailBranch132385 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39604810097) tailBranch128544 tailBranch132384

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132386 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132385 tailBranch130465

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31144300402)`. -/
def tailBranch132398 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31144300402) (Tr.node (17179869184, 30190557760) (Tr.node (17179869184,
    29606837808) (Tr.node (17179869184, 29450078165) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29504015165) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29388171317) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29954825762) (Tr.node (17179869184,
    29475704336) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548933986) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408813985) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132399 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132398 tailBranch124718

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39572561351)`. -/
def tailBranch132400 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39572561351) tailBranch128559 tailBranch132399

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132401 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132400 tailBranch130480

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31143523055)`. -/
def tailBranch132413 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31143523055) (Tr.node (17179869184, 30190260704) (Tr.node (17179869184,
    29606818857) (Tr.node (17179869184, 29450076004) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29504001298) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29388095850) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29954451396) (Tr.node (17179869184,
    29475676329) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548878182) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408806727) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132414 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132413 tailBranch124733

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39499450992)`. -/
def tailBranch132415 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39499450992) tailBranch128574 tailBranch132414

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 56167791775)`. -/
def tailBranch132416 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 56167791775) tailBranch132415 tailBranch130495

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31142746812)`. -/
def tailBranch132428 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31142746812) (Tr.node (17179869184, 30189963820) (Tr.node (17179869184,
    29606799911) (Tr.node (17179869184, 29450073842) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503987434) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29388020392) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29954077167) (Tr.node (17179869184,
    29475648326) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548822390) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408799471) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132429 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132428 tailBranch124748

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39426720428)`. -/
def tailBranch132430 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39426720428) tailBranch128589 tailBranch132429

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 55937245030)`. -/
def tailBranch132431 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 55937245030) tailBranch132430 tailBranch130510

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31141088249)`. -/
def tailBranch132443 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31141088249) (Tr.node (17179869184, 30189540256) (Tr.node (17179869184,
    29606788936) (Tr.node (17179869184, 29450072577) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503973571) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29387949122) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29953635680) (Tr.node (17179869184,
    29475620328) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548776917) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408793681) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132444 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132443 tailBranch124763

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39297944429)`. -/
def tailBranch132445 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39297944429) tailBranch128604 tailBranch132444

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 55062831137)`. -/
def tailBranch132446 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 55062831137) tailBranch132445 tailBranch130525

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31140313188)`. -/
def tailBranch132458 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31140313188) (Tr.node (17179869184, 30188967748) (Tr.node (17179869184,
    29606783767) (Tr.node (17179869184, 29450071970) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503963457) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29387877860) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29953194354) (Tr.node (17179869184,
    29475592333) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548731453) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408789192) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132459 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132458 tailBranch124778

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39225713605)`. -/
def tailBranch132460 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39225713605) tailBranch128619 tailBranch132459

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54832648480)`. -/
def tailBranch132461 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54832648480) tailBranch132460 tailBranch130540

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31140088464)`. -/
def tailBranch132473 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31140088464) (Tr.node (17179869184, 30188544593) (Tr.node (17179869184,
    29606772800) (Tr.node (17179869184, 29450071362) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503956499) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29387802425) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29952680323) (Tr.node (17179869184,
    29475559660) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548675701) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408783404) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132474 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132473 tailBranch124793

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39098580488)`. -/
def tailBranch132475 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39098580488) tailBranch128634 tailBranch132474

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54831211280)`. -/
def tailBranch132476 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54831211280) tailBranch132475 tailBranch130555

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31139864057)`. -/
def tailBranch132488 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31139864057) (Tr.node (17179869184, 30188121683) (Tr.node (17179869184,
    29606761835) (Tr.node (17179869184, 29450070755) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503949543) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29387726998) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29952166479) (Tr.node (17179869184,
    29475526992) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548619960) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408777616) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132489 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132488 tailBranch124808

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 38972094362)`. -/
def tailBranch132490 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 38972094362) tailBranch128649 tailBranch132489

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54829795061)`. -/
def tailBranch132491 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54829795061) tailBranch132490 tailBranch130570

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31139094279)`. -/
def tailBranch132503 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31139094279) (Tr.node (17179869184, 30187550351) (Tr.node (17179869184,
    29606756668) (Tr.node (17179869184, 29450070567) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503945153) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29387651578) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29951725582) (Tr.node (17179869184,
    29475489287) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548564230) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408771829) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132504 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132503 tailBranch124823

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 38776825810)`. -/
def tailBranch132505 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 38776825810) tailBranch128664 tailBranch132504

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54621143406)`. -/
def tailBranch132506 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54621143406) tailBranch132505 tailBranch130585

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31137456171)`. -/
def tailBranch132518 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31137456171) (Tr.node (17179869184, 30186979347) (Tr.node (17179869184,
    29606745712) (Tr.node (17179869184, 29450069960) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503938199) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29387571869) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29951212138) (Tr.node (17179869184,
    29475446185) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548508513) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408764578) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132519 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132518 tailBranch124838

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 38582540984)`. -/
def tailBranch132520 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 38582540984) tailBranch128679 tailBranch132519

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54619290608)`. -/
def tailBranch132521 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54619290608) tailBranch132520 tailBranch130600

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31135820364)`. -/
def tailBranch132533 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31135820364) (Tr.node (17179869184, 30186557010) (Tr.node (17179869184,
    29606726820) (Tr.node (17179869184, 29450069771) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503931247) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29387492168) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29950771535) (Tr.node (17179869184,
    29475397328) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548463088) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408755699) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132534 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132533 tailBranch124853

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 38306383649)`. -/
def tailBranch132535 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 38306383649) tailBranch128694 tailBranch132534

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54490319955)`. -/
def tailBranch132536 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54490319955) tailBranch132535 tailBranch130615

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31134186854)`. -/
def tailBranch132548 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31134186854) (Tr.node (17179869184, 30186134916) (Tr.node (17179869184,
    29606707933) (Tr.node (17179869184, 29450069583) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503924296) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29387412475) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29950331092) (Tr.node (17179869184,
    29475348478) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548417672) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408746821) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132549 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132548 tailBranch124868

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 38031603663)`. -/
def tailBranch132550 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 38031603663) tailBranch128709 tailBranch132549

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54363128265)`. -/
def tailBranch132551 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54363128265) tailBranch132550 tailBranch130630

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31133418427)`. -/
def tailBranch132563 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31133418427) (Tr.node (17179869184, 30185713065) (Tr.node (17179869184,
    29606696981) (Tr.node (17179869184, 29450069575) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503914198) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29387328378) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29949957825) (Tr.node (17179869184,
    29475293516) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548381492) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408739572) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132564 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132563 tailBranch124883

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37839467127)`. -/
def tailBranch132565 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37839467127) tailBranch128724 tailBranch132564

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53815961573)`. -/
def tailBranch132566 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53815961573) tailBranch132565 tailBranch130645

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31133191629)`. -/
def tailBranch132578 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31133191629) (Tr.node (17179869184, 30185143650) (Tr.node (17179869184,
    29606678106) (Tr.node (17179869184, 29450069509) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503900367) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29387248700) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29949646138) (Tr.node (17179869184,
    29475238562) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548336098) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408733787) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132579 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132578 tailBranch124898

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37714633271)`. -/
def tailBranch132580 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37714633271) tailBranch128739 tailBranch132579

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53688516837)`. -/
def tailBranch132581 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53688516837) tailBranch132580 tailBranch130660

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31132426328)`. -/
def tailBranch132593 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31132426328) (Tr.node (17179869184, 30184722205) (Tr.node (17179869184,
    29606667159) (Tr.node (17179869184, 29450069149) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503890271) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29387164620) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29949334564) (Tr.node (17179869184,
    29475183616) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548280449) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408726540) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132594 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132593 tailBranch124913

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37642198939)`. -/
def tailBranch132595 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37642198939) tailBranch128754 tailBranch132594

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53562760162)`. -/
def tailBranch132596 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53562760162) tailBranch132595 tailBranch130675

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31131662095)`. -/
def tailBranch132608 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31131662095) (Tr.node (17179869184, 30184301002) (Tr.node (17179869184,
    29606656214) (Tr.node (17179869184, 29450068789) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503880177) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29387080548) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29949023102) (Tr.node (17179869184,
    29475128678) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548224812) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408719294) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132609 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132608 tailBranch124928

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37570118810)`. -/
def tailBranch132610 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37570118810) tailBranch128769 tailBranch132609

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53438647411)`. -/
def tailBranch132611 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53438647411) tailBranch132610 tailBranch130690

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31131435188)`. -/
def tailBranch132623 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31131435188) (Tr.node (17179869184, 30183732751) (Tr.node (17179869184,
    29606645272) (Tr.node (17179869184, 29450067897) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503866355) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29387000894) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29948650445) (Tr.node (17179869184,
    29475079861) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548179442) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408710422) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132624 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132623 tailBranch124943

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37535624757)`. -/
def tailBranch132625 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37535624757) tailBranch128784 tailBranch132624

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53438612564)`. -/
def tailBranch132626 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53438612564) tailBranch132625 tailBranch130705

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31131428852)`. -/
def tailBranch132638 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31131428852) (Tr.node (17179869184, 30182995681) (Tr.node (17179869184,
    29606626425) (Tr.node (17179869184, 29450067537) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503848222) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29386925538) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29948211158) (Tr.node (17179869184,
    29475024939) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548143289) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408701551) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132639 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132638 tailBranch124958

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37524855622)`. -/
def tailBranch132640 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37524855622) tailBranch128799 tailBranch132639

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53320795053)`. -/
def tailBranch132641 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53320795053) tailBranch132640 tailBranch130720

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31131203099)`. -/
def tailBranch132653 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31131203099) (Tr.node (17179869184, 30182068099) (Tr.node (17179869184,
    29606615487) (Tr.node (17179869184, 29450066644) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503834404) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29386854360) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29947699819) (Tr.node (17179869184,
    29474963557) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548107143) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408694307) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132654 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132653 tailBranch124973

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37514138387)`. -/
def tailBranch132655 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37514138387) tailBranch128814 tailBranch132654

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 52853490187)`. -/
def tailBranch132656 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 52853490187) tailBranch132655 tailBranch130735

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31130977659)`. -/
def tailBranch132668 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31130977659) (Tr.node (17179869184, 30181141049) (Tr.node (17179869184,
    29606604552) (Tr.node (17179869184, 29450065753) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503820588) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29386783188) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29947188664) (Tr.node (17179869184,
    29474902184) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548071005) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408687064) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132669 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132668 tailBranch124988

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37503472554)`. -/
def tailBranch132670 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37503472554) tailBranch128829 tailBranch132669

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 52391990500)`. -/
def tailBranch132671 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 52391990500) tailBranch132670 tailBranch130750

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132672 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132671 tailBranch131711

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31130971174)`. -/
def tailBranch132683 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31130971174) (Tr.node (17179869184, 30180405040) (Tr.node (17179869184,
    29606585724) (Tr.node (17179869184, 29450064861) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503806775) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29386716074) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29946600102) (Tr.node (17179869184,
    29474847285) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548043029) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408678196) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132684 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132683 tailBranch125003

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37502930838)`. -/
def tailBranch132685 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37502930838) tailBranch128844 tailBranch132684

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 51936153529)`. -/
def tailBranch132686 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 51936153529) tailBranch132685 tailBranch130765

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132687 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132686 tailBranch131726

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31130964698)`. -/
def tailBranch132698 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31130964698) (Tr.node (17179869184, 30179669453) (Tr.node (17179869184,
    29606556877) (Tr.node (17179869184, 29450064501) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503796688) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29386652897) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29945928740) (Tr.node (17179869184,
    29474798498) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548006907) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408667540) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132699 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132698 tailBranch125018

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37499798650)`. -/
def tailBranch132700 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37499798650) tailBranch128859 tailBranch132699

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 51815659838)`. -/
def tailBranch132701 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 51815659838) tailBranch132700 tailBranch130780

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132702 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132701 tailBranch131741

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31130867420)`. -/
def tailBranch132713 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31130867420) (Tr.node (17179869184, 30178744224) (Tr.node (17179869184,
    29606538057) (Tr.node (17179869184, 29450064435) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503789742) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29386593538) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29945340574) (Tr.node (17179869184,
    29474749718) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29547961606) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408654931) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132714 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132713 tailBranch125033

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37499279262)`. -/
def tailBranch132715 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37499279262) tailBranch128874 tailBranch132714

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 51375901540)`. -/
def tailBranch132716 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 51375901540) tailBranch132715 tailBranch130795

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132717 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132716 tailBranch131756

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31130770276)`. -/
def tailBranch132728 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31130770276) (Tr.node (17179869184, 30177819525) (Tr.node (17179869184,
    29606519242) (Tr.node (17179869184, 29450064370) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503782796) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29386534184) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29944752620) (Tr.node (17179869184,
    29474700945) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29547916313) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408642325) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132729 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132728 tailBranch125048

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37498762318)`. -/
def tailBranch132730 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37498762318) tailBranch128889 tailBranch132729

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50941347603)`. -/
def tailBranch132731 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50941347603) tailBranch132730 tailBranch130810

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132732 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132731 tailBranch131771

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31130673266)`. -/
def tailBranch132743 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31130673266) (Tr.node (17179869184, 30176683962) (Tr.node (17179869184,
    29606490424) (Tr.node (17179869184, 29450064304) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503778406) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29386471027) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29944242252) (Tr.node (17179869184,
    29474646081) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29547860811) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408627603) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132744 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132743 tailBranch125063

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37495755268)`. -/
def tailBranch132745 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37495755268) tailBranch128904 tailBranch132744

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50819982877)`. -/
def tailBranch132746 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50819982877) tailBranch132745 tailBranch130825

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132747 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132746 tailBranch131786

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31130576390)`. -/
def tailBranch132758 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31130576390) (Tr.node (17179869184, 30175549048) (Tr.node (17179869184,
    29606461614) (Tr.node (17179869184, 29450064296) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503775987) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29386403949) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29943654750) (Tr.node (17179869184,
    29474597321) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29547794068) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408612882) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132759 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132758 tailBranch125078

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37478414075)`. -/
def tailBranch132760 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37478414075) tailBranch128919 tailBranch132759

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50817983282)`. -/
def tailBranch132761 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50817983282) tailBranch132760 tailBranch130840

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132762 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132761 tailBranch131801

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31130570299)`. -/
def tailBranch132773 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31130570299) (Tr.node (17179869184, 30174625704) (Tr.node (17179869184,
    29606442809) (Tr.node (17179869184, 29450064110) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503771599) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29386340804) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29943067461) (Tr.node (17179869184,
    29474542473) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29547738587) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408598164) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132774 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132773 tailBranch125093

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37435224331)`. -/
def tailBranch132775 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37435224331) tailBranch128934 tailBranch132774

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50754478517)`. -/
def tailBranch132776 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50754478517) tailBranch132775 tailBranch130855

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132777 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132776 tailBranch131816

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31130564217)`. -/
def tailBranch132788 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31130564217) (Tr.node (17179869184, 30173702887) (Tr.node (17179869184,
    29606424009) (Tr.node (17179869184, 29450063923) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503767212) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29386277666) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29942480383) (Tr.node (17179869184,
    29474487634) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29547683117) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408583447) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132789 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132788 tailBranch125108

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37392234079)`. -/
def tailBranch132790 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37392234079) tailBranch128949 tailBranch132789

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50691691336)`. -/
def tailBranch132791 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50691691336) tailBranch132790 tailBranch130870

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132792 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132791 tailBranch131831

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31130558143)`. -/
def tailBranch132803 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31130558143) (Tr.node (17179869184, 30172570167) (Tr.node (17179869184,
    29606395227) (Tr.node (17179869184, 29450063321) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503764793) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29386214533) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29941810928) (Tr.node (17179869184,
    29474426353) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29547627659) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408566452) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132804 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132803 tailBranch125123

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37312568161)`. -/
def tailBranch132805 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37312568161) tailBranch128964 tailBranch132804

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50690294537)`. -/
def tailBranch132806 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50690294537) tailBranch132805 tailBranch130885

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132807 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132806 tailBranch131846

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31130342318)`. -/
def tailBranch132818 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31130342318) (Tr.node (17179869184, 30171648288) (Tr.node (17179869184,
    29606376434) (Tr.node (17179869184, 29450063135) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503762375) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29386155213) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29941053755) (Tr.node (17179869184,
    29474358275) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29547582411) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408551738) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132819 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132818 tailBranch125138

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37185493764)`. -/
def tailBranch132820 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37185493764) tailBranch128979 tailBranch132819

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50688913173)`. -/
def tailBranch132821 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50688913173) tailBranch132820 tailBranch130900

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132822 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132821 tailBranch131861

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31130336178)`. -/
def tailBranch132833 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31130336178) (Tr.node (17179869184, 30170726934) (Tr.node (17179869184,
    29606347671) (Tr.node (17179869184, 29450062533) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503761343) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29386095899) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29940384751) (Tr.node (17179869184,
    29474290206) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29547526978) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408539140) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132834 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132833 tailBranch125153

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37000576351)`. -/
def tailBranch132835 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37000576351) tailBranch128994 tailBranch132834

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50631215612)`. -/
def tailBranch132836 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50631215612) tailBranch132835 tailBranch130915

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132837 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132836 tailBranch131876

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31130330046)`. -/
def tailBranch132848 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31130330046) (Tr.node (17179869184, 30169806104) (Tr.node (17179869184,
    29606318915) (Tr.node (17179869184, 29450061932) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503760312) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29386036591) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29939715988) (Tr.node (17179869184,
    29474222147) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29547471556) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408526543) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132849 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132848 tailBranch125168

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 36816497568)`. -/
def tailBranch132850 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 36816497568) tailBranch129009 tailBranch132849

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50574141820)`. -/
def tailBranch132851 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50574141820) tailBranch132850 tailBranch130930

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132852 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132851 tailBranch131891

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31130116079)`. -/
def tailBranch132863 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31130116079) (Tr.node (17179869184, 30169073802) (Tr.node (17179869184,
    29606300133) (Tr.node (17179869184, 29450061745) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503757895) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29385973486) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29939047465) (Tr.node (17179869184,
    29474154099) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29547404927) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408513947) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132864 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132863 tailBranch125183

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 36565069206)`. -/
def tailBranch132865 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 36565069206) tailBranch129024 tailBranch132864

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50318197363)`. -/
def tailBranch132866 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50318197363) tailBranch132865 tailBranch130945

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132867 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132866 tailBranch131906

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31130109882)`. -/
def tailBranch132878 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31130109882) (Tr.node (17179869184, 30168154133) (Tr.node (17179869184,
    29606271395) (Tr.node (17179869184, 29450061558) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503753515) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29385910386) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29938291479) (Tr.node (17179869184,
    29474078903) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29547349526) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408499240) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132879 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132878 tailBranch125198

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 36382363349)`. -/
def tailBranch132880 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 36382363349) tailBranch129039 tailBranch132879

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 49729520818)`. -/
def tailBranch132881 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 49729520818) tailBranch132880 tailBranch130960

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132882 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132881 tailBranch131921

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31130103693)`. -/
def tailBranch132893 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31130103693) (Tr.node (17179869184, 30167026027) (Tr.node (17179869184,
    29606242665) (Tr.node (17179869184, 29450060957) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503746592) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29385843373) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29937535764) (Tr.node (17179869184,
    29474010873) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29547304315) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408482260) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132894 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132893 tailBranch125213

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 36256965421)`. -/
def tailBranch132895 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 36256965421) tailBranch129054 tailBranch132894

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 48682784597)`. -/
def tailBranch132896 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 48682784597) tailBranch132895 tailBranch130975

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 41702404677)`. -/
def tailBranch132897 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 41702404677) tailBranch132896 tailBranch131936

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31130097512)`. -/
def tailBranch132908 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31130097512) (Tr.node (17179869184, 30165898562) (Tr.node (17179869184,
    29606213942) (Tr.node (17179869184, 29450060356) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503739670) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29385776367) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29936780320) (Tr.node (17179869184,
    29473942853) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29547259113) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408465281) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132909 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132908 tailBranch125228

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 36132126061)`. -/
def tailBranch132910 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 36132126061) tailBranch129069 tailBranch132909

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 47646895579)`. -/
def tailBranch132911 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 47646895579) tailBranch132910 tailBranch130990

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 38177924936)`. -/
def tailBranch132912 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 38177924936) tailBranch132911 tailBranch131951

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31130005929)`. -/
def tailBranch132923 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31130005929) (Tr.node (17179869184, 30164980234) (Tr.node (17179869184,
    29606195172) (Tr.node (17179869184, 29450059105) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503735291) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29385713286) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29936112666) (Tr.node (17179869184,
    29473881636) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29547213920) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408450579) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132924 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132923 tailBranch125243

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 36007840313)`. -/
def tailBranch132925 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 36007840313) tailBranch129084 tailBranch132924

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 47068293000)`. -/
def tailBranch132926 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 47068293000) tailBranch132925 tailBranch131005

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 37264160492)`. -/
def tailBranch132927 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 37264160492) tailBranch132926 tailBranch131966

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31129914470)`. -/
def tailBranch132938 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31129914470) (Tr.node (17179869184, 30164249407) (Tr.node (17179869184,
    29606184242) (Tr.node (17179869184, 29450058504) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503732875) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29385650211) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29935357797) (Tr.node (17179869184,
    29473826861) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29547158572) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408433604) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132939 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132938 tailBranch125258

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35829168689)`. -/
def tailBranch132940 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35829168689) tailBranch129099 tailBranch132939

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 46495564660)`. -/
def tailBranch132941 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 46495564660) tailBranch132940 tailBranch131020

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 37256474546)`. -/
def tailBranch132942 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 37256474546) tailBranch132941 tailBranch131981

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31129908475)`. -/
def tailBranch132953 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31129908475) (Tr.node (17179869184, 30163684518) (Tr.node (17179869184,
    29606179043) (Tr.node (17179869184, 29450058318) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503730460) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29385583226) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29934690591) (Tr.node (17179869184,
    29473765662) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29547092044) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408418905) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132954 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132953 tailBranch125273

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35705756599)`. -/
def tailBranch132955 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35705756599) tailBranch129114 tailBranch132954

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45928592482)`. -/
def tailBranch132956 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45928592482) tailBranch132955 tailBranch131035

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 36721125082)`. -/
def tailBranch132957 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 36721125082) tailBranch132956 tailBranch131996

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31129902488)`. -/
def tailBranch132968 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31129902488) (Tr.node (17179869184, 30163119949) (Tr.node (17179869184,
    29606173845) (Tr.node (17179869184, 29450058131) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503728044) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29385516248) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29934023625) (Tr.node (17179869184,
    29473704472) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29547025530) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408404208) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132969 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132968 tailBranch125288

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35582884607)`. -/
def tailBranch132970 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35582884607) tailBranch129129 tailBranch132969

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45367261911)`. -/
def tailBranch132971 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45367261911) tailBranch132970 tailBranch131050

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 36200444588)`. -/
def tailBranch132972 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 36200444588) tailBranch132971 tailBranch132011

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31129695072)`. -/
def tailBranch132983 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31129695072) (Tr.node (17179869184, 30162699669) (Tr.node (17179869184,
    29606162927) (Tr.node (17179869184, 29450057530) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503727012) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29385453191) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29933269632) (Tr.node (17179869184,
    29473643291) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29546946819) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408391621) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132984 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132983 tailBranch125303

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35504360313)`. -/
def tailBranch132985 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35504360313) tailBranch129144 tailBranch132984

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45108774239)`. -/
def tailBranch132986 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45108774239) tailBranch132985 tailBranch131065

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 36198758414)`. -/
def tailBranch132987 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 36198758414) tailBranch132986 tailBranch132026

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31129002071)`. -/
def tailBranch132998 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31129002071) (Tr.node (17179869184, 30162402297) (Tr.node (17179869184,
    29606157731) (Tr.node (17179869184, 29450056281) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503726783) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29385386226) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29932515910) (Tr.node (17179869184,
    29473575336) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29546880331) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408380981) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch132999 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132998 tailBranch125318

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35460041032)`. -/
def tailBranch133000 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35460041032) tailBranch129159 tailBranch132999

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45034626924)`. -/
def tailBranch133001 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45034626924) tailBranch133000 tailBranch131080

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 35732226025)`. -/
def tailBranch133002 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 35732226025) tailBranch133001 tailBranch132041

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31127541622)`. -/
def tailBranch133013 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31127541622) (Tr.node (17179869184, 30161982568) (Tr.node (17179869184,
    29606146821) (Tr.node (17179869184, 29450055031) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503726779) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29385323182) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29931669961) (Tr.node (17179869184,
    29473514172) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29546801655) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408368397) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133014 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch133013 tailBranch125333

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35440040791)`. -/
def tailBranch133015 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35440040791) tailBranch129174 tailBranch133014

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45032967219)`. -/
def tailBranch133016 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45032967219) tailBranch133015 tailBranch131095

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 67708721175)`. -/
def tailBranch133017 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 67708721175) tailBranch133016 tailBranch132056

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31126083136)`. -/
def tailBranch133028 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31126083136) (Tr.node (17179869184, 30161563077) (Tr.node (17179869184,
    29606135914) (Tr.node (17179869184, 29450053782) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503726776) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29385260144) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29930824316) (Tr.node (17179869184,
    29473453016) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29546722995) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408355815) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133029 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch133028 tailBranch125348

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35420126572)`. -/
def tailBranch133030 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35420126572) tailBranch129189 tailBranch133029

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45031323397)`. -/
def tailBranch133031 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45031323397) tailBranch133030 tailBranch131110

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 64045733940)`. -/
def tailBranch133032 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 64045733940) tailBranch133031 tailBranch132071

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31125391244)`. -/
def tailBranch133043 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31125391244) (Tr.node (17179869184, 30161266082) (Tr.node (17179869184,
    29606130719) (Tr.node (17179869184, 29450051649) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503726547) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29385200907) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29929978973) (Tr.node (17179869184,
    29473391870) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29546631136) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408343234) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133044 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch133043 tailBranch125363

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35414789905)`. -/
def tailBranch133045 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35414789905) tailBranch129204 tailBranch133044

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44997704789)`. -/
def tailBranch133046 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44997704789) tailBranch133045 tailBranch131125

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 63090765716)`. -/
def tailBranch133047 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 63090765716) tailBranch133046 tailBranch132086

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31125182461)`. -/
def tailBranch133058 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31125182461) (Tr.node (17179869184, 30161070384) (Tr.node (17179869184,
    29606119819) (Tr.node (17179869184, 29450050400) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503726544) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29385137883) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29929036295) (Tr.node (17179869184,
    29473337151) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29546539295) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408332599) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133059 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch133058 tailBranch125378

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35409475997)`. -/
def tailBranch133060 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35409475997) tailBranch129219 tailBranch133059

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44996256144)`. -/
def tailBranch133061 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44996256144) tailBranch133060 tailBranch131140

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 63083626260)`. -/
def tailBranch133062 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 63083626260) tailBranch133061 tailBranch132101

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31124973956)`. -/
def tailBranch133073 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31124973956) (Tr.node (17179869184, 30160773788) (Tr.node (17179869184,
    29606101128) (Tr.node (17179869184, 29450048268) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503726189) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29385074864) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29927991057) (Tr.node (17179869184,
    29473288501) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29546433243) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408320021) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133074 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch133073 tailBranch125393

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35389976171)`. -/
def tailBranch133075 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35389976171) tailBranch129234 tailBranch133074

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44964004112)`. -/
def tailBranch133076 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44964004112) tailBranch133075 tailBranch131155

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 62495028173)`. -/
def tailBranch133077 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 62495028173) tailBranch133076 tailBranch132116

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31124765731)`. -/
def tailBranch133088 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31124765731) (Tr.node (17179869184, 30160477359) (Tr.node (17179869184,
    29606082443) (Tr.node (17179869184, 29450046136) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503725834) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29385011852) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29926946192) (Tr.node (17179869184,
    29473239859) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29546327212) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408307445) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133089 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch133088 tailBranch125408

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35370558798)`. -/
def tailBranch133090 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35370558798) tailBranch129249 tailBranch133089

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44932049338)`. -/
def tailBranch133091 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44932049338) tailBranch133090 tailBranch131170

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 61919658134)`. -/
def tailBranch133092 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 61919658134) tailBranch133091 tailBranch132131

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31124758684)`. -/
def tailBranch133103 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31124758684) (Tr.node (17179869184, 30160181097) (Tr.node (17179869184,
    29606053889) (Tr.node (17179869184, 29450042887) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503724553) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29384952637) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29925793627) (Tr.node (17179869184,
    29473196925) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29546205961) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408296812) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133104 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch133103 tailBranch125423

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35328489401)`. -/
def tailBranch133105 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35328489401) tailBranch129264 tailBranch133104

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44780367088)`. -/
def tailBranch133106 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44780367088) tailBranch133105 tailBranch131185

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 61356934621)`. -/
def tailBranch133107 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 61356934621) tailBranch133106 tailBranch132146

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31124751646)`. -/
def tailBranch133118 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31124751646) (Tr.node (17179869184, 30159985687) (Tr.node (17179869184,
    29606025344) (Tr.node (17179869184, 29450040756) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503721770) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29384897102) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29924749471) (Tr.node (17179869184,
    29473153998) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29546068475) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408287960) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133119 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch133118 tailBranch125438

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35309157917)`. -/
def tailBranch133120 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35309157917) tailBranch129279 tailBranch133119

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44424736831)`. -/
def tailBranch133121 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44424736831) tailBranch133120 tailBranch131200

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 61356199286)`. -/
def tailBranch133122 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 61356199286) tailBranch133121 tailBranch132161

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31124545152)`. -/
def tailBranch133133 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31124545152) (Tr.node (17179869184, 30159790387) (Tr.node (17179869184,
    29605984859) (Tr.node (17179869184, 29450039507) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503716910) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29384837900) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29923705688) (Tr.node (17179869184,
    29473105378) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29545913743) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408280725) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133134 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch133133 tailBranch125453

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35303752979)`. -/
def tailBranch133135 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35303752979) tailBranch129294 tailBranch133134

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44274327414)`. -/
def tailBranch133136 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44274327414) tailBranch133135 tailBranch131215

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 60840684598)`. -/
def tailBranch133137 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 60840684598) tailBranch133136 tailBranch132176

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31124338933)`. -/
def tailBranch133148 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31124338933) (Tr.node (17179869184, 30159595197) (Tr.node (17179869184,
    29605944385) (Tr.node (17179869184, 29450038258) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503712051) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29384778704) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29922662278) (Tr.node (17179869184,
    29473056766) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29545759043) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408273490) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133149 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch133148 tailBranch125468

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35298370515)`. -/
def tailBranch133150 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35298370515) tailBranch129309 tailBranch133149

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44125254987)`. -/
def tailBranch133151 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44125254987) tailBranch133150 tailBranch131230

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 60335799840)`. -/
def tailBranch133152 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 60335799840) tailBranch133151 tailBranch132191

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 60507100976)`. -/
def tailBranch133153 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 60507100976) tailBranch133152 tailBranch132672

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31124331758)`. -/
def tailBranch133163 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31124331758) (Tr.node (17179869184, 30159299789) (Tr.node (17179869184,
    29605903922) (Tr.node (17179869184, 29450037010) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503709269) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29384723184) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29921511478) (Tr.node (17179869184,
    29473008160) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29545586093) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408264641) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133164 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch133163 tailBranch125483

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35298293179)`. -/
def tailBranch133165 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35298293179) tailBranch129324 tailBranch133164

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 43783261201)`. -/
def tailBranch133166 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 43783261201) tailBranch133165 tailBranch131245

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 59841115476)`. -/
def tailBranch133167 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 59841115476) tailBranch133166 tailBranch132206

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 60500995781)`. -/
def tailBranch133168 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 60500995781) tailBranch133167 tailBranch132687

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31124126528)`. -/
def tailBranch133178 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31124126528) (Tr.node (17179869184, 30158883621) (Tr.node (17179869184,
    29605875398) (Tr.node (17179869184, 29450036409) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503707987) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29384664000) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29920248110) (Tr.node (17179869184,
    29472965255) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29545413179) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408255794) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133179 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch133178 tailBranch125498

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35298216161)`. -/
def tailBranch133180 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35298216161) tailBranch129339 tailBranch133179

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 43174824277)`. -/
def tailBranch133181 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 43174824277) tailBranch133180 tailBranch131260

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 59356227488)`. -/
def tailBranch133182 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 59356227488) tailBranch133181 tailBranch132221

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 60495220763)`. -/
def tailBranch133183 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 60495220763) tailBranch133182 tailBranch132702

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31124119289)`. -/
def tailBranch133193 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31124119289) (Tr.node (17179869184, 30158588483) (Tr.node (17179869184,
    29605856725) (Tr.node (17179869184, 29450036222) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503706706) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29384604822) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29918867011) (Tr.node (17179869184,
    29472916664) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29545240300) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408245170) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133194 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch133193 tailBranch125513

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35298139460)`. -/
def tailBranch133195 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35298139460) tailBranch129354 tailBranch133194

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 42836764224)`. -/
def tailBranch133196 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 42836764224) tailBranch133195 tailBranch131275

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 59355307223)`. -/
def tailBranch133197 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 59355307223) tailBranch133196 tailBranch132236

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 56655513447)`. -/
def tailBranch133198 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 56655513447) tailBranch133197 tailBranch132717

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31124112060)`. -/
def tailBranch133208 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31124112060) (Tr.node (17179869184, 30158293511) (Tr.node (17179869184,
    29605838058) (Tr.node (17179869184, 29450036034) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503705425) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29384545650) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29917486403) (Tr.node (17179869184,
    29472868081) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29545067457) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408234547) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133209 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch133208 tailBranch125528

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35298063073)`. -/
def tailBranch133210 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35298063073) tailBranch129369 tailBranch133209

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 42501606009)`. -/
def tailBranch133211 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 42501606009) tailBranch133210 tailBranch131290

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 59354404487)`. -/
def tailBranch133212 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 59354404487) tailBranch133211 tailBranch132251

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 53003185156)`. -/
def tailBranch133213 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 53003185156) tailBranch133212 tailBranch132732

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31123908520)`. -/
def tailBranch133223 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31123908520) (Tr.node (17179869184, 30158098617) (Tr.node (17179869184,
    29605827156) (Tr.node (17179869184, 29450035847) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503704144) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29384482698) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29916224305) (Tr.node (17179869184,
    29472825193) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29544875379) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408225702) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133224 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch133223 tailBranch125543

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35297986997)`. -/
def tailBranch133225 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35297986997) tailBranch129384 tailBranch133224

end TernaryGoldbach.MinorArcs.G2TailNum
